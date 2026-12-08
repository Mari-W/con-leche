module

import ConLeche.Cached.CoreC
public import ConLeche.Verify.Cached.GuardsC
public import ConLeche.Verify.Cached.SimCEff
public import ConLeche.Verify.Cached.Grind
import ConLeche.Verify.InstSpine

public section

/-!
# Cached body walks, part 1: list helpers and small twins (task #163)

Per-helper simulation walks: each cached twin
(`ConLeche/Cached/CoreC.lean`) simulates its `Expr` original at the
fueled record on well-scoped inputs, stated as a `Std.WP` triple whose
post names the cached value as the fueled answer (`Runs`) and proved by
`vcgen` and `grind` (`ConLeche/Verify/Cached/Grind.lean`).  The list
loops (`defEqListC_spec`, `iotaCertsFullCAux_spec`) recurse one
`sym … => vcgen … <;> finish` per list arm, the induction hypothesis a
term in `vcgen`'s list.

The module also declares the knot's hypothesis `SSimC` and, after it,
the triple forms of its fields, with the `grind` vocabulary the walks of
this module and `DiscC2.lean` add (the η projections `projsOf`, the
native `Nat` operations' answers, the peel steps' scope).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche.Expr Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {eager : Bool}

/-- The cached conditional simulation at fuel `f`: every cached entry point simulates the corresponding fueled family on
well-scoped inputs.  Declared here so the per-body walks can
take it as their induction hypothesis; the knot batch proves it at
every fuel. -/
structure SSimC (mode : CheckMode) (eager : Bool) (env : Env) (f : Nat) : Prop where
  whnfCore : ∀ {c : Bool} {s₀ : CState} {d : Nat} {i : Expr} {e : Expr},
    CSOK mode eager env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode eager env s₀ (RelEC d)
      (whnfCoreI mode (mkFEnv env) eager f c d i)
      ((fueledFns mode eager env).whnfCore c d e)
  whnf : ∀ {s₀ : CState} {d : Nat} {i : Expr} {e : Expr},
    CSOK mode eager env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode eager env s₀ (RelEC d)
      (whnfI mode (mkFEnv env) eager f d i)
      ((fueledFns mode eager env).whnf d e)
  infer : ∀ {s₀ : CState} {d : Nat} {i : Expr} {e : Expr},
    CSOK mode eager env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode eager env s₀ (RelEC d)
      (inferI mode (mkFEnv env) eager f false d i)
      ((fueledFns mode eager env).infer d e)
  defeq : ∀ {s₀ : CState} {d : Nat} {i j : Expr} {a b : Expr},
    CSOK mode eager env s₀ → RelC i a → RelC j b →
    Expr.WScoped d a → Expr.WScoped d b →
    SimC mode eager env s₀ RelVC
      (defeqI mode (mkFEnv env) eager f d i j)
      ((fueledFns mode eager env).defeq d a b)
  /-- the eager slot (task #353): the eager tower's comparison, under
  its own memos, simulates the fueled eager slot -/
  defeqE : ∀ {s₀ : CState} {d : Nat} {i j : Expr} {a b : Expr},
    CSOK mode eager env s₀ → RelC i a → RelC j b →
    Expr.WScoped d a → Expr.WScoped d b →
    SimC mode eager env s₀ RelVC
      (defeqEI mode (mkFEnv env) eager f d i j)
      ((fueledFns mode eager env).defeqE d a b)
  /-- the io slot (task #172 B4): the memoized knot's `inferIO` entry
  simulates the fueled io-slot family -/
  inferIO : ∀ {s₀ : CState} {d : Nat} {i : Expr} {e : Expr},
    CSOK mode eager env s₀ → RelC i e → Expr.WScoped d e →
    SimC mode eager env s₀ (RelEC d)
      (inferI mode (mkFEnv env) eager f true d i)
      ((fueledFns mode eager env).inferIO d e)

/-- The base case: fuel `0` throws everywhere. -/
theorem ssimC_zero (env : Env) : SSimC mode eager env 0 := by
  exact
    { whnfCore := fun _ _ _ => by rw [whnfCoreI.eq_def]; exact SimC.throw
      whnf := fun _ _ _ => by rw [whnfI.eq_def]; exact SimC.throw
      infer := fun _ _ _ => by rw [inferI.eq_def]; exact SimC.throw
      defeq := fun _ _ _ _ _ => by rw [defeqI.eq_def]; exact SimC.throw
      defeqE := fun _ _ _ _ _ => by rw [defeqEI.eq_def]; exact SimC.throw
      inferIO := fun _ _ _ => by rw [inferI.eq_def]; exact SimC.throw }

/-! ## The knot hypothesis's fields as triples

For `vcgen`'s list (`ih.infer_spec hs`, …).  They stay beside `SSimC`
rather than in `Grind.lean` because they name the cached knot's
entry points (`whnfI`, …), which `Grind.lean` does not import. -/

section SSimCSpecs

variable {env : Env} {f : Nat}

theorem SSimC.whnfCore_spec (ih : SSimC mode eager env f) {c : Bool} {s₀ : CState} {d : Nat}
    {i : Expr} (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ whnfCoreI mode (mkFEnv env) eager f c d i
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs ((fueledFns mode eager env).whnfCore c d i) r ∧
      Expr.WScoped d r; ⊤⦄ :=
  (ih.whnfCore hs rfl hw).triple relEC_inv

theorem SSimC.whnf_spec (ih : SSimC mode eager env f) {s₀ : CState} {d : Nat} {i : Expr}
    (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ whnfI mode (mkFEnv env) eager f d i
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs ((fueledFns mode eager env).whnf d i) r ∧
      Expr.WScoped d r; ⊤⦄ :=
  (ih.whnf hs rfl hw).triple relEC_inv

theorem SSimC.infer_spec (ih : SSimC mode eager env f) {s₀ : CState} {d : Nat} {i : Expr}
    (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ inferI mode (mkFEnv env) eager f false d i
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs ((fueledFns mode eager env).infer d i) r ∧
      Expr.WScoped d r; ⊤⦄ :=
  (ih.infer hs rfl hw).triple relEC_inv

theorem SSimC.inferIO_spec (ih : SSimC mode eager env f) {s₀ : CState} {d : Nat} {i : Expr}
    (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ inferI mode (mkFEnv env) eager f true d i
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs ((fueledFns mode eager env).inferIO d i) r ∧
      Expr.WScoped d r; ⊤⦄ :=
  (ih.inferIO hs rfl hw).triple relEC_inv

theorem SSimC.defeq_spec (ih : SSimC mode eager env f) {s₀ : CState} {d : Nat} {i j : Expr}
    (hs : CSOK mode eager env s₀) (hwi : Expr.WScoped d i) (hwj : Expr.WScoped d j) :
    ⦃fun s => s = s₀⦄ defeqI mode (mkFEnv env) eager f d i j
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs ((fueledFns mode eager env).defeq d i j) r; ⊤⦄ :=
  (ih.defeq hs rfl rfl hwi hwj).tripleVC

theorem SSimC.defeqE_spec (ih : SSimC mode eager env f) {s₀ : CState} {d : Nat} {i j : Expr}
    (hs : CSOK mode eager env s₀) (hwi : Expr.WScoped d i) (hwj : Expr.WScoped d j) :
    ⦃fun s => s = s₀⦄ defeqEI mode (mkFEnv env) eager f d i j
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs ((fueledFns mode eager env).defeqE d i j) r; ⊤⦄ :=
  (ih.defeqE hs rfl rfl hwi hwj).tripleVC

end SSimCSpecs

/-- The `.proj T i b` nodes over the indices `l` (a named function, so
that its scope fact has a pattern: a `List.map` pattern loses its
lambda). -/
@[expose] def projsOf (T : Name) (b : Expr) (l : List Nat) : List Expr :=
  l.map fun i => Expr.proj T i b

@[conleche_grind =] theorem projsOf_nil (T : Name) (b : Expr) : projsOf T b [] = [] := rfl

@[conleche_grind =] theorem projsOf_cons (T : Name) (b : Expr) (i : Nat) (l : List Nat) :
    projsOf T b (i :: l) = Expr.proj T i b :: projsOf T b l := rfl

@[conleche_grind =] theorem etaProjs_eq (T : Name) (b : Expr) (n : Nat) :
    etaProjs T b n = projsOf T b (List.range n) := rfl

/-- The projections of a well-scoped term are well scoped. -/
theorem allWS_projsOf {d : Nat} {b : Expr} (T : Name) (l : List Nat) (h : Expr.WScoped d b) :
    AllWS d (projsOf T b l) := by
  intro x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  rw [Expr.WScoped]; exact h
grind_pattern [conleche_grind] allWS_projsOf => Expr.WScoped d b, projsOf T b l

/-- The constructor-shape gate reads the same store on both sides. -/
@[conleche_grind =] theorem etaCtorShapeC_eq (env : Env) (e : Expr) :
    etaCtorShapeC (mkFEnv env) e = etaCtorShape env e :=
  etaCtorShapeC_spec' rfl

/-- A native `Nat` operation's answer is closed. -/
@[conleche_grind .] theorem optWS_natOpResult (d : Nat) (c : Name) (a b : Nat) :
    OptWS d (natOpResult c a b) := by
  cases h : natOpResult c a b with
  | none => trivial
  | some e =>
    rcases natOpResult_shape h with ⟨n, rfl⟩ | ⟨bn, rfl⟩ <;> simp [OptWS, Expr.WScoped]

/-- The domain of a well-scoped instantiated `∀` is well scoped. -/
theorem wscoped_piDom {d : Nat} {dom body : Expr} {acc : List Expr}
    (hw : Expr.WScoped d ((Expr.forallE dom body).instantiateList acc)) :
    Expr.WScoped d (dom.instantiateList acc) := by
  rw [Expr.instantiateList, Expr.WScoped] at hw
  exact hw.1
grind_pattern [conleche_grind] wscoped_piDom =>
  Expr.WScoped d ((Expr.forallE dom body).instantiateList acc), dom.instantiateList acc

/-- The peel step's scope under a `∀` (`wscoped_peel`'s twin). -/
theorem wscoped_piPeel {d : Nat} {dom body a : Expr} {acc : List Expr}
    (hw : Expr.WScoped d ((Expr.forallE dom body).instantiateList acc))
    (ha : Expr.WScoped d a) :
    Expr.WScoped d (body.instantiateList (a :: acc)) := by
  rw [Expr.instantiateList, Expr.WScoped] at hw
  rw [Expr.instantiateList_cons]
  exact Expr.WScoped.instantiate1_gen ha 0 hw.2
grind_pattern [conleche_grind] wscoped_piPeel =>
  Expr.WScoped d ((Expr.forallE dom body).instantiateList acc),
  body.instantiateList (a :: acc)

section Walks

variable {env : Env} {f : Nat}

/-- The full-grade argument check simulates its fueled original: the
same argument, so the same tower (task #353). -/
theorem defeqArgC_spec (ih : SSimC mode eager env f) {s₀ : CState} {d : Nat} {a ta ty : Expr}
    (hs : CSOK mode eager env s₀) (hwta : Expr.WScoped d ta) (hwty : Expr.WScoped d ty) :
    ⦃fun s => s = s₀⦄ defeqArgI mode (mkFEnv env) eager f d a ta ty
    ⦃fun v s' => CSOK mode eager env s' ∧ Runs (defeqArg (fueledFns mode eager env) d a ta ty) v;
        ⊤⦄ := by
  sym only [conleche_grind, defeqArg] =>
    vcgen [defeqArgI.eq_def, ih.defeq_spec hs, ih.defeqE_spec hs] <;> finish

/-- The pairwise definitional-equality helper simulates its fueled
original on well-scoped lists. -/
theorem defEqListC_spec (ih : SSimC mode eager env f) {d : Nat} :
    ∀ {args brgs : List Expr} {s₀ : CState}, CSOK mode eager env s₀ →
      AllWS d args → AllWS d brgs →
      ⦃fun s => s = s₀⦄ defEqListI mode (mkFEnv env) eager f d args brgs
      ⦃fun v s' => CSOK mode eager env s' ∧
          Runs (defEqList (fueledFns mode eager env) env d args brgs) v; ⊤⦄ := by
  intro args
  induction args with
  | nil =>
    intro brgs
    cases brgs with
    | nil =>
      intro _ _ _ _
      sym only [conleche_grind, defEqList.eq_1] =>
        vcgen [defEqListI.eq_def] <;> finish
    | cons _ _ =>
      intro _ _ _ _
      sym only [conleche_grind, defEqList] =>
        vcgen [defEqListI.eq_def] <;> finish
  | cons a as ihA =>
    intro brgs
    cases brgs with
    | nil =>
      intro _ _ _ _
      sym only [conleche_grind, defEqList] =>
        vcgen [defEqListI.eq_def] <;> finish
    | cons b bs =>
      intro _ _ _ _
      sym only [conleche_grind, defEqList.eq_2] =>
        vcgen [defEqListI.eq_def, ih.defeq_spec, ihA] <;> finish

/-- The pure certificate loop at a bulk-instantiated telescope, stepped
in the cached loop's shape. -/
theorem iotaCertsFull_instList_cons {m : Type → Type} [Monad m] (r : CoreFns m) (env : Env)
    (d : Nat) (ty : Expr) (acc : List Expr) (a : Expr) (rest : List Expr) :
    iotaCertsFull r env d (ty.instantiateList acc) (a :: rest) =
      match ty, acc with
      | .forallE dom body, acc =>
          r.infer d a >>= fun ta => r.defeq d ta (dom.instantiateList acc) >>= fun c =>
          if c then iotaCertsFull r env d (body.instantiateList (a :: acc)) rest
          else pure false
      | .bvar _, [] => pure false
      | .bvar k, acc@(_ :: _) =>
          iotaCertsFull r env d ((Expr.bvar k).instantiateList acc) (a :: rest)
      | _, _ => pure false := by
  cases ty with
  | forallE dom body =>
    rw [Expr.instantiateList, iotaCertsFull.eq_2]; dsimp only; rw [Expr.instantiateList_cons]
  | bvar k => cases acc with
    | nil => rw [Expr.instantiateList_nil]; rfl
    | cons => rfl
  | _ => rw [Expr.instantiateList]; cases acc <;> rfl

/-- The bulk-accumulating full-grade certificate loop (task #342 L10)
simulates its fueled original. -/
theorem iotaCertsFullCAux_spec (ih : SSimC mode eager env f) {d : Nat} :
    ∀ {args : List Expr} {ty : Expr} {acc : List Expr} {s₀ : CState},
      CSOK mode eager env s₀ → Expr.WScoped d (ty.instantiateList acc) → AllWS d args →
      ⦃fun s => s = s₀⦄
        iotaCertsFullIAux mode (mkFEnv env) eager f d ty acc args
      ⦃fun v s' => CSOK mode eager env s' ∧
          Runs (iotaCertsFull (fueledFns mode eager env) env d (ty.instantiateList acc) args) v; ⊤⦄
  | [], _, _, _, _, _, _ => by
    sym only [conleche_grind, iotaCertsFull.eq_1] =>
      vcgen [iotaCertsFullIAux.eq_1] <;> finish
  | _ :: as, _, [], _, _, _, _ => by
    sym only [conleche_grind, iotaCertsFull_instList_cons, Expr.instantiateListS_spec] =>
      vcgen [iotaCertsFullIAux.eq_def, ih.infer_spec, ih.defeq_spec,
        iotaCertsFullCAux_spec ih (args := as)] <;> finish
  | a :: as, _, _ :: _, _, hs, _, _ => by
    sym only [conleche_grind, iotaCertsFull_instList_cons, Expr.instantiateList_nil,
        Expr.instantiateListS_spec] =>
      vcgen [iotaCertsFullIAux.eq_def, instListM_spec hs, ih.infer_spec, ih.defeq_spec,
        iotaCertsFullCAux_spec ih (args := as),
        iotaCertsFullCAux_spec ih (args := a :: as) (acc := [])] <;> finish
termination_by args _ acc => (args.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

/-- `iotaCertsFullI` simulates its fueled original. -/
theorem iotaCertsFullC_spec (ih : SSimC mode eager env f) {d : Nat} {args : List Expr} {ty : Expr}
    {s₀ : CState} (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d ty) (hargs : AllWS d args) :
    ⦃fun s => s = s₀⦄ iotaCertsFullI mode (mkFEnv env) eager f d ty args
    ⦃fun v s' => CSOK mode eager env s' ∧
        Runs (iotaCertsFull (fueledFns mode eager env) env d ty args) v; ⊤⦄ := by
  sym only [conleche_grind, Expr.instantiateList_nil] =>
    vcgen [iotaCertsFullI.eq_def, iotaCertsFullCAux_spec ih] <;> finish

/-- A matched `OptEr` pair is one value. -/
theorem OptEr.eq : ∀ {a b : Option Expr}, OptEr a b → a = b
  | none, none, _ => rfl
  | some _, some _, h => congrArg some h
  | none, some _, h => h.elim
  | some _, none, h => h.elim

/-- The cached domain at a position is the spec's (`piResidual_spec`). -/
theorem teleDomAtC_eq (T : Expr) (args : List Expr) (j : Nat) :
    teleDomAtC T args j = teleDomAt T args j := by
  unfold teleDomAtC teleDomAt
  rw [teleDomAcc_spec, Expr.instantiateList_nil]
  cases piResidual T (List.take j args) with
  | none => rfl
  | some R => cases R <;> rfl

/-- The walk tries the positions in order, each with the domain `Expr.teleDomAcc` reaches. -/
theorem headSlotWalk_eq (arg ty : Expr) : ∀ (as acc : List Expr) (e : Expr),
    headSlotWalk arg ty acc e as =
      (List.range as.length).any fun j =>
        decide (as[j]? = some arg ∧ Expr.teleDomAcc acc e (as.take j) = some ty)
  | as, acc, e => by
    cases e with
    | forallE dom b =>
      cases as with
      | nil => rw [headSlotWalk.eq_def]; simp
      | cons a as' =>
        rw [headSlotWalk.eq_def]
        dsimp only
        rw [headSlotWalk_eq arg ty as' (a :: acc) b]
        simp only [List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map,
          Function.comp_def, List.getElem?_cons_zero, List.getElem?_cons_succ, List.take_zero,
          List.take_succ_cons, Option.some.injEq]
        rw [Expr.teleDomAcc.eq_def]
        simp only [Bool.decide_and]
        congr 1
        · simp
        · apply List.any_congr rfl
          intro j
          have h : ∀ rest, Expr.teleDomAcc acc (.forallE dom b) (a :: rest) =
              Expr.teleDomAcc (a :: acc) b rest := fun rest => by rw [Expr.teleDomAcc.eq_def]
          simp only [h, Bool.decide_and]
    | bvar i =>
      cases acc with
      | nil =>
        rw [headSlotWalk.eq_def]
        symm
        simp only [List.any_eq_false, decide_eq_true_eq, not_and]
        intro j _ _
        rw [Expr.teleDomAcc.eq_def]
        simp
      | cons a' acc' =>
        rw [headSlotWalk.eq_def]
        dsimp only
        rw [headSlotWalk_eq arg ty as [] _]
        apply List.any_congr rfl
        intro j
        have h : ∀ rest, Expr.teleDomAcc (a' :: acc') (.bvar i) rest =
            Expr.teleDomAcc [] (Expr.instantiateListS (.bvar i) (a' :: acc') 0) rest :=
          fun rest => by rw [Expr.teleDomAcc.eq_def]
        simp only [h]
    | _ =>
      rw [headSlotWalk.eq_def]
      symm
      simp only [List.any_eq_false, decide_eq_true_eq, not_and]
      intro j _ _
      rw [Expr.teleDomAcc.eq_def]
      simp
termination_by as acc => (as.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp +arith +decide)
    | (apply Prod.Lex.left; simp +arith +decide)

/-- The cached head-slot test is the spec's. -/
theorem headSlotOptC_eq : headSlotOptC = headSlotOpt := by
  funext hT args arg ty
  cases hT with
  | none => rfl
  | some T =>
    simp only [headSlotOptC, headSlotOpt, headSlot, headSlotWalk_eq, ← teleDomAtC_eq, teleDomAtC]

theorem exprListEq_eq : ∀ (xs ys : List Expr), exprListEq xs ys = decide (xs = ys)
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    simp only [exprListEq, exprListEq_eq as bs, List.cons.injEq, Bool.decide_and]

/-- The walk against the rule's domain before its substitution is the walk against its instance:
a head domain that is the rule's domain under the same accumulator has the same instance. -/
theorem headSlotWalkR_eq (arg domR : Expr) (accR : List Expr) : ∀ (as acc : List Expr) (e : Expr),
    headSlotWalkR arg domR accR acc e as =
      headSlotWalk arg (Expr.instantiateListS domR accR 0) acc e as
  | as, acc, e => by
    cases e with
    | forallE dom b =>
      cases as with
      | nil => rw [headSlotWalkR.eq_def, headSlotWalk.eq_def]
      | cons a as' =>
        rw [headSlotWalkR.eq_def, headSlotWalk.eq_def]
        dsimp only
        rw [headSlotWalkR_eq arg domR accR as' (a :: acc) b, exprListEq_eq]
        have key : ((decide (dom = domR) && decide (acc = accR)) ||
            decide (Expr.instantiateListS dom acc 0 = Expr.instantiateListS domR accR 0)) =
            decide (Expr.instantiateListS dom acc 0 = Expr.instantiateListS domR accR 0) := by
          by_cases h1 : dom = domR
          · by_cases h2 : acc = accR
            · subst h1; subst h2; simp
            · simp [h2]
          · simp [h1]
        rw [key]
    | bvar i =>
      cases acc with
      | nil => rw [headSlotWalkR.eq_def, headSlotWalk.eq_def]
      | cons a' acc' =>
        rw [headSlotWalkR.eq_def, headSlotWalk.eq_def]
        dsimp only
        exact headSlotWalkR_eq arg domR accR as [] _
    | _ => rw [headSlotWalkR.eq_def, headSlotWalk.eq_def]
termination_by as acc => (as.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp +arith +decide)
    | (apply Prod.Lex.left; simp +arith +decide)

/-- The walk over the head's slots read before is the walk over the telescope. -/
theorem headSlotIn_eq (arg domR : Expr) (accR : List Expr) : ∀ (as acc : List Expr) (e : Expr),
    headSlotIn arg domR accR (headSlotsOf acc e as) = headSlotWalkR arg domR accR acc e as
  | as, acc, e => by
    cases e with
    | forallE dom b =>
      cases as with
      | nil => rw [headSlotsOf.eq_def, headSlotWalkR.eq_def]; rfl
      | cons a as' =>
        rw [headSlotsOf.eq_def, headSlotWalkR.eq_def]
        dsimp only
        rw [headSlotIn, headSlotIn_eq arg domR accR as' (a :: acc) b]
    | bvar i =>
      cases acc with
      | nil => rw [headSlotsOf.eq_def, headSlotWalkR.eq_def]; rfl
      | cons a' acc' =>
        rw [headSlotsOf.eq_def, headSlotWalkR.eq_def]
        dsimp only
        exact headSlotIn_eq arg domR accR as [] _
    | _ => rw [headSlotsOf.eq_def, headSlotWalkR.eq_def]; rfl
termination_by as acc => (as.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp +arith +decide)
    | (apply Prod.Lex.left; simp +arith +decide)

/-- The head-slot test over the head's slots of a firing. -/
theorem headSlotIn_opt (hT : Option Expr) (args : List Expr) (arg domR : Expr)
    (accR : List Expr) :
    headSlotIn arg domR accR (headSlotsOpt hT args) = headSlotOptR hT args arg domR accR := by
  cases hT with
  | none => rfl
  | some T => simp only [headSlotsOpt, headSlotOptR, headSlotIn_eq]

/-- The head-slot test at the rule's domain before its substitution. -/
theorem headSlotOptR_eq (hT : Option Expr) (args : List Expr) (arg domR : Expr)
    (accR : List Expr) :
    headSlotOptR hT args arg domR accR =
      headSlotOptC hT args arg (Expr.instantiateListS domR accR 0) := by
  cases hT <;> simp only [headSlotOptR, headSlotOptC, headSlotWalkR_eq]

/-- `headTypeOfM` simulates `headTypeOf` (`constTyAtM_spec` at the head). -/
theorem headTypeOfM_spec :
    ∀ (e : Expr) {s₀ : CState}, CSOK mode eager env s₀ →
      ⦃fun s => s = s₀⦄ headTypeOfM (mkFEnv env) e
      ⦃fun r s' => CSOK mode eager env s' ∧ r = headTypeOf env.find? e; ⊤⦄ := by
  intro e s₀ hs
  unfold headTypeOfM headTypeOf
  rw [mkFEnv_find_fun]
  split
  · next c ls _ =>
    cases hf : env.find? c with
    | none => sym only [conleche_grind] => vcgen <;> finish
    | some ci =>
      dsimp only
      by_cases hl : ls.length = ci.toConstantVal.levelParams.length
      · have hfind : (env.find? c).isSome = true := by rw [hf]; rfl
        have hT : constTyOf env c ls =
            ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams ls := by
          simp [constTyOf, hf]
        simp only [hl, ↓reduceIte]
        sym only [conleche_grind] =>
          vcgen [constTyAtM_spec (mode := mode) (eager := eager) (env := env) hs c c ls hfind] <;>
            finish
      · simp only [hl, ↓reduceIte]
        sym only [conleche_grind] => vcgen <;> finish
  · sym only [conleche_grind] => vcgen <;> finish

/-- The pure rule certificate at a bulk-instantiated telescope, stepped in the cached loop's
shape (`iotaCertsFull_instList_cons`). -/
theorem ruleCerts_instList_cons {m : Type → Type} [Monad m] (r : CoreFns m) (env : Env)
    (d : Nat) (eargs : List Expr) (hT : Option Expr) (ty : Expr) (acc : List Expr) (a : Expr)
    (rest : List Expr) :
    ruleCerts r env d eargs hT (ty.instantiateList acc) (a :: rest) =
      match ty, acc with
      | .forallE dom body, acc =>
          if headSlotOpt hT eargs a (dom.instantiateList acc) then
            ruleCerts r env d eargs hT (body.instantiateList (a :: acc)) rest
          else
            r.infer d a >>= fun ta => r.defeq d ta (dom.instantiateList acc) >>= fun c =>
            if c then ruleCerts r env d eargs hT (body.instantiateList (a :: acc)) rest
            else pure false
      | .bvar _, [] => pure false
      | .bvar k, acc@(_ :: _) =>
          ruleCerts r env d eargs hT ((Expr.bvar k).instantiateList acc) (a :: rest)
      | _, _ => pure false := by
  cases ty with
  | forallE dom body =>
    rw [Expr.instantiateList, ruleCerts.eq_2]; dsimp only; rw [Expr.instantiateList_cons]
  | bvar k => cases acc with
    | nil => rw [Expr.instantiateList_nil]; rfl
    | cons => rfl
  | _ => rw [Expr.instantiateList]; cases acc <;> rfl

/-- The bulk-accumulating rule certificate simulates its fueled original
(`iotaCertsFullCAux_spec`, with the head slot through `headSlotOptC_eq`). -/
theorem ruleCertsCAux_spec (ih : SSimC mode eager env f) {d : Nat} {eargs : List Expr}
    {hT : Option Expr} :
    ∀ {args : List Expr} {ty : Expr} {acc : List Expr} {s₀ : CState},
      CSOK mode eager env s₀ → Expr.WScoped d (ty.instantiateList acc) → AllWS d args →
      ⦃fun s => s = s₀⦄
        ruleCertsIAux mode (mkFEnv env) eager f d (headSlotsOpt hT eargs) ty acc args
      ⦃fun v s' => CSOK mode eager env s' ∧
          Runs (ruleCerts (fueledFns mode eager env) env d eargs hT (ty.instantiateList acc) args)
            v; ⊤⦄
  | [], _, _, _, _, _, _ => by
    sym only [conleche_grind, ruleCerts.eq_1] =>
      vcgen [ruleCertsIAux.eq_1] <;> finish
  | _ :: as, _, [], _, _, _, _ => by
    sym only [conleche_grind, ruleCerts_instList_cons, Expr.instantiateListS_spec,
        headSlotIn_opt, headSlotOptR_eq, headSlotOptC_eq] =>
      vcgen [ruleCertsIAux.eq_def, ih.infer_spec, ih.defeq_spec,
        ruleCertsCAux_spec ih (args := as)] <;> finish
  | a :: as, _, _ :: _, _, hs, _, _ => by
    sym only [conleche_grind, ruleCerts_instList_cons, Expr.instantiateList_nil,
        Expr.instantiateListS_spec, headSlotIn_opt, headSlotOptR_eq, headSlotOptC_eq] =>
      vcgen [ruleCertsIAux.eq_def, instListM_spec hs, ih.infer_spec, ih.defeq_spec,
        ruleCertsCAux_spec ih (args := as),
        ruleCertsCAux_spec ih (args := a :: as) (acc := [])] <;> finish
termination_by args _ acc => (args.length, acc.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; simp; done)
    | (apply Prod.Lex.right' <;> simp)

/-- `ruleCertsI` simulates its fueled original. -/
theorem ruleCertsC_spec (ih : SSimC mode eager env f) {d : Nat} {eargs : List Expr}
    {hT : Option Expr} {args : List Expr} {ty : Expr}
    {s₀ : CState} (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d ty) (hargs : AllWS d args) :
    ⦃fun s => s = s₀⦄ ruleCertsI mode (mkFEnv env) eager f d eargs hT ty args
    ⦃fun v s' => CSOK mode eager env s' ∧
        Runs (ruleCerts (fueledFns mode eager env) env d eargs hT ty args) v; ⊤⦄ := by
  sym only [conleche_grind, Expr.instantiateList_nil] =>
    vcgen [ruleCertsI.eq_def, ruleCertsCAux_spec ih] <;> finish

end Walks

section Walks2

variable {env : Env} {f : Nat}

/-- `ensureSortI` simulates its fueled original. -/
theorem ensureSortC_spec (ih : SSimC mode eager env f) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ ensureSortI mode (mkFEnv env) eager f d i
    ⦃fun v s' => CSOK mode eager env s' ∧ Runs (ensureSort (fueledFns mode eager env) env d i) v;
        ⊤⦄ := by
  sym only [conleche_grind, ensureSort] =>
    vcgen [ensureSortI.eq_def, ih.whnf_spec] <;> finish

/-- The cached twin computes the spec's `litToCtorIfNat`. -/
theorem litToCtorIfNatC_spec {s₀ : CState} (hs : CSOK mode eager env s₀) (i : Expr) :
    ⦃fun s => s = s₀⦄ litToCtorIfNatI (mkFEnv env) i
    ⦃fun r s' => CSOK mode eager env s' ∧ r = litToCtorIfNat env i; ⊤⦄ := by
  sym only [conleche_grind, litToCtorIfNat, mkFEnv_natLit] =>
    vcgen [litToCtorIfNatI] <;> finish

/-- The cached twin computes the spec's `litToCtor`. -/
theorem litToCtorC_spec {s₀ : CState} (hs : CSOK mode eager env s₀) (i : Expr) :
    ⦃fun s => s = s₀⦄ litToCtorI (mkFEnv env) i
    ⦃fun r s' => CSOK mode eager env s' ∧ r = litToCtor env i; ⊤⦄ := by
  by_cases hstr : ∃ s, i = .lit (.strVal s)
  · obtain ⟨s, rfl⟩ := hstr
    sym only [conleche_grind, litToCtor, mkFEnv_strLit] =>
      vcgen [litToCtorI] <;> finish
  · have hn : ∀ s, i ≠ .lit (.strVal s) := fun s hh => hstr ⟨s, hh⟩
    have h1 : litToCtorI (mkFEnv env) i = litToCtorIfNatI (mkFEnv env) i := by
      cases i with
      | lit l =>
        cases l with
        | strVal s => exact absurd rfl (hn s)
        | natVal n => rfl
      | _ => rfl
    have h2 : litToCtor env i = litToCtorIfNat env i := by
      cases i with
      | lit l =>
        cases l with
        | strVal s => exact absurd rfl (hn s)
        | natVal n => rfl
      | _ => rfl
    rw [h1, h2]
    exact litToCtorIfNatC_spec hs i

/-- The cached twin computes the spec's pure `unfoldDefinition`. -/
theorem unfoldDefinitionC_spec {s₀ : CState} (hs : CSOK mode eager env s₀) (i : Expr) :
    ⦃fun s => s = s₀⦄ unfoldDefinitionI (mkFEnv env) i
    ⦃fun o s' => CSOK mode eager env s' ∧ o = unfoldDefinition env i; ⊤⦄ := by
  sym only [conleche_grind, unfoldDefinition, constValAt?, mkFEnv_blk_elem] =>
    vcgen [unfoldDefinitionI, mkAppNM, constValAtM_spec hs] <;> finish

end Walks2

section Walks3

variable {env : Env} {f : Nat}

/-- `litMajorToCtorI` simulates its fueled original. -/
theorem litMajorToCtorC_spec (ih : SSimC mode eager env f) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ litMajorToCtorI mode (mkFEnv env) eager f d i
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs (litMajorToCtor (fueledFns mode eager env) env d i)
        r ∧
      Expr.WScoped d r; ⊤⦄ := by
  sym only [conleche_grind, litMajorToCtor, mkFEnv_strLit, strLitToConstructor_WScoped,
      litToCtorIfNat_WScoped] =>
    vcgen [litMajorToCtorI.eq_def, litToCtorIfNatC_spec hs, ih.whnf_spec] <;> finish

/-- `projLitToCtorI` simulates its fueled original. -/
theorem projLitToCtorC_spec (ih : SSimC mode eager env f) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ projLitToCtorI mode (mkFEnv env) eager f d i
    ⦃fun r s' => CSOK mode eager env s' ∧ Runs (projLitToCtor (fueledFns mode eager env) env d i) r
        ∧
      Expr.WScoped d r; ⊤⦄ := by
  sym only [conleche_grind, projLitToCtor, mkFEnv_strLit, strLitToConstructor_WScoped] =>
    vcgen [projLitToCtorI.eq_def, ih.whnf_spec] <;> finish

/-- `defeqSpineI` simulates its fueled original. -/
theorem defeqSpineC_spec (ih : SSimC mode eager env f) {d : Nat} {a b : Expr} {s₀ : CState}
    (hs : CSOK mode eager env s₀) (hwa : Expr.WScoped d a) (hwb : Expr.WScoped d b) :
    ⦃fun s => s = s₀⦄ defeqSpineI mode (mkFEnv env) eager f d a b
    ⦃fun v s' => CSOK mode eager env s' ∧ Runs (defeqSpine (fueledFns mode eager env) env d a b) v;
        ⊤⦄ := by
  sym only [conleche_grind, defeqSpine] =>
    vcgen [defeqSpineI.eq_def, isEquivListLM_spec hs, defEqListC_spec ih] <;> finish

end Walks3

section Walks4

variable {env : Env} {f : Nat}

/-- `reduceNat`'s dispatch in the cached twin's nested shape, one
constructor per level (the definition's overlapping wildcard gives a
conditional equation whose premise `grind` cannot discharge from the
nested arms' hypotheses). -/
theorem reduceNat_nested {m : Type → Type} [Monad m] [MonadExceptOf CheckError m]
    (r : CoreFns m) (env : Env) (d : Nat) (e : Expr) :
    reduceNat r env d e =
      match e with
      | .app f₁ b =>
        match f₁ with
        | .const c us =>
          match us with
          | [] => reduceNat r env d (.app (.const c []) b)
          | _ :: _ => pure none
        | .app f₂ a =>
          match f₂ with
          | .const c us =>
            match us with
            | [] => reduceNat r env d (.app (.app (.const c []) a) b)
            | _ :: _ => pure none
          | _ => pure none
        | _ => pure none
      | _ => pure none := by
  cases e with
  | app f₁ b =>
    cases f₁ with
    | const c us => cases us <;> rfl
    | app f₂ a => cases f₂ with
      | const c us => cases us <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

/-! ### The binary operation, found once

`reduceNatI` finds the operation by `NatBinOp.ofName?`; `reduceNat` tests the fourteen names
in turn and computes `natOpResult`.  The three facts below identify the two: an operation
found is one of the names, and its result is `natOpResult`'s; no operation found is none of
them. -/

theorem nameIsC_eq (c n : Name) : nameIsC c n = decide (c = n) := by
  unfold nameIsC
  by_cases h : c = n
  · subst h; simp
  · simp [h]

theorem NatBinOp.ofName?_eq (c : Name) :
    NatBinOp.ofName? c =
      if c = natAddName then some .add else if c = natSubName then some .sub
      else if c = natMulName then some .mul else if c = natPowName then some .pow
      else if c = natBeqName then some .beq else if c = natBleName then some .ble
      else if c = natDivName then some .div else if c = natModName then some .mod
      else if c = natGcdName then some .gcd else if c = natLandName then some .land
      else if c = natLorName then some .lor else if c = natXorName then some .xor
      else if c = natShiftLeftName then some .shiftLeft
      else if c = natShiftRightName then some .shiftRight else none := by
  simp only [NatBinOp.ofName?, nameIsC_eq, decide_eq_true_eq]

theorem NatBinOp.ofName?_some {c : Name} {op : NatBinOp} (h : NatBinOp.ofName? c = some op) :
    (c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
        c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
        c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
        c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
        c = natShiftLeftName ∨ c = natShiftRightName) ∧
      ∀ a b, natOpResult c a b = some (op.result a b) := by
  rw [NatBinOp.ofName?_eq] at h
  by_cases h1 : c = natAddName
  · rw [ite_eq_left h1] at h; cases h; subst h1; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h1] at h
  by_cases h2 : c = natSubName
  · rw [ite_eq_left h2] at h; cases h; subst h2; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : c = natMulName
  · rw [ite_eq_left h3] at h; cases h; subst h3; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h3] at h
  by_cases h4 : c = natPowName
  · rw [ite_eq_left h4] at h; cases h; subst h4; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h4] at h
  by_cases h5 : c = natBeqName
  · rw [ite_eq_left h5] at h; cases h; subst h5; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h5] at h
  by_cases h6 : c = natBleName
  · rw [ite_eq_left h6] at h; cases h; subst h6; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h6] at h
  by_cases h7 : c = natDivName
  · rw [ite_eq_left h7] at h; cases h; subst h7; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h7] at h
  by_cases h8 : c = natModName
  · rw [ite_eq_left h8] at h; cases h; subst h8; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h8] at h
  by_cases h9 : c = natGcdName
  · rw [ite_eq_left h9] at h; cases h; subst h9; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h9] at h
  by_cases h10 : c = natLandName
  · rw [ite_eq_left h10] at h; cases h; subst h10; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h10] at h
  by_cases h11 : c = natLorName
  · rw [ite_eq_left h11] at h; cases h; subst h11; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h11] at h
  by_cases h12 : c = natXorName
  · rw [ite_eq_left h12] at h; cases h; subst h12; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h12] at h
  by_cases h13 : c = natShiftLeftName
  · rw [ite_eq_left h13] at h; cases h; subst h13; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h13] at h
  by_cases h14 : c = natShiftRightName
  · rw [ite_eq_left h14] at h; cases h; subst h14; exact ⟨by simp, fun _ _ => rfl⟩
  rw [ite_eq_right h14] at h
  cases h
grind_pattern [conleche_grind] NatBinOp.ofName?_some => NatBinOp.ofName? c, some op

theorem NatBinOp.ofName?_none {c : Name} (h : NatBinOp.ofName? c = none) :
    ¬(c = natAddName ∨ c = natSubName ∨ c = natMulName ∨
        c = natPowName ∨ c = natBeqName ∨ c = natBleName ∨
        c = natDivName ∨ c = natModName ∨ c = natGcdName ∨
        c = natLandName ∨ c = natLorName ∨ c = natXorName ∨
        c = natShiftLeftName ∨ c = natShiftRightName) := by
  rw [NatBinOp.ofName?_eq] at h
  have h1 : ¬c = natAddName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h1] at h
  have h2 : ¬c = natSubName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h2] at h
  have h3 : ¬c = natMulName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h3] at h
  have h4 : ¬c = natPowName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h4] at h
  have h5 : ¬c = natBeqName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h5] at h
  have h6 : ¬c = natBleName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h6] at h
  have h7 : ¬c = natDivName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h7] at h
  have h8 : ¬c = natModName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h8] at h
  have h9 : ¬c = natGcdName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h9] at h
  have h10 : ¬c = natLandName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h10] at h
  have h11 : ¬c = natLorName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h11] at h
  have h12 : ¬c = natXorName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h12] at h
  have h13 : ¬c = natShiftLeftName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h13] at h
  have h14 : ¬c = natShiftRightName := fun e => by rw [ite_eq_left e] at h; cases h
  rw [ite_eq_right h14] at h
  simp only [not_or]; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
grind_pattern [conleche_grind] NatBinOp.ofName?_none => NatBinOp.ofName? c

/-- `reduceNatI` simulates its fueled original. -/
theorem reduceNatC_spec (ih : SSimC mode eager env f) {d : Nat} {i : Expr} {s₀ : CState}
    (hs : CSOK mode eager env s₀) (hw : Expr.WScoped d i) :
    ⦃fun s => s = s₀⦄ reduceNatI mode (mkFEnv env) eager f d i
    ⦃fun o s' => CSOK mode eager env s' ∧ Runs (reduceNat (fueledFns mode eager env) env d i) o ∧
      OptWS d o; ⊤⦄ := by
  sym only [conleche_grind, reduceNat_nested, reduceNat.eq_1, reduceNat.eq_2,
      mkFEnv_natLit, rawNatLitC?_spec] =>
    vcgen [reduceNatI.eq_def, maxNatSizeM, ih.whnf_spec] <;> finish

end Walks4

end ConLeche.Cached
