import SnArithmetic

/-!
# ANA-001 `SnKernel`: Certified-Step `(C, S)` Kernel (`Q-10`) & Minimal Renewal Bounds (`Q-08`)

Standalone `Init`-only Lean 4.35.0 module inside `SnPresentation`
(zero Mathlib, zero `sorry`, zero `admit`, zero `Classical.choice`, zero custom axioms).
`AuthorityEffect: None`.

Comparison and sameness follow the canonical `(C, S)` notation:
- `C` (`CR`, `CQ`): comparison map (`X → X → V`)
- `S` (`SR`, `SQ`): sameness predicate (`V → Prop`)
- `Pol`: response policy (`Policy P`), keeping `C` reserved for comparison
- `S_hist`: primitive glyph stock along a witnessed history `History First P`

Every successor in `History` carries explicit sufficiency, necessity, and Rule-I-priority
certificates (`Step`). No axiom asserts that a successor necessarily exists.
-/

namespace SnKernel

/-! ## 1. Primitive `(C, S)` Comparison, Sameness, and Distinctness -/

/-- Sameness predicate `S` applied to comparison `C a b`. -/
def Same {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    (a b : X) : Prop :=
  S (C a b)

/-- Witnessed non-sameness together with a diagonal sameness receipt yields `a ≠ b`.
Requires no metric, numerical zero, Boolean comparison, symmetry, or transitivity;
host equality and negation are explicit metatheoretic dependencies. -/
theorem distinct_of_receipts
    {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    {a b : X}
    (self : Same C S a a)
    (apart : ¬ Same C S a b) :
    a ≠ b := by
  intro h
  cases h
  exact apart self

/-- Without a diagonal receipt `Same C S a a`, non-sameness alone does not force `a ≠ b`. -/
theorem apart_without_diagonal_no_distinct :
    ∃ (C : Unit → Unit → Unit) (S : Unit → Prop),
      ¬ Same C S () () ∧ (() : Unit) = () :=
  ⟨fun _ _ => (), fun _ => False, fun h => h, rfl⟩

/-! ## 2. Report Obstruction (`RelO` & Equality Specialization `EqO`) -/

/-- General `(C_R, S_R, C_Q, S_Q)` obstruction: what the report treats as the same,
the demand treats as non-same. -/
def RelO {X R Q VR VQ : Type}
    (CR : R → R → VR) (SR : VR → Prop)
    (CQ : Q → Q → VQ) (SQ : VQ → Prop)
    (r : X → R) (q : X → Q) (a b : X) : Prop :=
  Same CR SR (r a) (r b) ∧ ¬ Same CQ SQ (q a) (q b)

/-- A witnessed `RelO` blocks any sameness-respecting descent `f : R → Q`
with `∀ x, f (r x) = q x`. -/
theorem relO_blocks_respecting_factor
    {X R Q VR VQ : Type}
    {CR : R → R → VR} {SR : VR → Prop}
    {CQ : Q → Q → VQ} {SQ : VQ → Prop}
    {r : X → R} {q : X → Q} {a b : X}
    (hO : RelO CR SR CQ SQ r q a b)
    (f : R → Q)
    (hRespects : ∀ u v, Same CR SR u v → Same CQ SQ (f u) (f v)) :
    ¬ ∀ x, f (r x) = q x := by
  intro hFac
  apply hO.2
  rw [← hFac a, ← hFac b]
  exact hRespects (r a) (r b) hO.1

/-- Equality specialization of `RelO`: `r a = r b ∧ q a ≠ q b`. -/
def EqO {X R Q : Type} (r : X → R) (q : X → Q) (a b : X) : Prop :=
  r a = r b ∧ q a ≠ q b

/-- An equality obstruction `EqO r q a b` blocks every factor `f : R → Q`
with `∀ x, f (r x) = q x`. -/
theorem eqO_blocks_factor
    {X R Q : Type} {r : X → R} {q : X → Q} {a b : X}
    (hO : EqO r q a b) :
    ¬ ∃ f : R → Q, ∀ x, f (r x) = q x := by
  rintro ⟨f, hFac⟩
  apply hO.2
  rw [← hFac a, ← hFac b, hO.1]

/-! ## 3. Certified-Step Kernel (`Stage`, `Demand`, `Policy`, `Step`, `History`, `S_additive`) -/

/-- A locally admitted presentation with primitive glyph stock `g`. -/
structure Stage (g : Nat) where
  Case   : Type
  Rep    : Type
  report : Case → Rep

/-- A requirement on the cases of a stage `P`. -/
structure Demand {g : Nat} (P : Stage g) where
  Need : Type
  need : P.Case → Need

/-- Obstruction on stage `P` relative to demand `N`. -/
def O {g : Nat} {P : Stage g} (N : Demand P) (a b : P.Case) : Prop :=
  EqO P.report N.need a b

/-- A candidate response extending or refining stage `P` by `fresh` new glyphs. -/
structure Response {g : Nat} (P : Stage g) where
  fresh   : Nat
  Rep'    : Type
  report' : P.Case → Rep'

/-- Resulting stage after applying a response `r` to `P`. -/
def Response.target {g : Nat} {P : Stage g} (r : Response P) : Stage (g + r.fresh) where
  Case   := P.Case
  Rep    := r.Rep'
  report := r.report'

/-- Preservation of old report distinctions: `report'` refines `P.report`. -/
def Preserves {g : Nat} {P : Stage g} (r : Response P) : Prop :=
  ∀ a b : P.Case, r.report' a = r.report' b → P.report a = P.report b

/-- Resolution of demand `N`: `report'` distinguishes every pair separated by `N.need`. -/
def Resolves {g : Nat} {P : Stage g} (N : Demand P) (r : Response P) : Prop :=
  ∀ a b : P.Case, r.report' a = r.report' b → N.need a = N.need b

/-- Declared admissibility and Rule-I internal-resource policy on responses from `P`. -/
structure Policy {g : Nat} (P : Stage g) where
  admissible          : Response P → Prop
  internal            : Response P → Prop
  internal_zero_fresh : ∀ r, internal r → r.fresh = 0

/-- A response is feasible when it is admissible, preserves prior distinctions, and resolves `N`. -/
def Feasible {g : Nat} {P : Stage g} (N : Demand P) (Pol : Policy P) (r : Response P) : Prop :=
  Pol.admissible r ∧ Preserves r ∧ Resolves N r

/-- Certified minimal-cost continuation step, enforcing Rule I before Rule II via `priority`. -/
structure Step {g : Nat} (P : Stage g) (N : Demand P) (Pol : Policy P) where
  a           : P.Case
  b           : P.Case
  obstruction : O N a b
  move        : Response P
  sufficient  : Feasible N Pol move
  necessary   : ∀ r, Feasible N Pol r → move.fresh ≤ r.fresh
  priority    : (∃ r, Feasible N Pol r ∧ Pol.internal r) → Pol.internal move

/-- Finite witnessed history from an admitted starting stage satisfying `First`. -/
inductive History (First : Prop) : {g : Nat} → Stage g → Type 1 where
  | start {g : Nat} (P : Stage g) (hFirst : First) : History First P
  | advance {g : Nat} {P : Stage g} (h : History First P) (N : Demand P) (Pol : Policy P)
      (s : Step P N Pol) : History First s.move.target

/-- Numerical glyph stock at the end of a witnessed history (`S^n = S(h) = g(end(h))`). -/
def S_hist {First : Prop} {g : Nat} {P : Stage g} (_ : History First P) : Nat :=
  g

/-- Additive glyph-stock law under retention across a certified step. -/
theorem S_additive
    {First : Prop}
    {g : Nat}
    {P : Stage g}
    (h : History First P)
    (N : Demand P)
    (Pol : Policy P)
    (s : Step P N Pol) :
    S_hist (History.advance h N Pol s) = S_hist h + s.move.fresh :=
  rfl

/-- Rule I (`priority`) blocks adding fresh glyphs whenever an internal repair is feasible. -/
theorem rule_one_blocks_unnecessary_fresh_glyph
    {g : Nat} {P : Stage g} {N : Demand P} {Pol : Policy P}
    (s : Step P N Pol)
    (hInt : ∃ r, Feasible N Pol r ∧ Pol.internal r) :
    s.move.fresh = 0 :=
  Pol.internal_zero_fresh s.move (s.priority hInt)

/-! ## 4. Concrete Certified Steps (`k = 1` Minimal Lift & `k = 0` Structural Growth) -/

private abbrev constFin1Stage : Stage 1 where
  Case   := Bool
  Rep    := Fin 1
  report := fun _ => ⟨0, Nat.zero_lt_one⟩

private abbrev constFin1Demand : Demand constFin1Stage where
  Need := Bool
  need := id

private def capPolicy : Policy constFin1Stage where
  admissible r := ∃ code : r.Rep' → Fin (1 + r.fresh), ∀ x y, code x = code y → x = y
  internal r := r.fresh = 0
  internal_zero_fresh _ h := h

private theorem capPolicy_forces_fresh_ge_one (r : Response constFin1Stage)
    (hFeas : Feasible constFin1Demand capPolicy r) :
    1 ≤ r.fresh := by
  rcases hFeas with ⟨⟨code, hInj⟩, _, hRes⟩
  cases hf : r.fresh with
  | zero =>
    have hSum : 1 + r.fresh = 1 := congrArg (1 + ·) hf
    have hLt0 : (code (r.report' false)).val < 1 :=
      Nat.lt_of_lt_of_eq (code (r.report' false)).isLt hSum
    have hLt1 : (code (r.report' true)).val < 1 :=
      Nat.lt_of_lt_of_eq (code (r.report' true)).isLt hSum
    have h0 : (code (r.report' false)).val = 0 := Nat.lt_one_iff.mp hLt0
    have h1 : (code (r.report' true)).val = 0 := Nat.lt_one_iff.mp hLt1
    have hEqCode : code (r.report' false) = code (r.report' true) := Fin.ext (h0.trans h1.symm)
    have hEqRep : r.report' false = r.report' true := hInj _ _ hEqCode
    exact Bool.noConfusion (hRes false true hEqRep)
  | succ k =>
    exact Nat.succ_le_succ (Nat.zero_le k)

/-- Concrete certified `Step` from a 1-glyph constant report on `Bool` to a 2-glyph separating report,
attaining `move.fresh = 1` with explicit sufficiency, necessity, and Rule-I priority proofs. -/
def first_minimal_lift_step : Step constFin1Stage constFin1Demand capPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  move :=
    { fresh := 1
      Rep' := Fin 2
      report' := fun b =>
        match b with
        | true  => ⟨1, Nat.lt_succ_self 1⟩
        | false => ⟨0, Nat.zero_lt_succ 1⟩ }
  sufficient := by
    refine ⟨⟨id, fun _ _ h => h⟩, fun _ _ _ => rfl, ?_⟩
    intro a b h
    cases a <;> cases b
    · rfl
    · exact Nat.noConfusion (congrArg Fin.val h)
    · exact Nat.noConfusion (congrArg Fin.val h)
    · rfl
  necessary := fun r hFeas => capPolicy_forces_fresh_ge_one r hFeas
  priority := by
    rintro ⟨r, hFeas, hInt⟩
    have hGe : 1 ≤ r.fresh := capPolicy_forces_fresh_ge_one r hFeas
    rw [hInt] at hGe
    exact absurd hGe (Nat.not_succ_le_zero 0)

private def constBoolStage : Stage 2 where
  Case   := Bool
  Rep    := Bool
  report := fun _ => false

private def constBoolDemand : Demand constBoolStage where
  Need := Bool
  need := id

private def freeInternalPolicy : Policy constBoolStage where
  admissible _ := True
  internal r := r.fresh = 0
  internal_zero_fresh _ h := h

/-- Concrete certified `Step` with `move.fresh = 0` that resolves a previously obstructed demand:
`k_n = 0` does not imply `P_{n+1} = P_n`. -/
def zero_glyph_growth_step : Step constBoolStage constBoolDemand freeInternalPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  move :=
    { fresh := 0
      Rep' := Bool
      report' := id }
  sufficient := ⟨trivial, fun _ _ _ => rfl, fun _ _ h => h⟩
  necessary := fun _ _ => Nat.zero_le _
  priority := fun _ => rfl

theorem zero_glyph_growth_gains_distinction :
    zero_glyph_growth_step.move.fresh = 0 ∧
      zero_glyph_growth_step.move.target.report false ≠
        zero_glyph_growth_step.move.target.report true :=
  ⟨rfl, Bool.noConfusion⟩

/-
`freeInternalPolicy` treats every zero-fresh response as internal, so it does not
test whether that readout was already admitted. `EvolutionStep.minimalLift`
requires `0 < k`, so that constructor cannot record the zero-glyph repair below.
-/

/-- The identity readout on the constant `Bool` collision, at zero fresh glyphs. -/
def boolIdentityMove : Response constBoolStage where
  fresh := 0
  Rep' := Bool
  report' := id

/-- Identity readout already admitted: the zero-glyph repair is internal. -/
def identityAdmittedPolicy : Policy constBoolStage where
  admissible r := r = boolIdentityMove
  internal r := r = boolIdentityMove
  internal_zero_fresh _ h := congrArg (fun s : Response constBoolStage => s.fresh) h

/-- Same readout admitted as a new operation: feasible at zero glyphs, not internal. -/
def newOperationPolicy : Policy constBoolStage where
  admissible r := r = boolIdentityMove
  internal _ := False
  internal_zero_fresh _ h := False.elim h

def identity_admitted_step : Step constBoolStage constBoolDemand identityAdmittedPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  move := boolIdentityMove
  sufficient := ⟨rfl, fun _ _ _ => rfl, fun _ _ h => h⟩
  necessary := fun _ _ => Nat.zero_le _
  priority := fun _ => rfl

def identity_new_operation_step : Step constBoolStage constBoolDemand newOperationPolicy where
  a := false
  b := true
  obstruction := ⟨rfl, Bool.noConfusion⟩
  move := boolIdentityMove
  sufficient := ⟨rfl, fun _ _ _ => rfl, fun _ _ h => h⟩
  necessary := fun _ _ => Nat.zero_le _
  priority := by
    rintro ⟨_, _, hInt⟩
    exact False.elim hInt

theorem same_repair_different_rule :
    identity_admitted_step.move = identity_new_operation_step.move ∧
      identity_admitted_step.move.fresh = 0 ∧
      identityAdmittedPolicy.internal identity_admitted_step.move ∧
      ¬ newOperationPolicy.internal identity_new_operation_step.move :=
  ⟨rfl, rfl, rfl, fun h => h⟩

/-! ## 5. Countermodel to Unconditional Continuation (`separated`) -/

/-- Two-case identity presentation: possesses witnessed difference (`false ≠ true`),
yet no need on `Bool` can exhibit an obstruction `O N a b`. -/
def separated : Stage 2 where
  Case   := Bool
  Rep    := Bool
  report := id

theorem separated_no_obstruction (N : Demand separated) :
    ¬ ∃ a b, O N a b := by
  rintro ⟨a, b, h⟩
  exact h.2 (congrArg N.need h.1)

theorem separated_no_step (N : Demand separated) (Pol : Policy separated) :
    Step separated N Pol → False :=
  fun s => separated_no_obstruction N ⟨s.a, s.b, s.obstruction⟩

/-- `Preserves` blocks merges: distinct old report values stay distinct. -/
theorem step_no_merge {g : Nat} {P : Stage g} (r : Response P) (h : Preserves r) :
    ∀ a b : P.Case, P.report a ≠ P.report b → r.report' a ≠ r.report' b :=
  fun a b hne heq => hne (h a b heq)

/-- The obstructing pair is split: `Resolves` cannot keep `report'` together. -/
theorem step_splits_witness
    {g : Nat} {P : Stage g} {N : Demand P} {Pol : Policy P} (s : Step P N Pol) :
    s.move.report' s.a ≠ s.move.report' s.b :=
  fun h => s.obstruction.2 (s.sufficient.2.2 s.a s.b h)

private theorem preserves_separated
    {g : Nat} {P : Stage g} (r : Response P) (hP : Preserves r) {xs : List P.Case}
    (h : List.Pairwise (fun a b => P.report a ≠ P.report b) xs) :
    List.Pairwise (fun a b => r.report' a ≠ r.report' b) xs := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hnot htail ih =>
    exact List.Pairwise.cons (fun y hy heq => hnot y hy (hP _ _ heq)) ih

private theorem reportSeparated_nodup
    {X R : Type} {report : X → R} {xs : List X}
    (h : List.Pairwise (fun a b => report a ≠ report b) xs) : List.Nodup xs := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hnot htail ih =>
    exact List.Pairwise.cons (fun y hy heq => hnot y hy (congrArg report heq)) ih

private theorem separated_unique
    {X R : Type} {report : X → R} {xs : List X}
    (h : List.Pairwise (fun a b => report a ≠ report b) xs)
    {y z : X} (hy : y ∈ xs) (hz : z ∈ xs) (heq : report y = report z) : y = z := by
  induction xs generalizing y z with
  | nil => cases hy
  | cons _ _ ih =>
    rw [List.pairwise_cons] at h
    cases hy with
    | head =>
      cases hz with
      | head => rfl
      | tail _ hz => exact absurd heq (h.1 z hz)
    | tail _ hy =>
      cases hz with
      | head => exact absurd heq.symm (h.1 y hy)
      | tail _ hz => exact ih h.2 hy hz heq

private def firstSame {X R : Type} [DecidableEq R] (report : X → R) (a : X) :
    List X → Option X
  | [] => none
  | y :: ys => if report y = report a then some y else firstSame report a ys

private theorem firstSame_none
    {X R : Type} [DecidableEq R] (report : X → R) (a : X) :
    ∀ {ys : List X}, firstSame report a ys = none → ∀ y ∈ ys, report y ≠ report a
  | [], _, y, hy => nomatch hy
  | z :: ys, h, y, hy => by
    unfold firstSame at h
    cases hz : decide (report z = report a) with
    | true =>
      rw [decide_eq_true_eq] at hz
      simp [hz] at h
    | false =>
      rw [decide_eq_false_iff_not] at hz
      simp [hz] at h
      cases List.mem_cons.mp hy with
      | inl hy =>
        subst hy
        exact hz
      | inr hy =>
        exact firstSame_none report a h y hy

private theorem firstSame_some
    {X R : Type} [DecidableEq R] (report : X → R) (a : X) :
    ∀ {ys : List X} {y : X}, firstSame report a ys = some y → y ∈ ys ∧ report y = report a
  | [], y, h => nomatch h
  | z :: ys, y, h => by
    unfold firstSame at h
    cases hz : decide (report z = report a) with
    | true =>
      rw [decide_eq_true_eq] at hz
      simp [hz] at h
      cases h
      exact ⟨List.Mem.head _, hz⟩
    | false =>
      rw [decide_eq_false_iff_not] at hz
      simp [hz] at h
      have ⟨hm, hr⟩ := firstSame_some report a h
      exact ⟨List.Mem.tail _ hm, hr⟩

/-- One certified step strictly lengthens any old-report-separated list.
Report equality is searched, so both report carriers need `DecidableEq`.
`Response.target` keeps `Case`, including when `fresh = 0`. -/
theorem step_extends_separated
    {g : Nat} {P : Stage g} {N : Demand P} {Pol : Policy P}
    (s : Step P N Pol) [DecidableEq P.Rep] [DecidableEq s.move.Rep']
    (reps : List P.Case)
    (hsep : List.Pairwise (fun a b => P.report a ≠ P.report b) reps) :
    ∃ x : P.Case, x ∉ reps ∧
      List.Pairwise (fun a b => s.move.report' a ≠ s.move.report' b) (x :: reps) := by
  have hPres := s.sufficient.2.1
  have hSplit := step_splits_witness s
  have hSame := s.obstruction.1
  have hOld : List.Pairwise (fun a b => s.move.report' a ≠ s.move.report' b) reps :=
    preserves_separated s.move hPres hsep
  cases hfind : firstSame P.report s.a reps with
  | none =>
    refine ⟨s.a, ?_, List.Pairwise.cons ?_ hOld⟩
    · intro ha
      exact firstSame_none P.report s.a hfind s.a ha rfl
    · intro y hy heq
      exact firstSame_none P.report s.a hfind y hy (hPres s.a y heq).symm
  | some y =>
    have ⟨hy, hry⟩ := firstSame_some P.report s.a hfind
    cases decEq (s.move.report' y) (s.move.report' s.a) with
    | isTrue hya =>
      refine ⟨s.b, ?_, List.Pairwise.cons ?_ hOld⟩
      · intro hb
        have hby : s.b = y :=
          separated_unique hsep hb hy (hSame.symm.trans hry.symm)
        exact hSplit (hya.symm.trans (congrArg s.move.report' hby.symm))
      · intro z hz heq
        have hrz : P.report s.b = P.report z := hPres s.b z heq
        have hzy : z = y :=
          separated_unique hsep hz hy ((hrz.symm.trans hSame.symm).trans hry.symm)
        exact hSplit (hya.symm.trans (hzy ▸ heq).symm)
    | isFalse hya =>
      refine ⟨s.a, ?_, List.Pairwise.cons ?_ hOld⟩
      · intro ha
        have hay : s.a = y := separated_unique hsep ha hy hry.symm
        exact hya (congrArg s.move.report' hay.symm)
      · intro z hz heq
        have hrz : P.report s.a = P.report z := hPres s.a z heq
        have hzy : z = y :=
          separated_unique hsep hz hy (hrz.symm.trans hry.symm)
        exact hya (hzy ▸ heq).symm

/-- A duplicate-free list of `Fin n` has length at most `n`. -/
theorem nodup_fin_length_le {n : Nat} (xs : List (Fin n)) (h : List.Nodup xs) :
    xs.length ≤ n := by
  apply Nat.not_lt.mp
  intro hlt
  have hsucc : n + 1 ≤ xs.length := Nat.succ_le_of_lt hlt
  let f : Fin (n + 1) → Fin n := fun i => xs[i.val]'(Nat.lt_of_lt_of_le i.isLt hsucc)
  have hinj : ∀ a b : Fin (n + 1), f a = f b → a = b := by
    intro a b heq
    have hi : a.val < xs.length := Nat.lt_of_lt_of_le a.isLt hsucc
    have hj : b.val < xs.length := Nat.lt_of_lt_of_le b.isLt hsucc
    exact Fin.ext (List.Nodup.eq_of_getElem_eq h hi hj heq)
  exact SnArithmetic.SnNat.pigeonhole_fin n ⟨f, hinj⟩

/-- Number of `advance` constructors. Zero-glyph steps count. -/
def History.advances {First : Prop} :
    {g : Nat} → {P : Stage g} → History First P → Nat
  | _, _, .start _ _ => 0
  | _, _, .advance h _ _ _ => History.advances h + 1

/-- `reps` is separated by the report at the stage where `h` starts.
`History` does not store that report; this reads it off the `start` constructor. -/
def History.initialSeparated {First : Prop} :
    {g : Nat} → {P : Stage g} → History First P → List P.Case → Prop
  | _, P, .start _ _, reps => List.Pairwise (fun a b => P.report a ≠ P.report b) reps
  | _, _, .advance h _ _ _, reps => History.initialSeparated h reps

/-- Decidable equality for each report carrier along `h`.
`Stage.Rep` does not provide it, and extending a separated list compares those values. -/
inductive ReportDec {First : Prop} :
    {g : Nat} → {P : Stage g} → History First P → Type 1 where
  | start {g : Nat} {P : Stage g} {hFirst : First} (_ : DecidableEq P.Rep) :
      ReportDec (History.start P hFirst)
  | advance {g : Nat} {P : Stage g} {h : History First P} {N : Demand P}
      {Pol : Policy P} {s : Step P N Pol}
      (prev : ReportDec h) (_ : DecidableEq P.Rep) (_ : DecidableEq s.move.Rep') :
      ReportDec (History.advance h N Pol s)

/-- Each advance adds one case to a list separated by the starting report.
The renewal repertoire is not applied to the next stage's cases or obligations. -/
theorem history_separated_growth
    {First : Prop} {g : Nat} {P : Stage g} {h : History First P} (dec : ReportDec h) :
    ∀ reps : List P.Case, History.initialSeparated h reps →
      ∃ ext : List P.Case,
        List.Pairwise (fun a b => P.report a ≠ P.report b) ext ∧
        ext.length = reps.length + History.advances h := by
  induction dec with
  | start _ =>
    intro reps hsep
    exact ⟨reps, hsep, by simp [History.advances]⟩
  | @advance _ P hPrev _ _ s _ dOld dNew ih =>
    intro reps hsep
    obtain ⟨ext, hext, hlen⟩ := ih reps hsep
    have hgrow :=
      @step_extends_separated _ P _ _ s dOld dNew ext hext
    obtain ⟨x, _, hx⟩ := hgrow
    refine ⟨x :: ext, hx, ?_⟩
    show ext.length + 1 = reps.length + (History.advances hPrev + 1)
    rw [hlen]
    exact Nat.add_assoc reps.length (History.advances hPrev) 1

/-- `advances h + reps.length ≤ card` when `reps` is separated by the starting report
and every duplicate-free list of cases has length at most `card`.
Zero-glyph advances count. If `reps` is shorter than the full image, the bound is looser. -/
theorem history_advances_le_image_gap
    {First : Prop} {g : Nat} {P : Stage g} {h : History First P} (dec : ReportDec h)
    (reps : List P.Case) (hsep : History.initialSeparated h reps) (card : Nat)
    (hcard : ∀ xs : List P.Case, List.Nodup xs → xs.length ≤ card) :
    History.advances h + reps.length ≤ card := by
  obtain ⟨ext, hext, hlen⟩ := history_separated_growth dec reps hsep
  have hle : ext.length ≤ card := hcard ext (reportSeparated_nodup hext)
  have : reps.length + History.advances h ≤ card := by
    rw [← hlen]
    exact hle
  simpa [Nat.add_comm] using this

/-- A starting separated list as long as every duplicate-free case list blocks every advance. -/
theorem image_full_blocks_advance
    {First : Prop} {g : Nat} {P : Stage g} {h : History First P} (dec : ReportDec h)
    (reps : List P.Case) (hsep : History.initialSeparated h reps)
    (hcard : ∀ xs : List P.Case, List.Nodup xs → xs.length ≤ reps.length) :
    History.advances h = 0 := by
  have hle := history_advances_le_image_gap dec reps hsep reps.length hcard
  have : History.advances h + reps.length ≤ 0 + reps.length := by
    simpa using hle
  exact Nat.le_zero.mp ((Nat.add_le_add_iff_right).mp this)

/-- One step is impossible once a separated list is already as long as every duplicate-free list.
`separated_no_step` does not use this search. -/
theorem no_step_of_full_separation
    {g : Nat} {P : Stage g} {N : Demand P} {Pol : Policy P}
    (s : Step P N Pol) [DecidableEq P.Rep] [DecidableEq s.move.Rep']
    (reps : List P.Case)
    (hsep : List.Pairwise (fun a b => P.report a ≠ P.report b) reps)
    (hcard : ∀ xs : List P.Case, List.Nodup xs → xs.length ≤ reps.length) :
    False := by
  obtain ⟨x, _, hx⟩ := step_extends_separated s reps hsep
  have hle := hcard (x :: reps) (reportSeparated_nodup hx)
  have : reps.length + 1 ≤ reps.length := by
    simpa [List.length_cons] using hle
  exact Nat.not_succ_le_self _ this

/-- Boundary witness against unrestricted self-counting growth: `{0, 1, 3}` already contains its length `3`. -/
theorem self_containing_repertoire_halts :
    ([0, 1, 3] : List Nat).length ∈ ([0, 1, 3] : List Nat) :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-! ## 6. Prompt 14 / `Q-08`: Endogenous Renewal Investigation against `SnArithmetic.FirstAdmission` -/

/-- Any `FirstAdmissionSystem` satisfying all four first-admission terms exhibits a concrete
equality obstruction `EqO` against any 1-slot constant report, blocking a 1-slot decoder. -/
theorem first_admission_forces_eqO_on_constant_report
    (F : SnArithmetic.FirstAdmission.FirstAdmissionSystem)
    (hRep : SnArithmetic.FirstAdmission.T_report F)
    (hRet : SnArithmetic.FirstAdmission.T_retain F)
    (hDist : SnArithmetic.FirstAdmission.T_distinct F)
    (hRen : SnArithmetic.FirstAdmission.T_renew F) :
    ∃ r0 r1 : F.R, r1 ≠ r0 ∧
      EqO (fun _ : F.R => ()) F.val1 r0 r1 ∧
      ¬ ∃ f : Unit → F.M, ∀ x, f () = F.val1 x := by
  rcases SnArithmetic.FirstAdmission.first_four_terms_force_second_distinct_report
      F hRep hRet hDist hRen with ⟨r0, r1, hNe, hVal0, hVal1⟩
  have hDiffVal : F.val1 r0 ≠ F.val1 r1 := by
    rw [hVal0, hVal1]
    exact F.lblNe
  have hObs : EqO (fun _ : F.R => ()) F.val1 r0 r1 := ⟨rfl, hDiffVal⟩
  exact ⟨r0, r1, hNe, hObs, eqO_blocks_factor hObs⟩

/-- Minimal abstract regime for testing `Q-08` (no `Nat` required in `R` or `M`):
retained repertoire `L : List R`, meaning map `val : R → M`, and repertoire summary `summary : List R → M`. -/
structure EndogenousRegime where
  R       : Type
  M       : Type
  val     : R → M
  summary : List R → M

/-- `NovelSummary E L` states that no currently retained element in `L` already denotes `summary L`. -/
def NovelSummary (E : EndogenousRegime) (L : List E.R) : Prop :=
  ∀ r ∈ L, E.val r ≠ E.summary L

/-- `RenewAt E L` states that the demand to report `summary L` is satisfied by some `r_new : E.R`. -/
def RenewAt (E : EndogenousRegime) (L : List E.R) : Prop :=
  ∃ r_new : E.R, E.val r_new = E.summary L

/-- Under `NovelSummary E L` and `RenewAt E L`, the renewing report `r_new` cannot belong to `L`. -/
theorem minimal_renewal_forces_fresh_report
    (E : EndogenousRegime) (L : List E.R)
    (hNov : NovelSummary E L) (hRen : RenewAt E L) :
    ∃ r_new : E.R, r_new ∉ L ∧ E.val r_new = E.summary L := by
  rcases hRen with ⟨r_new, hVal⟩
  exact ⟨r_new, fun hMem => hNov r_new hMem hVal, hVal⟩

/-- Whenever `r_new` (from `NovelSummary` and `RenewAt`) collides under a report `rep` with a
retained `r ∈ L`, an equality obstruction `EqO rep E.val r r_new` is forced. -/
theorem minimal_renewal_forces_obstruction_on_collapse
    {Rep : Type} (E : EndogenousRegime) (L : List E.R) (rep : E.R → Rep)
    (hNov : NovelSummary E L)
    (r_new : E.R) (hVal : E.val r_new = E.summary L)
    (r : E.R) (hr : r ∈ L) (hCol : rep r = rep r_new) :
    EqO rep E.val r r_new :=
  ⟨hCol, fun hEq => hNov r hr (hEq.trans hVal)⟩

/-- Countermodel dropping `NovelSummary`: `[0, 1, 3]` satisfies `RenewAt` with `3 ∈ [0, 1, 3]`,
so no new report outside `L` is forced. -/
abbrev selfContainingRegime : EndogenousRegime where
  R       := Nat
  M       := Nat
  val     := id
  summary := List.length

theorem cm_drop_novel_summary_self_containing :
    ¬ NovelSummary selfContainingRegime [0, 1, 3] ∧
      RenewAt selfContainingRegime [0, 1, 3] ∧
      (3 : Nat) ∈ ([0, 1, 3] : List Nat) ∧
      selfContainingRegime.val 3 = selfContainingRegime.summary [0, 1, 3] := by
  refine ⟨?_, ⟨3, rfl⟩, List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)), rfl⟩
  intro hNov
  exact hNov 3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl

/-- Bundle of the four single-term omission countermodels in `SnArithmetic.FirstAdmission`,
confirming none of the four first-admission terms can be dropped while still forcing a second report. -/
theorem first_admission_four_term_independence_bundle :
    ¬ SnArithmetic.FirstAdmission.T_report SnArithmetic.FirstAdmission.cmDropReportOnly ∧
    ¬ SnArithmetic.FirstAdmission.T_retain SnArithmetic.FirstAdmission.cmDropRetainExternal ∧
    ¬ SnArithmetic.FirstAdmission.T_distinct SnArithmetic.FirstAdmission.cmDropDistinctRebind ∧
    ¬ SnArithmetic.FirstAdmission.T_renew SnArithmetic.FirstAdmission.cmDropRenewOneShot :=
  ⟨SnArithmetic.FirstAdmission.cm_fa_drop_report_only_singleton.1,
   SnArithmetic.FirstAdmission.cm_fa_drop_retain_external.2.1,
   SnArithmetic.FirstAdmission.cm_fa_drop_distinct_rebind.2.2.1,
   SnArithmetic.FirstAdmission.cm_fa_drop_renew_one_shot.2.2.2.1⟩

/-! ## 7. Anti-Admission Erasure Accounting (`Q-09` Boundary) -/

/-- Surviving glyph count under admission (`g_new`) and erasure (`g_erased`). -/
def surviving (g_curr g_new g_erased : Nat) : Nat :=
  g_curr + g_new - g_erased

theorem retention_branch_additive (g_curr g_new : Nat) :
    surviving g_curr g_new 0 = g_curr + g_new :=
  rfl

theorem erasure_breaks_monotonicity :
    surviving 2 0 1 < 2 := by
  decide

/-! ## 8. Axiom Audit (`#print axioms`) -/

#print axioms distinct_of_receipts
#print axioms apart_without_diagonal_no_distinct
#print axioms relO_blocks_respecting_factor
#print axioms eqO_blocks_factor
#print axioms S_additive
#print axioms rule_one_blocks_unnecessary_fresh_glyph
#print axioms first_minimal_lift_step
#print axioms zero_glyph_growth_step
#print axioms zero_glyph_growth_gains_distinction
#print axioms separated_no_obstruction
#print axioms separated_no_step
#print axioms same_repair_different_rule
#print axioms identity_admitted_step
#print axioms identity_new_operation_step
#print axioms step_no_merge
#print axioms step_splits_witness
#print axioms step_extends_separated
#print axioms nodup_fin_length_le
#print axioms history_separated_growth
#print axioms history_advances_le_image_gap
#print axioms image_full_blocks_advance
#print axioms no_step_of_full_separation
#print axioms self_containing_repertoire_halts
#print axioms first_admission_forces_eqO_on_constant_report
#print axioms minimal_renewal_forces_fresh_report
#print axioms minimal_renewal_forces_obstruction_on_collapse
#print axioms cm_drop_novel_summary_self_containing
#print axioms first_admission_four_term_independence_bundle
#print axioms retention_branch_additive
#print axioms erasure_breaks_monotonicity

end SnKernel
