import Aleph.«0.0.0.0.0.Mark»
import Aleph.«0.0.0.0.0.MinusOne»
import Aleph.«0.0.0.0.1.Relation»
import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.0.0.0.4.Refinement»
import Aleph.«0.0.1.0.0.PointedRelations»
import Aleph.«0.1.1.0.0.GeneratedCounting»
import Aleph.«0.1.1.0.1.PairQuotient»
import Aleph.«0.4.1.13.12.CoupledEdgeKernels»

/-!
# Aleph.GenerativeReconstruction — 20-Item Cross-Rung Reconstruction Index

AuthorityEffect: None.

Relocated from `0.0.0.0.8.GenerativeReconstruction.lean` to adapter rung
`0.9.1.0.2` (removing the R0 anthology violation and the unused
`CriterionRetention` import). Each item delegates to its canonical owner where
one exists and pairs a positive statement with an obstruction or countermodel.

Scope honesty: these 20 constructions are NOT all derived from bare
`Aleph.MinusOne.Confrontation` alone; each item spends its explicitly stated
host or canonical-owner terms (`PreMark.Read`, `PtdRel`, `Tally`,
`PairQuotient`, `Int`, `Z3`, `CoupledSection`, bicyclic `Nat × Nat`).

Repairs over the retired `0.0.0.0.8` file:
- `R02`: delegates to `Aleph.Mark.only_read`.
- `R03`: delegates to `Aleph.PointedRelations.d2_initial`.
- `R04`: adds an explicit non-injective obstruction witness (`r04_const_bool_obstructed`).
- `R07`: adds an explicit fiber-splitting non-descent witness (`r07_split_fiber_no_descent`).
- `R10`: uses `Aleph.Refinement.joint_universal` (not just idempotence).
- `R12`: delegates to `Aleph.GeneratedCounting.Tally` and `tally_inj`.
- `R14`/`R16`: delegate to `Aleph.Arithmetic.PairQuotient` (no duplicate definition).
- `R17`: defines `CoordVec.l1` explicitly and keeps the `Z3` cochain falsifier.
- `R19`: delegates to repaired `Aleph.MinusOne.coupled_two_edge_nontrivial_kernels_sound`
  with explicit boundary-pinning hypotheses.
- `R20`: replaces the broken constant-`Bool` `lfEval` with a genuine retract
  pair on `Nat × Nat` (`F (L s) = s` for all `s`, `L (F (0, 0)) = (1, 1) ≠ (0, 0)`,
  and explicit word normal form `r20_word_normal_form`).

Zero `sorry`, zero `admit`, zero custom axioms, zero Mathlib.
-/

set_option autoImplicit false

namespace Aleph.GenerativeReconstruction

universe u v w

open Aleph.MinusOne

/-! ## R01 — Equality and Distinction -/

theorem r01_distinction_from_coherent {S : Confrontation.{u}} (hCoh : Coherent S)
    {t₁ t₂ : S.Tok} (hdem : LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩)
    (hne : S.verdict t₁ ≠ S.verdict t₂) :
    ¬ LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ :=
  coherent_opposite_verdict_separates_adm hCoh hdem hne

theorem r01_nonhit_not_transitive :
    HasMiss g3System g3Loc10 g3Loc11 ∧ (¬ HasHit g3System g3Loc10 g3Loc11) ∧
    HasMiss g3System g3Loc11 g3Loc12 ∧ (¬ HasHit g3System g3Loc11 g3Loc12) ∧
    HasHit g3System g3Loc10 g3Loc12 ∧ (¬ HasMiss g3System g3Loc10 g3Loc12) :=
  g3_not_transitive

/-! ## R02 — PreMark / Mark Boundary -/

theorem r02_mark_collapses_reader (r : Aleph.PreMark.Read Aleph.Mark.Presentation)
    (h : Aleph.PreMark.Natural r) (X : Type) (a : Aleph.Mark.Presentation → X) :
    r X a = a Aleph.Mark.token :=
  Aleph.Mark.only_read r h X a

theorem r02_mark_no_witnessed : ¬ Nonempty (Aleph.Relation.Witnessed Aleph.Mark.Presentation) :=
  Aleph.Relation.mark_no_witnessed

theorem r02_no_anonymous_choice (r : Aleph.PreMark.Read Bool)
    (h : Aleph.PreMark.Natural r) : r Bool Bool.not ≠ r Bool id :=
  Aleph.PreMark.noAnonymousChoice r h

/-! ## R03 — Relations & Pointed Initiality -/

theorem r03_d2_initial : Aleph.PointedRelations.Initial Aleph.PointedRelations.d2 :=
  Aleph.PointedRelations.d2_initial

theorem r03_asymmetry_blocks_symmetry :
    ¬ ∃ Sym : Port Unit → Port Unit → Prop,
      (∀ p q, Sym p q → Sym q p) ∧
      (∀ p q, Sym p q ↔ HasHit singleWitness p q) :=
  symmetric_apartness_refuted_by_single_witness

/-! ## R04 — Functions (Injectivity as Zero Obstruction Pairs) -/

def Injective {X : Type u} {Y : Type v} (f : X → Y) : Prop :=
  ∀ a b : X, f a = f b → a = b

theorem r04_injective_iff_no_obstruction_dec {X : Type u} {Y : Type v} [DecidableEq X]
    (f : X → Y) :
    Injective f ↔ ∀ a b : X, ¬ Aleph.Obstruction.O f id a b := by
  constructor
  · intro hinj a b ⟨hf, hne⟩
    exact hne (hinj a b hf)
  · intro hno a b hf
    by_cases h : a = b
    · exact h
    · exact False.elim (hno a b ⟨hf, h⟩)

theorem r04_no_obstruction_implies_dneg_injective {X : Type u} {Y : Type v}
    (f : X → Y) (hno : ∀ a b : X, ¬ Aleph.Obstruction.O f id a b)
    (a b : X) (hf : f a = f b) : ¬ (a ≠ b) :=
  fun hne => hno a b ⟨hf, hne⟩

/-- Obstruction witness for R04: the constant report on `Bool` fails injectivity. -/
theorem r04_const_bool_obstructed :
    Aleph.Obstruction.O (fun _ : Bool => ()) id false true ∧
    ¬ Injective (fun _ : Bool => ()) :=
  ⟨⟨rfl, by decide⟩, fun hinj => Bool.noConfusion (hinj false true rfl)⟩

/-! ## R05 — Functions (Partiality & Refusal Sections) -/

structure PartialSection (A : Type u) (B : Type v) where
  up    : A → B
  down  : B → Option A
  image : ∀ a b, down b = some a ↔ up a = b

theorem r05_partial_section_cancel {A : Type u} {B : Type v} (s : PartialSection A B) (a : A) :
    s.down (s.up a) = some a :=
  (s.image a (s.up a)).mpr rfl

theorem r05_partial_section_refuses_iff {A : Type u} {B : Type v} (s : PartialSection A B) (b : B) :
    s.down b = none ↔ ∀ a, s.up a ≠ b := by
  constructor
  · intro h a e
    have k := (s.image a b).mpr e
    rw [h] at k
    cases k
  · intro h
    cases e : s.down b with
    | none => rfl
    | some a => exact False.elim (h a ((s.image a b).mp e))

theorem r05_refusal_blocks_decoder {X : Type u} {R : Type v} {Act : Type w}
    (step : X → Act → Option X) (rep : X → R) (a : Act)
    (x y z : X) (same : rep x = rep y)
    (hx : step x a = none) (hy : step y a = some z) :
    ¬ Aleph.Obstruction.Factors rep (fun s => (step s a).map rep) := by
  apply Aleph.Obstruction.O_blocks_factors rep (fun s => (step s a).map rep) (a := x) (b := y)
  refine ⟨same, ?_⟩
  change (step x a).map rep ≠ (step y a).map rep
  rw [hx, hy]
  intro e
  cases e

/-! ## R06 — Composition (Action Words & Postprocessing Monotonicity) -/

def runAct {X : Type u} {C : Type v} (step : C → X → X) : List C → X → X
  | [], x => x
  | k :: w, x => runAct step w (step k x)

theorem r06_run_append {X : Type u} {C : Type v} (step : C → X → X)
    (u v : List C) (x : X) :
    runAct step (u ++ v) x = runAct step v (runAct step u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons k u ih => exact ih (step k x)

theorem r06_postprocess_preserves_O {X : Type u} {R : Type v} {Q : Type w} {T : Type}
    {pi : X → R} {need : X → Q} {a b : X}
    (h : Aleph.Obstruction.O pi need a b) (g : R → T) :
    Aleph.Obstruction.O (fun x => g (pi x)) need a b :=
  ⟨congrArg g h.1, h.2⟩

theorem r06_chaining_breaks_rolePreserving : ¬ RolePreserving g3System :=
  g3_not_rolePreserving

/-! ## R07 — Equivalence and Quotient (Realized Report Fibers) -/

theorem r07_realized_fiber_decode_iff {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    (∃ decode : Aleph.Obstruction.RealizedReportFiber pi → Q,
      ∀ a, decode (Quotient.mk (Aleph.Obstruction.ReportKernel pi) a) = need a) ↔
    (∀ a b, pi a = pi b → need a = need b) :=
  Aleph.Obstruction.realized_fiber_decode_iff pi need

/-- Obstruction witness for R07: `keepCase` does not descend to `RealizedReportFiber pi`. -/
theorem r07_split_fiber_no_descent :
    ¬ ∃ decode : Aleph.Obstruction.RealizedReportFiber Aleph.Report.pi → Aleph.Report.Occasion,
      ∀ a, decode (Quotient.mk (Aleph.Obstruction.ReportKernel Aleph.Report.pi) a) =
        Aleph.Report.keepCase a := by
  intro h
  have hconst := (r07_realized_fiber_decode_iff Aleph.Report.pi Aleph.Report.keepCase).mp h
  exact Aleph.Report.cases_distinct (hconst .alpha .omega Aleph.Report.report_identifies)

/-! ## R08 — Behavioral Equivalence (Continuation Congruence) -/

def obsEq {X : Type u} {C : Type v} {O : Type w}
    (step : C → X → X) (obs : X → O) (x y : X) : Prop :=
  ∀ w : List C, obs (runAct step w x) = obs (runAct step w y)

theorem r08_obsEq_step {X : Type u} {C : Type v} {O : Type w}
    (step : C → X → X) (obs : X → O) (k : C) {x y : X}
    (h : obsEq step obs x y) : obsEq step obs (step k x) (step k y) :=
  fun w => h (k :: w)

def ctxStep : Idx3 → Idx3
  | .i0 => .i2
  | .i1 => .i1
  | .i2 => .i2

def ctxObs : Idx3 → Bool
  | .i0 => false
  | .i1 => false
  | .i2 => true

theorem r08_pointwise_eq_not_congruence :
    ctxObs .i0 = ctxObs .i1 ∧
    ctxObs (ctxStep .i0) ≠ ctxObs (ctxStep .i1) ∧
    ¬ Aleph.Obstruction.Factors ctxObs (fun s => ctxObs (ctxStep s)) := by
  refine ⟨rfl, (fun h => by cases h), ?_⟩
  exact Aleph.Obstruction.O_blocks_factors ctxObs (fun s => ctxObs (ctxStep s))
    (a := .i0) (b := .i1) ⟨rfl, (fun h => by cases h)⟩

/-! ## R09 — Involution (Fixed-Point-Free Polarity Twist vs General Invol) -/

structure Invol (X : Type u) where
  s     : X → X
  invol : ∀ x, s (s x) = x

def polarityInvol : Invol Polarity := ⟨Polarity.flip, Polarity.flip_involutive⟩
def unitInvol : Invol Unit := ⟨id, fun _ => rfl⟩

theorem r09_polarity_fpf (p : Polarity) : polarityInvol.s p ≠ p :=
  Polarity.flip_fpf p

theorem r09_invol_allows_fixed_point : ∃ I : Invol Unit, ∃ x : Unit, I.s x = x :=
  ⟨unitInvol, (), rfl⟩

def parityNF (w : List Unit) : Bool :=
  match w with
  | [] => false
  | _ :: rest => Bool.not (parityNF rest)

theorem r09_parity_double_cancel (w : List Unit) : parityNF (() :: () :: w) = parityNF w := by
  change Bool.not (Bool.not (parityNF w)) = parityNF w
  cases parityNF w <;> rfl

/-! ## R10 — Order (Demand Refinement Preorder & Universal `Joint`) -/

theorem r10_refines_preorder {R : Type v} {A : Type w} (judge : A → R → Prop) :
    (∀ c, Aleph.Relation.CriterionRefines judge c c) ∧
    (∀ a b c, Aleph.Relation.CriterionRefines judge a b →
      Aleph.Relation.CriterionRefines judge b c →
      Aleph.Relation.CriterionRefines judge a c) :=
  ⟨Aleph.Relation.criterionRefines_refl judge,
   fun _ _ _ h1 h2 => Aleph.Relation.criterionRefines_trans h1 h2⟩

theorem r10_joint_universal {X : Type u} {R : Type v} {Q : Type w} {R' : Type}
    (pi : Aleph.Report.Report X R) (need : Aleph.Report.Demand X Q)
    (refined : Aleph.Report.Report X R')
    (hpi : Aleph.Obstruction.Factors refined pi)
    (hneed : Aleph.Obstruction.Factors refined need) :
    Aleph.Obstruction.Factors refined (Aleph.Refinement.Joint pi need) :=
  Aleph.Refinement.joint_universal pi need refined hpi hneed

theorem r10_refines_not_antisymmetric :
    let j : Bool → Bool → Prop := fun _ b => b = true
    Aleph.Relation.CriterionRefines j false true ∧
    Aleph.Relation.CriterionRefines j true false ∧
    (false : Bool) ≠ true :=
  ⟨fun _ h => h, fun _ h => h, by decide⟩

/-! ## R11 — Closure (Idempotent Operator & Finiteness Independence) -/

structure ClosureOp (X : Type u) where
  cl   : (X → Prop) → (X → Prop)
  ext  : ∀ _P x, _P x → cl _P x
  mono : ∀ _P _Q, (∀ _x, _P _x → _Q _x) → ∀ _x, cl _P _x → cl _Q _x
  idem : ∀ _P _x, cl (cl _P) _x → cl _P _x

def locusClosure {T : Type u} (g : Port T → Port T → Prop) : ClosureOp (Port T) where
  cl P q := ∃ p, P p ∧ LocusEq g p q
  ext _P x hx := ⟨x, hx, .refl x⟩
  mono _P _Q hPQ _x := fun ⟨p, hp, hEq⟩ => ⟨p, hPQ p hp, hEq⟩
  idem _P _x := fun ⟨_q, ⟨p, hp, hpq⟩, hqx⟩ => ⟨p, hp, .trans hpq hqx⟩

theorem r11_no_attainable_common_lower_bound {R : Type v} {I : Type w}
    {terms : R → Prop} {P : I → R → Prop}
    (h : ¬ Aleph.Relation.Attainable terms (Aleph.Relation.infCriterion P)) :
    ¬ ∃ Q : R → Prop, Aleph.Relation.Attainable terms Q ∧
      ∀ i, Aleph.Relation.CriterionRefines id Q (P i) :=
  Aleph.Relation.no_attainable_common_lower_bound h

/-! ## R12 — Counting (`GeneratedCounting.Tally` & Pigeonhole Obstruction) -/

theorem r12_tally_extend_inj {m n : Aleph.GeneratedCounting.Tally}
    (h : Aleph.GeneratedCounting.Tally.extend m = Aleph.GeneratedCounting.Tally.extend n) :
    m = n :=
  Aleph.GeneratedCounting.tally_inj h

theorem r12_step_oneway {S : Type u} (step : S → S → Prop) (mu : S → Nat)
    (hmu : ∀ x y, step x y → mu x < mu y) :
    (∀ x, ¬ step x x) ∧ (∀ x y, step x y → ¬ step y x) :=
  ⟨fun x h => Nat.lt_irrefl _ (hmu x x h),
   fun x y h h' => Nat.lt_irrefl _ (Nat.lt_trans (hmu x y h) (hmu y x h'))⟩

private theorem fin_pigeonhole :
    ∀ n (f : Fin (n + 1) → Fin n), ∃ a b : Fin (n + 1), a ≠ b ∧ f a = f b
  | 0, f => nomatch (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let target : Fin (n + 1) := f last
    let pred : Fin (n + 1) → Bool :=
      fun i => decide (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = target)
    match hm : (List.finRange (n + 1)).find? pred with
    | some i =>
      have hpred : pred i = true := List.find?_some hm
      have heq : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last := of_decide_eq_true hpred
      have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 2)) ≠ last := by
        intro h
        have hv : i.val = n + 1 := congrArg Fin.val h
        exact Nat.ne_of_lt i.isLt hv
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, hne, heq⟩
    | none =>
      have hne_last : ∀ i : Fin (n + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ target := by
        intro i hi
        have hmem : i ∈ List.finRange (n + 1) := List.mem_finRange i
        have hp : pred i = true := decide_eq_true hi
        exact List.find?_eq_none.mp hm i hmem hp
      let g : Fin (n + 1) → Fin n := fun i =>
        let v := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : v.val < target.val then
          ⟨v.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ target.isLt)⟩
        else
          have hgt : target.val < v.val := by
            apply Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt)
            intro he
            exact hne_last i (Fin.ext he.symm)
          ⟨v.val - 1, by omega⟩
      obtain ⟨i, j, hij, hgij⟩ := fin_pigeonhole n g
      have hval_eq : (g i).val = (g j).val := congrArg Fin.val hgij
      have hfij : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
        apply Fin.ext
        by_cases hi : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < target.val <;>
        by_cases hj : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < target.val
        · have h1 : (g i).val = (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by simp [g, hi]
          have h2 : (g j).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by simp [g, hj]
          omega
        · have h1 : (g i).val = (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val := by simp [g, hi]
          have h2 : (g j).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 := by simp [g, hj]
          have hj_ne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ target.val :=
            fun he => hne_last j (Fin.ext he)
          omega
        · have h1 : (g i).val = (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 := by simp [g, hi]
          have h2 : (g j).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val := by simp [g, hj]
          have hi_ne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ target.val :=
            fun he => hne_last i (Fin.ext he)
          omega
        · have h1 : (g i).val = (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 := by simp [g, hi]
          have h2 : (g j).val = (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 := by simp [g, hj]
          have hi_ne : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ target.val :=
            fun he => hne_last i (Fin.ext he)
          have hj_ne : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ target.val :=
            fun he => hne_last j (Fin.ext he)
          omega
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, hfij⟩
      intro he
      have hvv : i.val = j.val := congrArg (fun x : Fin (n + 2) => x.val) he
      exact hij (Fin.ext hvv)

theorem r12_pigeonhole_obstruction (n : Nat) (f : Fin (n + 1) → Fin n) :
    ∃ a b : Fin (n + 1), Aleph.Obstruction.O f id a b := by
  obtain ⟨a, b, hne, heq⟩ := fin_pigeonhole n f
  exact ⟨a, b, heq, hne⟩

/-! ## R13 — Algebraic Operations (Monoid Presentation) -/

structure MonoidPresentation (M : Type u) where
  e     : M
  op    : M → M → M
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  id_l  : ∀ a, op e a = a
  id_r  : ∀ a, op a e = a

def listMonoid (A : Type u) : MonoidPresentation (List A) :=
  ⟨[], List.append, List.append_assoc, List.nil_append, List.append_nil⟩

def boolAndMonoid : MonoidPresentation Bool :=
  ⟨true, Bool.and, Bool.and_assoc, Bool.true_and, Bool.and_true⟩

theorem r13_list_monoid_not_comm :
    (listMonoid Bool).op [false] [true] ≠ (listMonoid Bool).op [true] [false] := by
  decide

theorem r13_bool_and_not_cancellative :
    boolAndMonoid.op false true = boolAndMonoid.op false false ∧ (true : Bool) ≠ false :=
  ⟨rfl, by decide⟩

/-! ## R14 — Signed Balance (delegates to `Aleph.Arithmetic.PairQuotient`) -/

theorem r14_signed_balance_inv_cancel (x : Aleph.Arithmetic.PairQuotient.SignedBalance) :
    Aleph.Arithmetic.PairQuotient.mul Aleph.Arithmetic.PairQuotient.natAddCCM x
      (Aleph.Arithmetic.PairQuotient.inv Aleph.Arithmetic.PairQuotient.natAddCCM x) =
    Aleph.Arithmetic.PairQuotient.one Aleph.Arithmetic.PairQuotient.natAddCCM :=
  Aleph.Arithmetic.PairQuotient.signed_balance_inv_cancel x

theorem r14_nat_has_no_add_inverse : ¬ ∃ x : Nat, 1 + x = 0 :=
  Aleph.Arithmetic.PairQuotient.nat_no_add_inverse

/-! ## R15 — Groups (`GroupPresentation` & `Z3`) -/

structure GroupPresentation (G : Type u) extends MonoidPresentation G where
  inv        : G → G
  inv_cancel : ∀ a, op a (inv a) = e

theorem r15_group_mul_inv_cancel_right {G : Type u} (Gr : GroupPresentation G) (a b : G) :
    Gr.op (Gr.op a b) (Gr.inv b) = a := by
  rw [Gr.assoc, Gr.inv_cancel b, Gr.id_r]

inductive Z3 where | z0 | z1 | z2 deriving DecidableEq, Repr

def z3Add : Z3 → Z3 → Z3
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def z3Neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

def z3Group : GroupPresentation Z3 where
  e := .z0
  op := z3Add
  inv := z3Neg
  assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  id_l := fun a => by cases a <;> rfl
  id_r := fun a => by cases a <;> rfl
  inv_cancel := fun a => by cases a <;> rfl

theorem r15_absorbing_monoid_no_inverse :
    ¬ ∃ x : Bool, boolAndMonoid.op false x = boolAndMonoid.e := by
  rintro ⟨x, hx⟩
  cases x <;> cases hx

/-! ## R16 — Ratio / Localization (delegates to `Aleph.Arithmetic.PairQuotient`) -/

theorem r16_pos_ratio_inv_cancel (x : Aleph.Arithmetic.PairQuotient.PosRatio) :
    Aleph.Arithmetic.PairQuotient.mul Aleph.Arithmetic.PairQuotient.posNatMulCCM x
      (Aleph.Arithmetic.PairQuotient.inv Aleph.Arithmetic.PairQuotient.posNatMulCCM x) =
    Aleph.Arithmetic.PairQuotient.one Aleph.Arithmetic.PairQuotient.posNatMulCCM :=
  Aleph.Arithmetic.PairQuotient.pos_ratio_inv_cancel x

theorem r16_zero_den_collapses_cross_mul :
    (1 : Nat) * 0 = 2 * 0 ∧ (1 : Nat) ≠ 2 :=
  Aleph.Arithmetic.PairQuotient.zero_den_collapses_cross_mul

/-! ## R17 — Linear Structures & Equal-Support `Z3` Cochain Falsifier -/

abbrev CoordVec (n : Nat) := Fin n → Int

def vAdd {n : Nat} (u v : CoordVec n) : CoordVec n := fun i => u i + v i
def vScale {n : Nat} (c : Int) (v : CoordVec n) : CoordVec n := fun i => c * v i

def CoordVec.l1 : {n : Nat} → CoordVec n → Nat
  | 0, _ => 0
  | n + 1, v => (v ⟨n, Nat.lt_succ_self n⟩).natAbs +
      CoordVec.l1 (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem r17_scale_distrib {n : Nat} (c : Int) (u v : CoordVec n) (i : Fin n) :
    vScale c (vAdd u v) i = vAdd (vScale c u) (vScale c v) i :=
  Int.mul_add c (u i) (v i)

def d0Z3 (f : Idx3 → Z3) : Idx3 → Z3
  | .i0 => z3Add (f .i1) (z3Neg (f .i0))
  | .i1 => z3Add (f .i2) (z3Neg (f .i1))
  | .i2 => z3Add (f .i0) (z3Neg (f .i2))

def d1Z3 (ω : Idx3 → Z3) : Z3 := z3Add (z3Add (ω .i0) (ω .i1)) (ω .i2)

theorem r17_c3_d1_d0_zero (f : Idx3 → Z3) : d1Z3 (d0Z3 f) = .z0 := by
  have ha : ∀ a b c : Z3, z3Add (z3Add (z3Add b (z3Neg a)) (z3Add c (z3Neg b))) (z3Add a (z3Neg c)) = .z0 := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  exact ha (f .i0) (f .i1) (f .i2)

def omegaExact : Idx3 → Z3 | .i0 => .z1 | .i1 => .z2 | .i2 => .z0
def omegaNonExact : Idx3 → Z3 | .i0 => .z1 | .i1 => .z1 | .i2 => .z0

theorem r17_equal_support_separates_exact_and_nonexact :
    (∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
    (∃ f : Idx3 → Z3, ∀ e : Idx3, d0Z3 f e = omegaExact e) ∧
    (¬ ∃ f : Idx3 → Z3, ∀ e : Idx3, d0Z3 f e = omegaNonExact e) := by
  refine ⟨?_, ⟨fun | .i0 => .z0 | .i1 => .z1 | .i2 => .z0, fun e => by cases e <;> rfl⟩, ?_⟩
  · intro e; cases e <;> exact ⟨by decide, by decide⟩
  · rintro ⟨f, hf⟩
    have h0 := r17_c3_d1_d0_zero f
    have h1 : d1Z3 (d0Z3 f) = d1Z3 omegaNonExact := by
      unfold d1Z3
      rw [hf .i0, hf .i1, hf .i2]
    rw [h1] at h0
    cases h0

/-! ## R18 — Boundary & Coboundary (`IR-1` Strictly Weaker than `IR-2`) -/

abbrev C0 := Idx3 → Int
abbrev C1 := Idx3 → Int

def d0Int (f : C0) : C1
  | .i0 => f .i1 - f .i0
  | .i1 => f .i2 - f .i1
  | .i2 => f .i0 - f .i2

def d0TwiceInt (f : C0) : C1 := fun e => 2 * d0Int f e

theorem r18_same_kernel_diff_image :
    (∀ f g : C0, d0Int f = d0Int g ↔ d0TwiceInt f = d0TwiceInt g) ∧
    (∃ ω : C1, (∃ f : C0, d0Int f = ω) ∧ ¬ ∃ f : C0, d0TwiceInt f = ω) := by
  constructor
  · intro f g
    constructor
    · intro h
      funext e
      change 2 * d0Int f e = 2 * d0Int g e
      rw [h]
    · intro h
      funext e
      have he : 2 * d0Int f e = 2 * d0Int g e := congrFun h e
      omega
  · refine ⟨d0Int (fun | .i0 => 0 | .i1 => 1 | .i2 => 2), ⟨_, rfl⟩, ?_⟩
    rintro ⟨f, hf⟩
    have h0 : 2 * (f .i1 - f .i0) = 1 := congrFun hf .i0
    omega

/-! ## R19 — Local-to-Global Gluing (Coupled Soundness vs Hard-Coded Defect Cover) -/

inductive Patch3 where | p0 | p1 | p2 deriving DecidableEq, Repr
inductive Edge6 where | e01_0 | e01_1 | e12_1 | e12_2 | e20_2 | e20_0 deriving DecidableEq, Repr

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr
def Vec3.l1 (v : Vec3) : Nat := v.x.natAbs + v.y.natAbs + v.z.natAbs

def patchUpper : Edge6 → Patch3
  | .e01_0 => .p0 | .e01_1 => .p1 | .e12_1 => .p1
  | .e12_2 => .p2 | .e20_2 => .p2 | .e20_0 => .p0

/-- Supplied per-edge defect fixture (not asserted to be the coboundary of a section). -/
def patchDefect : Edge6 → Vec3
  | .e01_0 => ⟨1, 0, 0⟩ | .e20_0 => ⟨1, 0, 0⟩
  | .e01_1 => ⟨0, 1, 0⟩ | .e12_1 => ⟨0, 1, 0⟩
  | .e12_2 => ⟨0, 0, 1⟩ | .e20_2 => ⟨0, 0, 1⟩

def patchGlobalI : Nat :=
  (patchDefect .e01_0).l1 + (patchDefect .e01_1).l1 +
  (patchDefect .e12_1).l1 + (patchDefect .e12_2).l1 +
  (patchDefect .e20_2).l1 + (patchDefect .e20_0).l1

def delCoord : Patch3 → Vec3 → Int × Int
  | .p0, v => (v.y, v.z)
  | .p1, v => (v.x, v.z)
  | .p2, v => (v.x, v.y)

def l1Pair (p : Int × Int) : Nat := p.1.natAbs + p.2.natAbs

def patchLocalTally : Patch3 → Nat
  | .p0 => l1Pair (delCoord .p0 (patchDefect .e01_0)) + l1Pair (delCoord .p0 (patchDefect .e20_0))
  | .p1 => l1Pair (delCoord .p1 (patchDefect .e01_1)) + l1Pair (delCoord .p1 (patchDefect .e12_1))
  | .p2 => l1Pair (delCoord .p2 (patchDefect .e12_2)) + l1Pair (delCoord .p2 (patchDefect .e20_2))

theorem r19_lggr_all_green_global_red :
    (∀ e : Edge6, ∃ α : Patch3, patchUpper e = α) ∧
    (∀ α : Patch3, patchLocalTally α = 0) ∧
    patchGlobalI = 6 := by
  refine ⟨fun e => ⟨patchUpper e, rfl⟩, fun α => by cases α <;> rfl, rfl⟩

/-- Delegates to the repaired boundary-pinned theorem in `0.4.1.13.12.CoupledEdgeKernels`. -/
theorem r19_coupled_two_edge_sound (s : CoupledSection)
    (hu1 : s.atU1 = (0, 0)) (hu2 : s.atU2 = (0, 0))
    (j1 : coupledJ1 s = 0) (j2 : coupledJ2 s = 0) :
    coupledI s = 0 ∧ s.atX = (0, 0) :=
  coupled_two_edge_nontrivial_kernels_sound.2.2 s hu1 hu2 j1 j2

/-! ## R20 — Non-Commuting Bicyclic Retract (`F ∘ L = id`, `L ∘ F ≠ id`, NF `L^m ∘ F^n`) -/

inductive LF where | L | F deriving DecidableEq, Repr

/-- Bicyclic monoid action on `Nat × Nat`:
    `L (m, n) = (m + 1, n)` and `F (0, n) = (0, n + 1)`, `F (m + 1, n) = (m, n)`.
    Then `F (L s) = s` everywhere while `L (F (0, 0)) = (1, 1) ≠ (0, 0)`. -/
def lfStep : LF → Nat × Nat → Nat × Nat
  | .L, (m, n) => (m + 1, n)
  | .F, (0, n) => (0, n + 1)
  | .F, (m + 1, n) => (m, n)

def lfRun : List LF → Nat × Nat → Nat × Nat
  | [], s => s
  | k :: w, s => lfRun w (lfStep k s)

/-- `F` cancels `L` on every state (`F ∘ L = id`). -/
theorem r20_forget_cancels_lift (s : Nat × Nat) :
    lfStep .F (lfStep .L s) = s := rfl

/-- `L ∘ F` does not equal `id`: `(0, 0)` maps to `(1, 1)`. -/
theorem r20_lift_forget_loss :
    lfStep .L (lfStep .F (0, 0)) = (1, 1) ∧
    lfStep .L (lfStep .F (0, 0)) ≠ (0, 0) :=
  ⟨rfl, by decide⟩

/-- One reduction step on accumulator `(fCount, lCount)` representing
    `L^lCount ∘ F^fCount` (left-to-right `F^fCount ++ L^lCount`). -/
def lfReduceStep (acc : Nat × Nat) : LF → Nat × Nat
  | .L => (acc.1, acc.2 + 1)
  | .F =>
    match acc.2 with
    | 0 => (acc.1 + 1, 0)
    | l + 1 => (acc.1, l)

def lfReduce (acc : Nat × Nat) : List LF → Nat × Nat
  | [] => acc
  | k :: w => lfReduce (lfReduceStep acc k) w

def lfApplyNF (fl : Nat × Nat) (s : Nat × Nat) : Nat × Nat :=
  lfRun (List.replicate fl.1 .F ++ List.replicate fl.2 .L) s

private theorem lfRun_append (u v : List LF) (s : Nat × Nat) :
    lfRun (u ++ v) s = lfRun v (lfRun u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons k u ih => exact ih (lfStep k s)

private theorem lfApplyNF_step (acc : Nat × Nat) (k : LF) (s : Nat × Nat) :
    lfApplyNF (lfReduceStep acc k) s = lfStep k (lfApplyNF acc s) := by
  obtain ⟨f, l⟩ := acc
  cases k with
  | L =>
    simp only [lfReduceStep, lfApplyNF]
    rw [lfRun_append, lfRun_append]
    have hrep : List.replicate (l + 1) LF.L = List.replicate l LF.L ++ [LF.L] :=
      List.replicate_succ'
    rw [hrep, lfRun_append]
    rfl
  | F =>
    cases l with
    | zero =>
      simp only [lfReduceStep, lfApplyNF, List.replicate_zero, List.append_nil]
      have hrep : List.replicate (f + 1) LF.F = List.replicate f LF.F ++ [LF.F] :=
        List.replicate_succ'
      rw [hrep, lfRun_append]
      rfl
    | succ l' =>
      simp only [lfReduceStep, lfApplyNF]
      rw [lfRun_append, lfRun_append]
      have hrep : List.replicate (l' + 1) LF.L = List.replicate l' LF.L ++ [LF.L] :=
        List.replicate_succ'
      rw [hrep, lfRun_append]
      exact (r20_forget_cancels_lift (lfRun (List.replicate l' .L) (lfRun (List.replicate f .F) s))).symm

/-- Every word `w : List LF` acts identically to a canonical `L^m ∘ F^n`
    normal form (`List.replicate n .F ++ List.replicate m .L` in left-to-right `lfRun`). -/
theorem r20_word_normal_form (w : List LF) (s : Nat × Nat) :
    ∃ m n : Nat, lfRun w s = lfRun (List.replicate n .F ++ List.replicate m .L) s := by
  suffices h : ∀ (u : List LF) (acc : Nat × Nat),
      lfRun u (lfApplyNF acc s) = lfApplyNF (lfReduce acc u) s by
    refine ⟨(lfReduce (0, 0) w).2, (lfReduce (0, 0) w).1, ?_⟩
    simpa [lfApplyNF, lfRun] using h w (0, 0)
  intro u
  induction u with
  | nil => intro acc; rfl
  | cons k u ih =>
    intro acc
    change lfRun u (lfStep k (lfApplyNF acc s)) = lfApplyNF (lfReduce (lfReduceStep acc k) u) s
    rw [← lfApplyNF_step acc k s]
    exact ih (lfReduceStep acc k)

theorem r20_criterion_bounds_not_represented :
    let P := fun (i b : Bool) => b = i
    (¬ ∃ i, Aleph.Relation.CriterionEquivalent id (P i) (Aleph.Relation.infCriterion P)) ∧
    (¬ ∃ i, Aleph.Relation.CriterionEquivalent id (P i) (Aleph.Relation.supCriterion P)) :=
  Aleph.Relation.criterion_bounds_need_not_be_represented

/-! ## Axiom Census (`#print axioms`) -/

#print axioms r01_distinction_from_coherent
#print axioms r01_nonhit_not_transitive
#print axioms r02_mark_collapses_reader
#print axioms r02_mark_no_witnessed
#print axioms r02_no_anonymous_choice
#print axioms r03_d2_initial
#print axioms r03_asymmetry_blocks_symmetry
#print axioms r04_injective_iff_no_obstruction_dec
#print axioms r04_no_obstruction_implies_dneg_injective
#print axioms r04_const_bool_obstructed
#print axioms r05_partial_section_cancel
#print axioms r05_partial_section_refuses_iff
#print axioms r05_refusal_blocks_decoder
#print axioms r06_run_append
#print axioms r06_postprocess_preserves_O
#print axioms r06_chaining_breaks_rolePreserving
#print axioms r07_realized_fiber_decode_iff
#print axioms r07_split_fiber_no_descent
#print axioms r08_obsEq_step
#print axioms r08_pointwise_eq_not_congruence
#print axioms r09_polarity_fpf
#print axioms r09_invol_allows_fixed_point
#print axioms r09_parity_double_cancel
#print axioms r10_refines_preorder
#print axioms r10_joint_universal
#print axioms r10_refines_not_antisymmetric
#print axioms r11_no_attainable_common_lower_bound
#print axioms r12_tally_extend_inj
#print axioms r12_step_oneway
#print axioms r12_pigeonhole_obstruction
#print axioms r13_list_monoid_not_comm
#print axioms r13_bool_and_not_cancellative
#print axioms r14_signed_balance_inv_cancel
#print axioms r14_nat_has_no_add_inverse
#print axioms r15_group_mul_inv_cancel_right
#print axioms r15_absorbing_monoid_no_inverse
#print axioms r16_pos_ratio_inv_cancel
#print axioms r16_zero_den_collapses_cross_mul
#print axioms r17_scale_distrib
#print axioms r17_c3_d1_d0_zero
#print axioms r17_equal_support_separates_exact_and_nonexact
#print axioms r18_same_kernel_diff_image
#print axioms r19_lggr_all_green_global_red
#print axioms r19_coupled_two_edge_sound
#print axioms r20_forget_cancels_lift
#print axioms r20_lift_forget_loss
#print axioms r20_word_normal_form
#print axioms r20_criterion_bounds_not_represented

end Aleph.GenerativeReconstruction
