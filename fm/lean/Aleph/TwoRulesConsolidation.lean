/-
  TwoRulesConsolidation.lean

  Consolidation glue for the 20-round Symbol Game experiment
  (`experiments/sg0/the_two_rules`, frozen at
  22e3409a931efa6075da462b3f92f74f60acf1c1; PR #1970).
  AuthorityEffect: None.

  Canonical owners NOT restated here:
  - Descent to the realized-report quotient and `O_blocks_factors`:
    `fm/lean/Aleph/0.0.0.0.4.FiberObstruction.lean` (`Aleph.Obstruction`).
  - Faithful repair `Joint p d = (p, d)` and
    `joint_kernel_iff_inter` (ker(p*) = ker(p) ∩ ker(d)):
    `fm/lean/Aleph/0.0.0.0.5.Refinement.lean` (`Aleph.Refinement`),
    including `factors_trans` (decoder composition).
  - Bool demand-change countermodel (AB34):
    `fm/lean/Aleph/Core/0.4.RepairMinimality.lean`.
  - Executable finite obstruction search (sound/complete over the
    supplied lists): `fm/lean/Aleph/Core/0.8.ExecutableObstructionSearch.lean`.
  - Future faithfulness for partial tables with exact rational cost:
    `fm/lean/Aleph/0.2.3.1.5.FutureFaithfulCompression.lean`.

  This file adds only what those owners do not state:
  1. The general-type separation between repairing a report and
     weakening the demand (TR-017), mechanized on its checked
     two-state table.
  2. The epistemic coverage status W / A / U (witnessed /
     certified-absent / unresolved), the TR-016 hidden-obstruction
     finite example, and the TR-018 statement that a complete table
     never needs U. U is an epistemic reporting status, NOT a third
     primitive mathematical transformation, and NOT a third rule.
  3. Finite counterexamples showing a demand-preserving quotient
     need not preserve enabledness (E) or the resulting quotient
     class (R) of a partial move.
  4. A composition statement for genuinely demand-preserving
     factorings, scoping TR-007: TR-007 does not refute composition
     of two genuinely demand-preserving maps.

  Pure Lean core (`import Init` only). Zero `sorry`, zero `admit`,
  zero custom axioms, zero Mathlib. Exact finite carriers only.
-/

import Init

namespace Aleph
namespace TwoRulesConsolidation

/-- A same-report, different-demand pair exists. This is the
    pair form of `O(p, d) ≠ ∅` for the local predicates of this
    file; the canonical obstruction predicate is
    `Aleph.Obstruction.O` in `FiberObstruction`. -/
def Obstructed {X R Q : Type} (p : X → R) (d : X → Q) : Prop :=
  ∃ a b, p a = p b ∧ d a ≠ d b

/-- The demand is constant on report fibres: ker(p) ⊆ ker(d). -/
def Descends {X R Q : Type} (p : X → R) (d : X → Q) : Prop :=
  ∀ a b, p a = p b → d a = d b

/-- Descent is exactly the absence of an obstruction pair, at the
    level of these pair predicates. (Descent to the realized-report
    quotient, with a decoder, is owned by
    `Aleph.Obstruction.realized_fiber_decode_iff`; extending a
    decoder to all of `R` needs the priced section/lookup hypotheses
    recorded there and is not claimed here.) -/
theorem descends_iff_not_obstructed {X R Q : Type} (p : X → R) (d : X → Q) :
    Descends p d ↔ ¬ Obstructed p d := by
  constructor
  · intro h hobs
    obtain ⟨a, b, hp, hd⟩ := hobs
    exact hd (h a b hp)
  · intro h a b hp
    apply Classical.byContradiction
    intro hd
    exact h ⟨a, b, hp, hd⟩

/-- A demand factors through a report: some decoder on the whole
    report type recovers the demand. Local glue predicate; the
    canonical `Factors` is `Aleph.Obstruction.Factors`. -/
def FactorsThrough {X R Q : Type} (p : X → R) (d : X → Q) : Prop :=
  ∃ f : R → Q, ∀ a, f (p a) = d a

/-- TR-007 scoping: composition of two genuinely demand-preserving
    factorings is again a factoring, because decoders compose.
    Adaptive-repair noncommutativity (owned by
    `TwoRulesObstructionAlgebra` / `RepairMinimality`) is a
    different claim and is not generalized here. This is the same
    mathematics as `Aleph.Refinement.factors_trans`, stated for the
    local glue predicate so the TR-007 scope fence is mechanized
    in one place. -/
theorem factors_through_trans {X R S Q : Type}
    {p : X → R} {mid : X → S} {d : X → Q}
    (h1 : FactorsThrough p mid) (h2 : FactorsThrough mid d) :
    FactorsThrough p d := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  exact ⟨g ∘ f, fun a => by show g (f (p a)) = d a; rw [hf a]; exact hg a⟩

/-- The usable composition form on points: decoders compose. -/
theorem decoder_composition {X R S Q : Type}
    (p : X → R) (mid : X → S) (d : X → Q)
    (f : R → S) (g : S → Q)
    (hf : ∀ a, f (p a) = mid a) (hg : ∀ a, g (mid a) = d a) :
    ∀ a, (g ∘ f) (p a) = d a := by
  intro a
  show g (f (p a)) = d a
  rw [hf a]
  exact hg a

/-! ## TR-017: repair is not demand change

    Checked two-state table (states 0, 1):
    p = [0, 0], d = [0, 1], q = [0, 1], e = [0, 0].
    O(p, d) ≠ ∅, O(q, d) = ∅ (repair), O(p, e) = ∅ (demand change).
    The last two are different operations; the demand change does
    not discharge the original obstruction. -/

/-- Original report of TR-017: both states report `0`. -/
def tr017p : Fin 2 → Fin 2 := fun _ => 0

/-- Original demand of TR-017: the identity distinction. -/
def tr017d : Fin 2 → Fin 2 := fun x => x

/-- Repaired report of TR-017: the identity distinction acquired. -/
def tr017q : Fin 2 → Fin 2 := fun x => x

/-- Weakened demand of TR-017: the constant demand. -/
def tr017e : Fin 2 → Fin 2 := fun _ => 0

/-- TR-017, checked finite example: the original pair is
    obstructed. -/
theorem tr017_original_obstructed : Obstructed tr017p tr017d :=
  ⟨0, 1, rfl, by decide⟩

/-- TR-017, checked finite example: the original demand does not
    descend along the original report. -/
theorem tr017_original_not_descends : ¬ Descends tr017p tr017d := by
  intro h
  have h01 := h 0 1 rfl
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- TR-017, checked finite example: the refined report genuinely
    repairs the original demand. -/
theorem tr017_repair_descends : Descends tr017q tr017d := by
  intro a b hab
  exact hab

/-- TR-017, checked finite example: the weakened demand also
    "descends" along the original report — by changing the
    question, not by repairing the report. -/
theorem tr017_demand_change_descends : Descends tr017p tr017e := by
  intro a b _
  rfl

/-- TR-017, general separation: descent of a weakened demand along
    a report does not imply descent of the original demand along
    that report. Mechanized by the two-state instance above:
    there exist p, d, e with `Descends p e` and `Obstructed p d`. -/
theorem weakened_descent_does_not_discharge :
    ∃ p d e : Fin 2 → Fin 2, Descends p e ∧ Obstructed p d :=
  ⟨tr017p, tr017d, tr017e, tr017_demand_change_descends,
    tr017_original_obstructed⟩

/-- General form, arbitrary types: an obstructed pair stays
    obstructed whatever other demand happens to descend. A changed
    demand's evidence cannot silently discharge the old
    obligation. (The Bool instance is owned by
    `AlephCore.RepairMinimality.demand_change_ne_obstruction_removal`;
    this is the same separation stated for arbitrary carriers.) -/
theorem demand_change_keeps_original_obstruction {X R Q Q' : Type}
    {p : X → R} {d : X → Q} {e : X → Q'}
    (hobs : Obstructed p d) (_hweak : Descends p e) :
    Obstructed p d :=
  hobs

/-! ## Coverage status: W / A / U (TR-008, TR-016, TR-018)

    Epistemic reporting statuses for obstruction status under a
    declared observation coverage. These are host/epistemic
    dispositions, not mathematical moves and not a third rule. -/

/-- Epistemic obstruction status under partial observation. -/
inductive ObstructionStatus where
  /-- A same-report, different-demand pair has been witnessed. -/
  | witnessed
  /-- Absence of obstruction has been certified (complete check or
      independent proof). -/
  | certifiedAbsent
  /-- Neither witnessed nor certified: coverage is incomplete and
      no independent certificate exists. -/
  | unresolved
  deriving DecidableEq, Repr

/-- Status from a finite check: a found witness decides
    `witnessed`; otherwise a complete check certifies absence;
    otherwise the status is honestly `unresolved`. -/
def statusFor (complete found : Bool) : ObstructionStatus :=
  if found then ObstructionStatus.witnessed
  else if complete then ObstructionStatus.certifiedAbsent
  else ObstructionStatus.unresolved

theorem statusFor_found (complete : Bool) :
    statusFor complete true = ObstructionStatus.witnessed := by
  simp [statusFor]

theorem statusFor_complete_clear :
    statusFor true false = ObstructionStatus.certifiedAbsent := by
  decide

theorem statusFor_partial_clear :
    statusFor false false = ObstructionStatus.unresolved := by
  decide

/-- TR-018: on a complete table, no status is `unresolved`.
    Complete, decidable finite comparison tables need only the two
    statuses W and A. -/
theorem complete_table_two_statuses (found : Bool) :
    statusFor true found ≠ ObstructionStatus.unresolved := by
  cases found <;> decide

/-- TR-008 / TR-016 form: an incomplete check that found nothing
    certifies nothing — its status is `unresolved`, not
    `certifiedAbsent`. Absence of an observed witness is not a
    certification of absence. (Partial coverage does not prohibit
    certification by an independent proof; such a proof is a
    separate input and is not manufactured here.) -/
theorem partial_clear_is_not_certified :
    statusFor false false ≠ ObstructionStatus.certifiedAbsent := by
  decide

/-! ## TR-016: the unobserved obstruction

    Three candidate comparisons (indices 0, 1, 2). Comparison 2 is
    observed and resolved; comparison 1 carries an obstruction
    (old report equal, new report equal in the checked record's
    terms, demand different) but was not observed. -/

/-- Whether candidate comparison `i : Fin 3` was observed. -/
def tr016Observed : Fin 3 → Bool := fun i => i = 2

/-- Whether candidate comparison `i : Fin 3` carries the
    obstruction recorded in TR-016. -/
def tr016Obstructed : Fin 3 → Bool := fun i => i = 1

/-- TR-016, checked finite example: an obstruction exists at an
    unobserved comparison, so the observed record alone cannot
    certify absence over the declared domain. -/
theorem tr016_hidden_obstruction :
    (∃ i : Fin 3, tr016Obstructed i = true ∧ tr016Observed i = false) ∧
    ¬ (∀ i : Fin 3, tr016Observed i = true) := by
  constructor
  · exact ⟨1, rfl, rfl⟩
  · intro hall
    have h1 := hall 1
    exact (by decide : tr016Observed 1 ≠ true) h1

/-! ## Future faithfulness: E and R are separate conditions

    A quotient can preserve today's demand while failing to
    preserve the enabledness (E) of a partial move, or the
    resulting quotient class (R) of a move. Full future-faithful
    compression for partial tables is owned by
    `FutureFaithfulCompression`; these are the minimal finite
    counterexamples separating the three conditions. -/

/-- The quotient preserves the stated demand. -/
def DemandPreserving {X Z Q : Type} (q : X → Z) (d : X → Q) : Prop :=
  ∀ x y, q x = q y → d x = d y

/-- E: the quotient preserves enabledness of a partial move. -/
def EnabledPreserving {X Z : Type} (q : X → Z) (m : X → Option X) : Prop :=
  ∀ x y, q x = q y → (m x).isSome = (m y).isSome

/-- R: the quotient preserves the resulting quotient class of a
    move, whenever both moves are enabled. -/
def ResultPreserving {X Z : Type} (q : X → Z) (m : X → Option X) : Prop :=
  ∀ x y mx my, q x = q y → m x = some mx → m y = some my → q mx = q my

/-- E counterexample: the constant quotient preserves the constant
    demand, but the move enabled only at `true` separates the two
    states the quotient identifies. -/
theorem demand_preserving_not_enabled_preserving :
    ∃ (q : Bool → Bool) (d : Bool → Bool) (m : Bool → Option Bool),
      DemandPreserving q d ∧ ¬ EnabledPreserving q m := by
  refine ⟨fun _ => false, fun _ => false,
    fun x => if x then some true else none, ?_, ?_⟩
  · intro x y _
    rfl
  · intro hE
    have h := hE true false rfl
    simp at h

/-- R counterexample: projection to the first coordinate preserves
    the first-coordinate demand, but the swap move sends two
    states with the same projection to results with different
    projections. -/
theorem demand_preserving_not_result_preserving :
    ∃ (q : Bool × Bool → Bool) (d : Bool × Bool → Bool)
      (m : (Bool × Bool) → Option (Bool × Bool)),
      DemandPreserving q d ∧ ¬ ResultPreserving q m := by
  refine ⟨Prod.fst, Prod.fst, fun x => some (x.2, x.1), ?_, ?_⟩
  · intro x y hxy
    exact hxy
  · intro hR
    have h := hR (false, false) (false, true) (false, false) (true, false)
      rfl rfl rfl
    exact (by decide : (false : Bool) ≠ true) h

end TwoRulesConsolidation
end Aleph

#print axioms Aleph.TwoRulesConsolidation.descends_iff_not_obstructed
#print axioms Aleph.TwoRulesConsolidation.tr017_original_obstructed
#print axioms Aleph.TwoRulesConsolidation.weakened_descent_does_not_discharge
#print axioms Aleph.TwoRulesConsolidation.tr016_hidden_obstruction
#print axioms Aleph.TwoRulesConsolidation.complete_table_two_statuses
#print axioms Aleph.TwoRulesConsolidation.demand_preserving_not_enabled_preserving
#print axioms Aleph.TwoRulesConsolidation.demand_preserving_not_result_preserving
