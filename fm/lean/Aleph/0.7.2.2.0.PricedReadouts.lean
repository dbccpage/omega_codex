import Aleph.«0.1.3.2.1.PricedObservation»
import Aleph.«0.2.1.0.0.Collision»

/-!
# Priced finite observation and report collision

The finite task supplies the questions and probes. A bad pair obstructs the fixed
suite, and the finite witness retains its actual difference between adaptive and fixed
costs.
-/

namespace Aleph.PricedReadouts

theorem unresolved_iff_aleph_collision
    {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
    (inst : OmegaCodex.PricedObservation.Instance n k P A M) (x y : Fin n) :
    OmegaCodex.PricedObservation.Unresolved inst x y ↔
      _root_.Aleph.Obstruction.O inst.report inst.question x y :=
  Iff.rfl

theorem sufficient_suite_resolves_all_collisions
    {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
    (inst : OmegaCodex.PricedObservation.Instance n k P A M)
    (S : OmegaCodex.PricedObservation.Suite k) :
    OmegaCodex.PricedObservation.Sufficient inst S ↔
      ∀ x y : Fin n, _root_.Aleph.Obstruction.O inst.report inst.question x y →
        ∃ i ∈ S, i ∈ OmegaCodex.PricedObservation.separators inst x y :=
  OmegaCodex.PricedObservation.sufficient_iff_hits inst S

theorem badPair_blocks_suite_strategy_and_decoder
    {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
    {inst : OmegaCodex.PricedObservation.Instance n k P A M} {x y : Fin n}
    (hbp : OmegaCodex.PricedObservation.BadPair inst x y) :
    (¬ ∃ S : OmegaCodex.PricedObservation.Suite k, OmegaCodex.PricedObservation.Sufficient inst S) ∧
      (¬ ∃ σ : P → OmegaCodex.PricedObservation.Tree k M,
        OmegaCodex.PricedObservation.ReportFirstCorrect inst σ) ∧
      (¬ ∃ d : P → A, ∀ z : Fin n, d (inst.report z) = inst.question z) :=
  ⟨(OmegaCodex.PricedObservation.fixed_infeasible_iff inst).mpr ⟨x, y, hbp⟩,
   fun ⟨σ, hσ⟩ => (OmegaCodex.PricedObservation.strategy_exists_iff inst).mp ⟨σ, hσ⟩ ⟨x, y, hbp⟩,
   _root_.Aleph.collision_blocks_decoder hbp.1⟩

theorem priced_observation_adaptive_vs_fixed_witness :
    (∀ {n k : Nat} {P A M : Type} [DecidableEq P] [DecidableEq A] [DecidableEq M]
        (inst : OmegaCodex.PricedObservation.Instance n k P A M),
        OmegaCodex.PricedObservation.adaptiveOpt inst ≤
          OmegaCodex.PricedObservation.fixedOpt inst) ∧
      (OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 4 ∧
        OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fourState = .fin 7 ∧
        (4 : Nat) < 7) ∧
      OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.fano = .fin 3 ∧
      (OmegaCodex.PricedObservation.fixedOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf ∧
        OmegaCodex.PricedObservation.adaptiveOpt OmegaCodex.PricedObservation.Witness.submittedInfeasible = .inf) :=
  ⟨fun inst => OmegaCodex.PricedObservation.adaptiveOpt_le_fixedOpt inst,
   ⟨OmegaCodex.PricedObservation.Witness.fourState_adaptive,
    OmegaCodex.PricedObservation.Witness.fourState_fixed, by decide⟩,
   OmegaCodex.PricedObservation.Witness.fano_fixed,
   OmegaCodex.PricedObservation.Witness.submitted_infeasible⟩

#print axioms badPair_blocks_suite_strategy_and_decoder
#print axioms priced_observation_adaptive_vs_fixed_witness

end Aleph.PricedReadouts
