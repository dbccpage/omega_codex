import InformationTheory.StageRefinement
import Aleph.«0.2.4.0.7.ObservationCompat»

/-!
# Aleph.«0.2.4.0.19.StageRefinementCompat»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/StageRefinementCompat.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-! Comparison with the pinned Stage, ClosureStep and value-side quotient map. -/
set_option autoImplicit false
namespace OmegaCodexEschaton.StageRefinementCompat
open OmegaCodexEschaton.Observation (project)
open OmegaCodexEschaton.ObservationCompat (ofFrozen)
open OmegaCodexEschaton.StageRefinement
variable {X R : Type}

def stageOf (S : DiffInterface.Stage X R) : Stage X R :=
  ⟨S.live, S.retained, S.guarded, ofFrozen S.obs⟩

theorem active_iff (S : DiffInterface.Stage X R) (x y : X) :
    ActiveObstruction (stageOf S) x y ↔ DiffInterface.ActiveObstruction S x y := Iff.rfl

theorem refines_iff (fine coarse : DiffInterface.DiffObs X R) :
    Refines (ofFrozen fine) (ofFrozen coarse) ↔ DiffInterface.Refines fine coarse := Iff.rfl

theorem demanded_pair {S : DiffInterface.Stage X R} {G : DiffInterface.StageMaps S}
    (step : DiffInterface.ClosureStep S G) {x y : X} (d : step.D x y) :
    x ≠ y ∧ ActiveObstruction (stageOf S) x y :=
  ⟨step.demand_offdiag x y d, step.demands_active x y d⟩

theorem frozen_coarsen (fine coarse : DiffInterface.DiffObs X R)
    (h : DiffInterface.Refines fine coarse) (q : DiffInterface.ObsQuotient fine) :
    coarsenMap (ofFrozen fine) (ofFrozen coarse) h q =
      ObsDescent.coarsenMap (DiffInterface.obsSetoid fine) (DiffInterface.obsSetoid coarse) h q :=
  Quotient.inductionOn q (fun _ => rfl)

#print axioms stageOf
#print axioms active_iff
#print axioms refines_iff
#print axioms demanded_pair
#print axioms frozen_coarsen

end OmegaCodexEschaton.StageRefinementCompat
