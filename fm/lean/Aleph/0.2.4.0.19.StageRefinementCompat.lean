import InformationTheory.StageRefinement
import Aleph.«1.2.0.0.8.ObsDescent»

/-!
# Aleph.«0.2.4.0.19.StageRefinementCompat»

AuthorityEffect: None.

Updated after unifying `Observation.Observer := Aleph.ZeroEquivalence.Kernel`
and retiring `0.2.4.0.7.ObservationCompat`.
-/

set_option autoImplicit false
namespace OmegaCodexEschaton.StageRefinementCompat
open OmegaCodexEschaton.Observation (project)
open OmegaCodexEschaton.StageRefinement
variable {X R : Type}

def ofFrozen {X R : Type} (O : DiffInterface.DiffObs X R) : Observation.Observer X R := O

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
