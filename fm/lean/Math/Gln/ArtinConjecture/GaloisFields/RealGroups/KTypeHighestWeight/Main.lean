import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.HighestWeight
import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.ReductionToWeightSpace
import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.TwoRhoFormula
set_option autoImplicit false
open scoped Classical
noncomputable section
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

theorem ArtinGalois.HarmonicFormComparison.wedgeRaisingOfWeight_holds : ArtinGalois.HarmonicFormComparison.WedgeRaisingOfWeight := by
  unfold ArtinGalois.HarmonicFormComparison.WedgeRaisingOfWeight
  intro hW
  refine ArtinGaloisProofs.KTypeHighestWeight.wedgeRaisingMap_of_weightSpace ?_
  intro B D j t v hv hT
  refine hW D j t v (Submodule.span_mono ?_ hv) ?_
  · rintro w ⟨k, rfl⟩
    exact ⟨k.1, k.2, rfl⟩
  · intro k hk
    rw [← ArtinGaloisProofs.KTypeHighestWeight.chi_eq D j k hk]
    exact hT k hk
