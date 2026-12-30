import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.InvariantSpace
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.SatakeUniqueCast
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem satU_cast {K : DworkFamily.St.Fld} [NumberField K] (hA : SatUAll) (f : RamanujanSelberg.Form K) (hs : Sph f.φ) {N : ℕ}
    (hn : f.n = N) : SatakeParametersAlmostUnique (hn ▸ f.φ) := by
  subst hn
  exact hA K f.n f.φ f.pos ⟨f.cusp, hs⟩

theorem main : CuspSpaceStableOfMultiplicityOne := by
  unfold CuspSpaceStableOfMultiplicityOne CuspSpaceGaloisStable
  intro h2 hA B D U V _ _ σ f hn hs hi
  exact h2 D U σ f hn hs hi (satU_cast hA f hs hn)

end ArtinGaloisProofs.SatakeUniqueCast

theorem ArtinGalois.HarmonicFormComparison.cuspSpaceStableOfMultiplicityOne_holds : ArtinGalois.HarmonicFormComparison.CuspSpaceStableOfMultiplicityOne := ArtinGaloisProofs.SatakeUniqueCast.main
