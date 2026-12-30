import Gln.Functoriality.SmallRank.EtaleCohomology.UniformisedVarieties.Sheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
theorem resolutionMapFromSheafMaps_holds (Λ : Type) [CommRing Λ] : ResolutionMapFromSheafMaps Λ := by
  intro T T' _ _ n φ X Y g
  choose u hu using fun k => (DerivedArrowOver.ofSh_bij (f := spc φ) (G := X.P k) (F := Y.P k)).2 (g.f k)
  obtain ⟨α, hα⟩ := (DerivedArrowOver.ofSh_bij (f := spc φ) (G := X.A) (F := Y.A)).2 g.a
  refine ⟨u, α, fun k => (hu k).symm, hα.symm, fun k => ?_, ?_⟩
  · have h := g.wd k
    rw [← hu k, ← hu (k + 1), ofD_single_map_comp_ofSh, ofSh_comp_ofD_single_map] at h
    exact (DerivedArrowOver.ofSh_bij.1 h).symm
  · have h := g.wε
    rw [← hu 0, ← hα, ofD_single_map_comp_ofSh, ofSh_comp_ofD_single_map] at h
    exact (DerivedArrowOver.ofSh_bij.1 h).symm
end UniformisedCohomology
