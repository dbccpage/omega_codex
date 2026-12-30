import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.CardinalityBound
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel

theorem ArtinGalois.Sel.s_dual_holds : ArtinGalois.Sel.S_dual := by
  unfold ArtinGalois.Sel.S_dual ArtinGalois.Sel.DualBd
  intro PF L71 p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hAt c
  have hF : S.F = d9.F := hAt.F
  obtain ⟨C, hC⟩ := ArtinGaloisProofs.DualModuleBound.bound PF L71 S x₀ r₀ hAt.l0 hAt.pts.at0 c
  refine ⟨C, fun m ι φ hφc hfull => ?_⟩
  have := hC m ι φ hφc hfull
  rw [← hF]
  exact this
