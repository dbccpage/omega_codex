import Gln.ArtinConjecture.GaloisFields.Families.ModelComparison.ImageRingModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelCohomologyComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem productLevelCohomologyEmbedding_of (h1 : TwistedCohomologyEmbedding) (h2 : ProductLevelComparison) : ProductLevelCohomologyEmbedding := by
  unfold ProductLevelCohomologyEmbedding
  intro o1 o2 o3 o4 B D c W0 C hOK hSp χ f0 hδ hR hev hb hu I hI hfin hcpl
  obtain ⟨W, ε, cc, U, Uw, hact, hlev, hle, hε, E1, hinj1, hT1⟩ :=
    h1 o1 o2 o3 o4 B D c W0 C hOK hSp χ f0 hδ hR hev hb hu I hI hfin hcpl
  obtain ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, hwt, hbij, heq, E2, hinj2, hT2⟩ :=
    h2 B D c (lamOf χ) W ε cc U Uw hOK hR.2 hact hlev hle hε
  refine ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, heq, hlev, E2 ∘ₗ E1, hinj2.comp hinj1, ?_⟩
  intro w j ϖ hϖ t ht φp hφ h z
  obtain ⟨ψ, hψ, hc⟩ := hT1 w j
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hc h z]
  exact hT2 w j ψ hψ ϖ hϖ t ht φp hφ (E1 z)

end ArtinGaloisProofs.ProductLevelCohomologyComparison
