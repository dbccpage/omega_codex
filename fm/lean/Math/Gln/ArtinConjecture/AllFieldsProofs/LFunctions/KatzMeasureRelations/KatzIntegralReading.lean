import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z

theorem headKatzReadAll_holds : ArtinAllFieldsProofs.Z.G.HeadKatzReadAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeadKatzReadAll
  intro p _ hU hT hK B hB hC hTg π S h1 h2 h3 _ h rec hrec Θ hΘ f hf
  obtain ⟨θ, hθ, -⟩ := hT π.K S rec hrec Θ
  have hk := hK B hB hC π S h1 h2 h3 h rec hrec Θ hΘ θ hθ
  rw [← hU B hB hC hTg π S h1 h2 h3 θ hk f hf]
  exact hθ f hf

end ArtinAllFieldsProofs.Z.G
