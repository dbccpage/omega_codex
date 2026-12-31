import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.RayClassFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical

open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G in
theorem ArtinAllFieldsProofs.Z.G.headFrobUnifAll_holds : ArtinAllFieldsProofs.Z.G.HeadFrobUnifAll := by
  unfold ArtinAllFieldsProofs.Z.G.HeadFrobUnifAll ArtinAllFieldsProofs.Z.G.HeadFrobUnif
  intro p _ K _ S hS rec hrec v hv φ hφ w hw y hy f hf g
  have hwS : w ∉ levelOf K S := fun h => ArtinAllFieldsLemmas.FiniteOrderTwistDensity.not_under hS hv w h hw
  have hcls := hrec.2.2 w hwS y hy v φ hφ hw
  simp only [pull, map_mul, hcls]
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul (galKer K (levelOf K S)) (⟨φ, hφ.1⟩ * (rec g).out)
  rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hx
  rw [hx, ArtinAllFieldsLemmas.FiniteOrderTwistDensity.fn_mul_mem hf x.2]
  rfl
