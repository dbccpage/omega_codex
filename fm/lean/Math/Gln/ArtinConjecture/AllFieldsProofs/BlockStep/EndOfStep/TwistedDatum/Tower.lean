import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Resolution
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartFiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBettiX
open CategoryTheory Limits ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [ArtinAllFields.IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W} {𝔒 : Type} [CommRing 𝔒]


theorem test_tower (P : Step C 𝔯 n M) (𝔡 : Disc C 𝔯 𝔒) : IsTower P.B.V (𝔡.test P.π) := by
  obtain ⟨⟨b, hb⟩, hm⟩ := P.test.isTower
  refine ⟨⟨b, fun i k hk => Functor.map_isZero (baseChangeRep (𝔯.Grp (ClassGroupModTorsion C.S) i.1)) (hb i k hk)⟩, fun i k => ?_⟩
  have h := hm i k
  have := h.free
  exact ⟨ArtinAllFieldsProofs.SmoothModuleBaseChange.isSmooth_baseChange h.smooth, inferInstanceAs (Module.Free _ (TensorProduct _ _ _)), fun g => ArtinAllFieldsProofs.SmoothModuleBaseChange.bcRep_rho_congr _ (h.at_ g)⟩

end ArtinAllFieldsProofs.DiscComplexOpenFace.EndsBettiX
