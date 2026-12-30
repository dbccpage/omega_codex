import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx CategoryTheory IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]

theorem approx_eps (C : Ctx F W) (𝔯 : Rings p W) (T : F.Lev) (l : ClassGroupModTorsion T → 𝔯.Λ) (hl : CyclicPatchedModules.IsLetter l) :
    C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T) (Classical.epsilon (C.D.Approx 𝔯.x (l ∘ ClassGroupModTorsion.mk T))) := by
  have hc : CyclicPatchedModules.IsLetter (l ∘ ClassGroupModTorsion.mk T) := fun k => by
    obtain ⟨U, hU⟩ := hl k
    refine ⟨U.comap (ClassGroupModTorsion.mk T).toMonoidHom (ClassGroupModTorsion.mk T).continuous, fun g h hh => ?_⟩
    have := hU (ClassGroupModTorsion.mk T g) (ClassGroupModTorsion.mk T h) hh
    rwa [← map_mul] at this
  exact Classical.epsilon_spec (C.D.exists_approx 𝔯.lim hc)

end ArtinAllFieldsProofs.StageRingChange
