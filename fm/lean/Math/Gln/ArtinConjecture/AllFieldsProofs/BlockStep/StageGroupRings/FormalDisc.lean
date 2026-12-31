import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.StageGroupRings.IwasawaLimit
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.StageGroupRings.FormalNeighbourhood
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GroupRingStageLimit
open CategoryTheory _root_.ArtinAllFields _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF _root_.ArtinAllFields.EF.BlockStep₂ Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W}

theorem formal {𝔒 : Type} [CommRing 𝔒] (𝔡 : Disc C 𝔯 𝔒) : ∃ η : 𝔯.mod 𝔡.f ⋙ (ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F ⟶
      Functor.pi (fun i : StageIndex₂ => (ArtinAllFields.OperatorCalculus.tens (algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1))).F) ⋙ 𝔡.w.rings.mod 𝔡.g,
    ∀ V (k : ℕ), Function.Bijective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ DiscRing₂.I 𝔒 ^ k) (η.app V).hom) := by
  obtain ⟨d, γ, hγ⟩ := exists_gens (p := p) (ClassGroupModTorsion C.S)
  refine formal_gen (S := fun i : StageIndex₂ => 𝔯.Grp (ClassGroupModTorsion C.S) i.1) (fun i : StageIndex₂ => algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1))
    𝔯.x 𝔡.w.x 𝔡.f 𝔡.g (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒) (fun a => ?_) (Qs := fun i : StageIndex₂ => Pat.Qt (ClassGroupModTorsion C.S) i.1)
    (fun (i : StageIndex₂) t => ((γ t : ClassGroupModTorsion C.S) : Pat.Qt (ClassGroupModTorsion C.S) i.1)) (fun i => hγ i.1)
    (fun i : StageIndex₂ => MonoidAlgebra.of (𝔯.R i.1) (Pat.Qt (ClassGroupModTorsion C.S) i.1)) (fun i => ?_) (DiscRing₂.I 𝔒) (fun t => ?_)
  · rw [← 𝔡.w.const a]; exact 𝔡.const _
  · exact basis_groupRing ((algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1)).toAlgebra) fun r => by
      change algebraMap (𝔯.R i.1) (MonoidAlgebra (𝔯.R i.1) (Pat.Qt (ClassGroupModTorsion C.S) i.1)) r = _
      simp [MonoidAlgebra.coe_algebraMap]
  · change 𝔡.g (𝔡.w.x (𝔯.of (ClassGroupModTorsion C.S) (γ t) - 1)) ∈ _
    rw [map_sub 𝔡.w.x, map_one, 𝔡.w.of, map_sub, map_one, DiscRing₂.I, RingHom.mem_ker, map_sub, map_one, 𝔡.origin, sub_self]

end ArtinAllFieldsProofs.GroupRingStageLimit
