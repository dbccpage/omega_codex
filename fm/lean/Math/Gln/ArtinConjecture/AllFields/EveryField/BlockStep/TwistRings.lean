import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.StageGroupRings.IwasawaLimit
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.StageGroupRings.FormalDisc
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.FlatLimit.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open CategoryTheory _root_.ArtinAllFields.Cx Sh IsLocalRing
open ArtinSoluble (Iwasawa IsFiniteZpModule)
variable {p n M N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]
  {C : Ctx F W} (𝔯 : Rings p W)

theorem Rings.nonempty_iwasawaLimitData (G : Type) [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] : Nonempty (𝔯.IwasawaLimitData G) :=
  ArtinAllFieldsProofs.GroupRingStageLimit.nonempty_iwasawa 𝔯

theorem Rings.flat (f : 𝔯.Λ →+* A) (V : ∀ i : StageIndex₂, ModuleCat.{0} (𝔯.R i.1)) (h : ∀ i, Module.Free (𝔯.R i.1) (V i)) : Module.Flat A ((𝔯.mod f).obj V) := by
  obtain ⟨hs, ⟨ν, hν⟩, ⟨r, g, -, hk⟩⟩ := 𝔯.lim
  have := h
  exact ArtinAllFieldsProofs.FlatLimitRings.flat_lim_base (V := fun i => V i) hs hk hν f

variable {𝔯} in
theorem Disc.formal {𝔒 : Type} [CommRing 𝔒] (𝔡 : Disc C 𝔯 𝔒) : ∃ η : 𝔯.mod 𝔡.f ⋙ (ArtinAllFields.OperatorCalculus.tens (MvPowerSeries.C : 𝔒 →+* DiscRing₂ 𝔒)).F ⟶
      Functor.pi (fun i : StageIndex₂ => (ArtinAllFields.OperatorCalculus.tens (algebraMap (𝔯.R i.1) (𝔯.Grp (ClassGroupModTorsion C.S) i.1))).F) ⋙ 𝔡.w.rings.mod 𝔡.g,
    ∀ V (k : ℕ), Function.Bijective (LinearMap.lTensor (DiscRing₂ 𝔒 ⧸ DiscRing₂.I 𝔒 ^ k) (η.app V).hom) :=
  ArtinAllFieldsProofs.GroupRingStageLimit.formal 𝔡

end ArtinAllFields.EF.BlockStep₂
