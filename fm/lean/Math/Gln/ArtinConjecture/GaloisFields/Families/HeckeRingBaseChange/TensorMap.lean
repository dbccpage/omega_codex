import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.LocalMap
set_option autoImplicit false
open ArtinSoluble IsLocalRing
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.ModelBaseChange

variable {B : ArtinGalois.Fam.Base} [ArtinGalois.Fam.CanP] {D D' : ArtinGalois.Fam.Datum B} {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c}
  {𝔊' : ArtinGalois.Fam.Loci D' c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {φ0' : RamanujanSelberg.G D'.K D'.N → ℂ}

def tensorHeckeMap (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) (𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ0') (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c →+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c)
    (sW : ArtinGalois.Fam.SrW D' c →+* ArtinGalois.Fam.SrW D c) (t : 𝓕'.TT →+* 𝓕.TT)
    (ht : ∀ a, t (algebraMap _ _ a) = algebraMap _ _ (s a))
    (hs : ∀ a, sW (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) (ArtinGalois.Fam.SrW D' c) a) = algebraMap _ _ (s a)) : 𝓕'.HeckeRingScalarExtension →+* 𝓕.HeckeRingScalarExtension :=
  letI : Algebra (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) 𝓕.HeckeRingScalarExtension := ((algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.HeckeRingScalarExtension).comp s).toAlgebra
  (Algebra.TensorProduct.lift
    (⟨𝓕.toW.comp t, fun a => by
      show 𝓕.toW (t (algebraMap _ _ a)) = algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.HeckeRingScalarExtension (s a)
      rw [ht]; rfl⟩ : 𝓕'.TT →ₐ[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c] 𝓕.HeckeRingScalarExtension)
    (⟨𝓕.sW.comp sW, fun a => by
      show 𝓕.sW (sW (algebraMap _ _ a)) = algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) 𝓕.HeckeRingScalarExtension (s a)
      rw [hs]; exact (Algebra.TensorProduct.includeRight (R := ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (A := 𝓕.TT)).commutes (s a)⟩ :
      ArtinGalois.Fam.SrW D' c →ₐ[ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c] 𝓕.HeckeRingScalarExtension)
    (fun _ _ => Commute.all _ _)).toRingHom

theorem tensorHeckeMap_sW (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) (𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ0') (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c →+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c)
    (sW : ArtinGalois.Fam.SrW D' c →+* ArtinGalois.Fam.SrW D c) (t : 𝓕'.TT →+* 𝓕.TT) (ht) (hs) (x : ArtinGalois.Fam.SrW D' c) :
    tensorHeckeMap 𝓕 𝓕' s sW t ht hs (𝓕'.sW x) = 𝓕.sW (sW x) := by
  simp only [tensorHeckeMap, ArtinGalois.Fam.FamilyThroughAnchor.sW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]
  simp

theorem tensorHeckeMap_toW (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) (𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ0') (s : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c →+* ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c)
    (sW : ArtinGalois.Fam.SrW D' c →+* ArtinGalois.Fam.SrW D c) (t : 𝓕'.TT →+* 𝓕.TT) (ht) (hs) (a : 𝓕'.TT) :
    tensorHeckeMap 𝓕 𝓕' s sW t ht hs (𝓕'.toW a) = 𝓕.toW (t a) := by
  simp only [tensorHeckeMap, ArtinGalois.Fam.FamilyThroughAnchor.toW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.lift_tmul]
  simp

omit [ArtinGalois.Fam.CanP] in
theorem smW_algebraMap (L : ArtinGalois.Fam.DatumLiesOver D D') (a : ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) :
    ArtinGalois.ReciprocityTheoremAssembly.smW L c (algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) (ArtinGalois.Fam.SrW D' c) a) = algebraMap _ _ (L.sm c a) := by
  have e : ∀ y, algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D' c) (ArtinGalois.Fam.SrW D' c) y = Iwasawa.mapCoeff _ (ArtinGalois.Fam.oW c) y :=
    fun _ => rfl
  have e' : ∀ y, algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra D c) (ArtinGalois.Fam.SrW D c) y = Iwasawa.mapCoeff _ (ArtinGalois.Fam.oW c) y :=
    fun _ => rfl
  rw [e, e']
  simp only [ArtinGalois.ReciprocityTheoremAssembly.smW, ArtinGalois.Fam.DatumLiesOver.sm, ArtinGalois.Fam.iwasawaAlgebraMap, RingHom.comp_apply, Iwasawa.mapCoeff_id]
  exact Iwasawa.push_mapCoeff _ _ _

omit [ArtinGalois.Fam.CanP] in
theorem isLocalHom_smW (L : ArtinGalois.Fam.DatumLiesOver D D') [IsFiniteZpModule B.p (ArtinGalois.Fam.WeightGroup D' × ArtinGalois.Fam.Dg D')] [PComplete B.p c.WW] :
    IsLocalHom (ArtinGalois.ReciprocityTheoremAssembly.smW L c) := by
  refine ⟨fun x hx => ?_⟩
  have hx' : IsUnit (Iwasawa.push c.WW ⟨L.ν, L.cont⟩ (Iwasawa.mapCoeff _ (RingHom.id _) x)) := hx
  rw [Iwasawa.mapCoeff_id] at hx'
  exact isUnit_of_map_unit (Iwasawa.push c.WW ⟨L.ν, L.cont⟩) x hx'

end ArtinGaloisProofs.ModelBaseChange
