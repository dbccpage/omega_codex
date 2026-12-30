import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawBaseChange
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.WeakNeronModel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheafOfModules.PresheafExteriorPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.Determinant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.SectionsTensor
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.SheavesOfModules.KaehlerModule
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.TopFormOrder
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModel.MinimalComponentReadings
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.GenericFibreOpenImmersion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkNormalDiscreteValuation
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Stalks.FractionRing
section
namespace FermatProofs.S_AlgebraicGeometry_isIso_lift_baseChange_fst_baseChange_snd
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem solution
    {S S' Z X : Scheme.{u}} (z : Z ⟶ S) (f : X ⟶ S) (ι : S' ⟶ S) :
    IsIso
      (pullback.lift
        (pullback.lift (pullback.fst (pullback.fst z f ≫ z) ι ≫ pullback.fst z f)
          (pullback.snd (pullback.fst z f ≫ z) ι)
          (by rw [Category.assoc]; exact pullback.condition))
        (pullback.lift (pullback.fst (pullback.fst z f ≫ z) ι ≫ pullback.snd z f)
          (pullback.snd (pullback.fst z f ≫ z) ι)
          (by rw [Category.assoc, ← pullback.condition (f := z) (g := f)]; exact pullback.condition))
        (by rw [pullback.lift_snd, pullback.lift_snd]) :
        pullback (pullback.fst z f ≫ z) ι ⟶ pullback (pullback.snd z ι) (pullback.snd f ι)) := by

  have wA : (pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.fst z ι) ≫ z =
      (pullback.snd (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.fst f ι) ≫ f := by
    have h1 : pullback.fst z ι ≫ z = pullback.snd z ι ≫ ι := pullback.condition
    have h2 : pullback.fst f ι ≫ f = pullback.snd f ι ≫ ι := pullback.condition
    have h3 : pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.snd z ι =
        pullback.snd (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.snd f ι := pullback.condition
    simp only [Category.assoc, h1, h2]
    rw [← Category.assoc, h3, Category.assoc]
  let A : pullback (pullback.snd z ι) (pullback.snd f ι) ⟶ pullback z f :=
    pullback.lift (pullback.fst _ _ ≫ pullback.fst z ι) (pullback.snd _ _ ≫ pullback.fst f ι) wA
  have hA1 : A ≫ pullback.fst z f = pullback.fst _ _ ≫ pullback.fst z ι := pullback.lift_fst _ _ _
  have hA2 : A ≫ pullback.snd z f = pullback.snd _ _ ≫ pullback.fst f ι := pullback.lift_snd _ _ _
  have wAB : A ≫ (pullback.fst z f ≫ z) = (pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ pullback.snd z ι) ≫ ι := by
    rw [← Category.assoc, hA1, Category.assoc, Category.assoc]
    exact congrArg (pullback.fst (pullback.snd z ι) (pullback.snd f ι) ≫ ·) pullback.condition
  let inv : pullback (pullback.snd z ι) (pullback.snd f ι) ⟶ pullback (pullback.fst z f ≫ z) ι :=
    pullback.lift A (pullback.fst _ _ ≫ pullback.snd z ι) wAB
  have hI1 : inv ≫ pullback.fst (pullback.fst z f ≫ z) ι = A := pullback.lift_fst _ _ _
  have hI2 : inv ≫ pullback.snd (pullback.fst z f ≫ z) ι = pullback.fst _ _ ≫ pullback.snd z ι := pullback.lift_snd _ _ _
  refine ⟨⟨inv, ?_, ?_⟩⟩
  ·
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, reassoc_of% hI1, reassoc_of% hA1, hA1,
          pullback.lift_fst_assoc, pullback.lift_fst]
      · simp only [Category.assoc, Category.id_comp, reassoc_of% hI1, reassoc_of% hA2, hA2,
          pullback.lift_snd_assoc, pullback.lift_fst_assoc, pullback.lift_fst]
    · simp only [Category.assoc, Category.id_comp, reassoc_of% hI2, hI2,
        pullback.lift_fst_assoc, pullback.lift_snd]
  ·
    apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc, pullback.lift_fst,
          reassoc_of% hI1, hA1]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc, pullback.lift_snd, hI2]
    · apply pullback.hom_ext
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd_assoc, pullback.lift_fst,
          reassoc_of% hI1, hA2]
      · simp only [Category.assoc, Category.id_comp, pullback.lift_snd_assoc, pullback.lift_snd, hI2]
        exact pullback.condition
end S_AlgebraicGeometry_isIso_lift_baseChange_fst_baseChange_snd
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

theorem AlgebraicGeometry.isIso_lift_baseChange_fst_baseChange_snd
    {S S' Z X : Scheme.{u}} (z : Z ⟶ S) (f : X ⟶ S) (ι : S' ⟶ S) :
    IsIso
      (pullback.lift
        (pullback.lift (pullback.fst (pullback.fst z f ≫ z) ι ≫ pullback.fst z f)
          (pullback.snd (pullback.fst z f ≫ z) ι)
          (by rw [Category.assoc]; exact pullback.condition))
        (pullback.lift (pullback.fst (pullback.fst z f ≫ z) ι ≫ pullback.snd z f)
          (pullback.snd (pullback.fst z f ≫ z) ι)
          (by rw [Category.assoc, ← pullback.condition (f := z) (g := f)]; exact pullback.condition))
        (by rw [pullback.lift_snd, pullback.lift_snd]) :
        pullback (pullback.fst z f ≫ z) ι ⟶ pullback (pullback.snd z ι) (pullback.snd f ι)) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_isIso_lift_baseChange_fst_baseChange_snd.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian"

universe u

noncomputable section

namespace GoodReductionJacobian
p2m_export "GoodReductionJacobian" "schemeHomOverComp schemeHomOverComp_coe RelativeGroupLaw"
namespace RelativeGroupLaw
p2m_export "GoodReductionJacobian.RelativeGroupLaw" "mul_inv_cancel one_natural mul_assoc one mul_natural inv one_mul inv_mul_cancel mul"
namespace Shear
p2m_open "GoodReductionJacobian.RelativeGroupLaw GoodReductionJacobian"

variable {R : Type u} [CommRing R] {G T : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R g) (t : T ⟶ Spec (CommRingCat.of R))

def prG : SchemeHomOver (pullback.fst t g ≫ t) g := ⟨pullback.snd t g, pullback.condition.symm⟩

private def _root_.GoodReductionJacobian.RelativeGroupLaw.Shear.lift (b : SchemeHomOver t g) : SchemeHomOver (pullback.fst t g ≫ t) g :=
  ⟨pullback.fst t g ≫ b.1, by rw [Category.assoc, b.2]⟩

p2m_export "GoodReductionJacobian.RelativeGroupLaw.Shear" "lift"
lemma lift_eq (b : SchemeHomOver t g) :
    lift t b = GoodReductionJacobian.schemeHomOverComp (pullback.fst t g) rfl b := rfl

def shear (b : SchemeHomOver t g) : pullback t g ⟶ pullback t g :=
  pullback.lift (pullback.fst t g) (L.mul (pullback.fst t g ≫ t) (lift t b) (prG t)).1
    (L.mul (pullback.fst t g ≫ t) (lift t b) (prG t)).2.symm

@[scoped simp] lemma shear_fst (b : SchemeHomOver t g) : shear L t b ≫ pullback.fst t g = pullback.fst t g :=
  pullback.lift_fst _ _ _

@[scoped simp] lemma shear_snd (b : SchemeHomOver t g) :
    shear L t b ≫ pullback.snd t g = (L.mul (pullback.fst t g ≫ t) (lift t b) (prG t)).1 :=
  pullback.lift_snd _ _ _

lemma mul_lift (b c : SchemeHomOver t g) :
    L.mul (pullback.fst t g ≫ t) (lift t b) (lift t c) = lift t (L.mul t b c) := by
  rw [lift_eq, lift_eq, lift_eq, ← L.mul_natural]

lemma shear_comp_shear (b c : SchemeHomOver t g) :
    shear L t b ≫ shear L t c = shear L t (L.mul t c b) := by
  have hψ : shear L t b ≫ pullback.fst t g ≫ t = pullback.fst t g ≫ t := by
    rw [← Category.assoc, shear_fst]
  apply pullback.hom_ext
  · simp only [Category.assoc, shear_fst]
  · simp only [Category.assoc, shear_snd]
    have nat := congrArg Subtype.val
      (L.mul_natural (pullback.fst t g ≫ t) (pullback.fst t g ≫ t) (shear L t b) hψ (lift t c) (prG t))
    simp only [GoodReductionJacobian.schemeHomOverComp_coe] at nat
    rw [nat]
    have h1 : GoodReductionJacobian.schemeHomOverComp (shear L t b) hψ (lift t c) = lift t c := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, lift, ← Category.assoc, shear_fst]
    have h2 : GoodReductionJacobian.schemeHomOverComp (shear L t b) hψ (prG t) =
        L.mul (pullback.fst t g ≫ t) (lift t b) (prG t) := by
      apply Subtype.ext
      simp only [GoodReductionJacobian.schemeHomOverComp_coe, prG, shear_snd]
    rw [h1, h2, ← L.mul_assoc, mul_lift]

lemma shear_one : shear L t (L.one t) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [shear_fst, Category.id_comp]
  · simp only [shear_snd, Category.id_comp]
    have : lift t (L.one t) = L.one (pullback.fst t g ≫ t) := by
      rw [lift_eq, L.one_natural]
    rw [this, L.one_mul]
    rfl

def shearIso (a : SchemeHomOver t g) : pullback t g ≅ pullback t g where
  hom := shear L t a
  inv := shear L t (L.inv t a)
  hom_inv_id := by rw [shear_comp_shear, L.inv_mul_cancel, shear_one]
  inv_hom_id := by rw [shear_comp_shear, L.mul_inv_cancel, shear_one]

end GoodReductionJacobian.RelativeGroupLaw.Shear
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian.RelativeGroupLaw.Shear"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian.RelativeGroupLaw"
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian"

end
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian.RelativeGroupLaw FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.GoodReductionJacobian.RelativeGroupLaw.Shear"

open GoodReductionJacobian.RelativeGroupLaw.Shear in
theorem solution
    {R : Type u} [CommRing R] {G T : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R g) (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t g) :
    ∃ σ : pullback t g ≅ pullback t g,
      σ.hom ≫ pullback.fst t g = pullback.fst t g ∧
      σ.hom ≫ pullback.snd t g =
        (L.mul (pullback.fst t g ≫ t) ⟨pullback.fst t g ≫ a.1, by rw [Category.assoc, a.2]⟩
          ⟨pullback.snd t g, pullback.condition.symm⟩).1 :=
  ⟨shearIso L t a, shear_fst L t a, shear_snd L t a⟩
end S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul
end FermatProofs
end
section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul
    {R : Type u} [CommRing R] {G T : Scheme.{u}} {g : G ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R g) (t : T ⟶ Spec (CommRingCat.of R)) (a : SchemeHomOver t g) :
    ∃ σ : pullback t g ≅ pullback t g,
      σ.hom ≫ pullback.fst t g = pullback.fst t g ∧
      σ.hom ≫ pullback.snd t g =
        (L.mul (pullback.fst t g ≫ t) ⟨pullback.fst t g ≫ a.1, by rw [Category.assoc, a.2]⟩
          ⟨pullback.snd t g, pullback.condition.symm⟩).1 := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul.solution
end
section
namespace FermatProofs.StalkFractionFieldTranslation

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra FermatProofs.StalkFractionFieldTranslation.NeronModelInfra GoodReductionJacobian"

universe u

namespace NeronModelInfra
p2m_export "NeronModelInfra" "specGenericFibreInclusion SchemeHomOver genericFibreRestrict schemeHomOverComp schemeHomOverComp_coe ComponentReading range_specGenericFibreInclusion_eq_basicOpen"
namespace L0
p2m_open "NeronModelInfra"

theorem isOpenImmersion_opensRange_ι_comp_translate
    {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    [IsOpenImmersion (specGenericFibreInclusion R K)]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)} (LXK : RelativeGroupLaw K gK)
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK) [IsIso e.1]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R))
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (Y : Scheme.{u}) (fY : Y ⟶ Spec (CommRingCat.of R))
    (eY : SchemeHomOver (pullback.snd fY (specGenericFibreInclusion R K)) gK) [IsOpenImmersion eY.1]
    (U₀ : (pullback z f).Opens) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) fY)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K fY (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) eY).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z fY) (hv₁ : v ≫ pullback.fst z fY = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z fY = τ₀.1) :
    IsOpenImmersion
      ((pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)).opensRange.ι ≫ v) := by

  have hq : v ≫ (pullback.fst z fY ≫ z) = (U₀.ι ≫ pullback.fst z f ≫ z) := by
    simp only [← Category.assoc, hv₁]

  let mapU : pullback (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ⟶ pullback (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) :=
    pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _) (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  let w : pullback (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ⟶ pullback (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K) :=
    pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K) v (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hq])
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hmapU : IsOpenImmersion mapU :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) (inferInstance : IsOpenImmersion U₀.ι)
      (inferInstance : IsOpenImmersion (𝟙 _)) rfl (Category.id_comp _).symm

  let β : pullback (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ⟶ pullback (pullback.snd z (specGenericFibreInclusion R K)) (pullback.snd f (specGenericFibreInclusion R K)) :=
    pullback.lift
      (pullback.lift (pullback.fst (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ≫ pullback.fst z f) (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.lift (pullback.fst (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ≫ pullback.snd z f) (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
        (by rw [Category.assoc, ← pullback.condition (f := z) (g := f)]; exact pullback.condition))
      (by rw [pullback.lift_snd, pullback.lift_snd])
  haveI hβ : IsIso β := AlgebraicGeometry.isIso_lift_baseChange_fst_baseChange_snd z f (specGenericFibreInclusion R K)
  let βY : pullback (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K) ⟶ pullback (pullback.snd z (specGenericFibreInclusion R K)) (pullback.snd fY (specGenericFibreInclusion R K)) :=
    pullback.lift
      (pullback.lift (pullback.fst (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K) ≫ pullback.fst z fY) (pullback.snd (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K))
        (by rw [Category.assoc]; exact pullback.condition))
      (pullback.lift (pullback.fst (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K) ≫ pullback.snd z fY) (pullback.snd (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K))
        (by rw [Category.assoc, ← pullback.condition (f := z) (g := fY)]; exact pullback.condition))
      (by rw [pullback.lift_snd, pullback.lift_snd])
  haveI hβY : IsIso βY := AlgebraicGeometry.isIso_lift_baseChange_fst_baseChange_snd z fY (specGenericFibreInclusion R K)

  let mapE : pullback (pullback.snd z (specGenericFibreInclusion R K)) (pullback.snd f (specGenericFibreInclusion R K)) ⟶ pullback (pullback.snd z (specGenericFibreInclusion R K)) gK :=
    pullback.map (pullback.snd z (specGenericFibreInclusion R K)) (pullback.snd f (specGenericFibreInclusion R K)) (pullback.snd z (specGenericFibreInclusion R K)) gK (𝟙 _) e.1 (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans e.2.symm)
  let mapEY : pullback (pullback.snd z (specGenericFibreInclusion R K)) (pullback.snd fY (specGenericFibreInclusion R K)) ⟶ pullback (pullback.snd z (specGenericFibreInclusion R K)) gK :=
    pullback.map (pullback.snd z (specGenericFibreInclusion R K)) (pullback.snd fY (specGenericFibreInclusion R K)) (pullback.snd z (specGenericFibreInclusion R K)) gK (𝟙 _) eY.1 (𝟙 _)
      ((Category.comp_id _).trans (Category.id_comp _).symm) ((Category.comp_id _).trans eY.2.symm)
  have hmapEY : IsOpenImmersion mapEY :=
    MorphismProperty.pullbackMap (P := @IsOpenImmersion) (inferInstance : IsOpenImmersion (𝟙 _))
      (inferInstance : IsOpenImmersion eY.1) (Category.id_comp _).symm eY.2.symm

  obtain ⟨σ, hσ₁, hσ₂⟩ := LXK.exists_iso_pullback_hom_fst_eq_and_hom_snd_eq_mul (pullback.snd z (specGenericFibreInclusion R K)) uK

  have key : w ≫ βY ≫ mapEY = mapU ≫ β ≫ mapE ≫ σ.hom := by
    apply pullback.hom_ext
    ·
      simp only [Category.assoc, hσ₁]
      simp only [mapEY, mapE, pullback.lift_fst, Category.comp_id, βY, β]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, w, mapU]
        simp only [← Category.assoc, pullback.lift_fst]
        simp only [Category.assoc, hv₁]
      · simp only [Category.assoc, pullback.lift_snd, w, mapU]
    ·
      have hψ : (β ≫ mapE) ≫ pullback.fst (pullback.snd z (specGenericFibreInclusion R K)) gK ≫ (pullback.snd z (specGenericFibreInclusion R K)) = pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) := by
        simp only [Category.assoc, mapE, β, pullback.lift_fst_assoc, Category.id_comp, pullback.lift_snd]
      have nat := congrArg Subtype.val
        (LXK.mul_natural (pullback.fst (pullback.snd z (specGenericFibreInclusion R K)) gK ≫ (pullback.snd z (specGenericFibreInclusion R K))) (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K)) (β ≫ mapE) hψ
          ⟨pullback.fst (pullback.snd z (specGenericFibreInclusion R K)) gK ≫ uK.1, by rw [Category.assoc, uK.2]⟩
          ⟨pullback.snd (pullback.snd z (specGenericFibreInclusion R K)) gK, pullback.condition.symm⟩)
      simp only [GoodReductionJacobian.schemeHomOverComp_coe] at nat
      have hA : GoodReductionJacobian.schemeHomOverComp (β ≫ mapE) hψ
            ⟨pullback.fst (pullback.snd z (specGenericFibreInclusion R K)) gK ≫ uK.1, by rw [Category.assoc, uK.2]⟩ =
          NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK := by
        apply Subtype.ext
        simp only [GoodReductionJacobian.schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe,
          genericFibreRestrict, Category.assoc, mapE, β, pullback.lift_fst_assoc, Category.id_comp]
        all_goals rfl
      have hB : GoodReductionJacobian.schemeHomOverComp (β ≫ mapE) hψ
            ⟨pullback.snd (pullback.snd z (specGenericFibreInclusion R K)) gK, pullback.condition.symm⟩ =
          NeronModelInfra.schemeHomOverComp
            (genericFibreRestrict R K f (pullback.fst z f ≫ z) ⟨pullback.snd z f, pullback.condition.symm⟩) e := by
        apply Subtype.ext
        simp only [GoodReductionJacobian.schemeHomOverComp_coe, NeronModelInfra.schemeHomOverComp_coe,
          genericFibreRestrict, Category.assoc, mapE, β, pullback.lift_snd_assoc, pullback.lift_snd]
        all_goals rfl
      rw [hA, hB] at nat

      have eL : (w ≫ βY ≫ mapEY) ≫ pullback.snd (pullback.snd z (specGenericFibreInclusion R K)) gK =
          (NeronModelInfra.schemeHomOverComp (genericFibreRestrict R K fY (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) eY).1 := by
        simp only [NeronModelInfra.schemeHomOverComp_coe, genericFibreRestrict, Category.assoc, mapEY,
          pullback.lift_snd_assoc, pullback.lift_snd]
        simp only [← Category.assoc]
        congr 1
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, βY, w, hv₂]
          all_goals rfl
        · simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
            pullback.lift_snd_assoc, βY, w, Category.comp_id]
          all_goals rfl
      rw [eL, hτ₀]
      simp only [Category.assoc, hσ₂]
      rw [← nat]
      simp only [Category.assoc, mapU]
      all_goals rfl

  haveI : IsOpenImmersion (mapU ≫ β ≫ mapE ≫ σ.hom) := inferInstance
  have hwc : IsOpenImmersion (w ≫ βY ≫ mapEY) := by rw [key]; infer_instance
  haveI : IsOpenImmersion (βY ≫ mapEY) := inferInstance
  have hw : IsOpenImmersion w := IsOpenImmersion.of_comp w (βY ≫ mapEY)

  have h4 : pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ≫ v = w ≫ pullback.fst (pullback.fst z fY ≫ z) (specGenericFibreInclusion R K) := by
    simp only [w, pullback.lift_fst]
  haveI h5 : IsOpenImmersion (pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ≫ v) := by rw [h4]; infer_instance
  have h6 : (pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)).opensRange.ι ≫ v =
      (pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)).isoOpensRange.inv ≫ pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K) ≫ v := by
    rw [Scheme.Hom.isoOpensRange_inv_comp_assoc]
  rw [h6]
  infer_instance

end NeronModelInfra.L0

namespace NeronModelInfra
p2m_export "NeronModelInfra" "specGenericFibreInclusion SchemeHomOver genericFibreRestrict schemeHomOverComp schemeHomOverComp_coe ComponentReading range_specGenericFibreInclusion_eq_basicOpen"
namespace L0
p2m_open "NeronModelInfra"

theorem exists_mem_opensRange_fst_specializes
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of R)) [Flat s] (x : S) :
    ∃ x' : S, x' ∈ (pullback.fst s (specGenericFibreInclusion R K)).opensRange ∧ x' ⤳ x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let ξ : PrimeSpectrum R := ⟨⊥, Ideal.bot_prime⟩
  have hξ : (ξ : Spec (CommRingCat.of R)) ⤳ s.base x :=
    (PrimeSpectrum.le_iff_specializes ξ (s.base x)).mp bot_le
  obtain ⟨x', hx', hx'ξ⟩ := Flat.generalizingMap s hξ
  refine ⟨x', ?_, hx'⟩
  rw [AlgebraicGeometry.Scheme.Hom.opensRange_pullbackFst]
  show s.base x' ∈ Set.range (specGenericFibreInclusion R K).base
  rw [range_specGenericFibreInclusion_eq_basicOpen R K hϖ, hx'ξ]
  show ξ ∈ PrimeSpectrum.basicOpen ϖ
  rw [PrimeSpectrum.mem_basicOpen]
  show ϖ ∉ (⊥ : Ideal R)
  rw [Ideal.mem_bot]
  exact hϖ.ne_zero

end NeronModelInfra.L0

open NeronModelInfra.L0 in
theorem solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f))
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1) :
    ∃ (_ : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
      (_ : IsDomain ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩))),
      letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) := by
  haveI hTs : Smooth T.f := T.smooth
  haveI hTe : IsOpenImmersion T.e.1 := T.isOpenImmersion

  have hD1 : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) :=
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R
      (U₀.ι ≫ pullback.fst z f ≫ z) ⟨η, hηU⟩).1
  have hD2 : IsDomain ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) :=
    (AlgebraicGeometry.Smooth.isDomain_and_isIntegrallyClosed_stalk_of_isDiscreteValuationRing R
      (pullback.fst z T.f ≫ z) (v.base ⟨η, hηU⟩)).1
  refine ⟨hD1, hD2, ?_⟩

  obtain ⟨x', hx'U, hx'η⟩ :=
    exists_mem_opensRange_fst_specializes K (U₀.ι ≫ pullback.fst z f ≫ z) ⟨η, hηU⟩

  haveI := isOpenImmersion_opensRange_ι_comp_translate K LXK X f e Z z uK T.Y T.f T.e U₀ τ₀ hτ₀ v hv₁ hv₂
  exact AlgebraicGeometry.isFractionRing_stalk_fractionRing_stalk_of_isOpenImmersion_restrict v ⟨η, hηU⟩
    (pullback.fst (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)).opensRange ⟨x', hx'U, hx'η⟩
end StalkFractionFieldTranslation
end FermatProofs
end
section
attribute [-instance] NeronModelInfra.isOpenImmersion_specGenericFibreInclusion NeronModelInfra.isLocalizationAway_uniformizer_padicInt

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem NeronModelInfra.isFractionRing_stalk_of_genericFibreRestrict_comp_eq_mul_of_pullback_lift
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    {XK : Scheme.{u}} {gK : XK ⟶ Spec (CommRingCat.of K)}
    [Smooth gK] [IsSeparated gK] [LocallyOfFiniteType gK] [QuasiCompact gK]
    (LXK : RelativeGroupLaw K gK)
    (d : ℕ) [SmoothOfRelativeDimension d gK]
    (ω : Γ(gK.topDifferentials d, ⊤))
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of R))
    (e : SchemeHomOver (pullback.snd f (specGenericFibreInclusion R K)) gK)
    [Smooth f] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [IsIso e.1]
    (Z : Scheme.{u}) (z : Z ⟶ Spec (CommRingCat.of R)) [Smooth z] [QuasiCompact z]
    (uK : SchemeHomOver (pullback.snd z (specGenericFibreInclusion R K)) gK)
    (η : ↑(pullback z f))
    (T : ComponentReading R K gK d ω)
    (U₀ : (pullback z f).Opens) (hηU : η ∈ U₀) (τ₀ : SchemeHomOver (U₀.ι ≫ pullback.fst z f ≫ z) T.f)
    (hτ₀ : (NeronModelInfra.schemeHomOverComp
              (genericFibreRestrict R K T.f (U₀.ι ≫ pullback.fst z f ≫ z) τ₀) T.e).1 =
            pullback.map (U₀.ι ≫ pullback.fst z f ≫ z) (specGenericFibreInclusion R K)
                (pullback.fst z f ≫ z) (specGenericFibreInclusion R K) U₀.ι (𝟙 _) (𝟙 _)
                (Category.comp_id _) ((Category.comp_id _).trans (Category.id_comp _).symm) ≫
              (LXK.mul (pullback.snd (pullback.fst z f ≫ z) (specGenericFibreInclusion R K))
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K z (pullback.fst z f ≫ z) ⟨pullback.fst z f, rfl⟩) uK)
                (NeronModelInfra.schemeHomOverComp
                  (genericFibreRestrict R K f (pullback.fst z f ≫ z)
                    ⟨pullback.snd z f, pullback.condition.symm⟩) e)).1)
    (v : (U₀ : Scheme.{u}) ⟶ pullback z T.f) (hv₁ : v ≫ pullback.fst z T.f = U₀.ι ≫ pullback.fst z f)
    (hv₂ : v ≫ pullback.snd z T.f = τ₀.1) :
    ∃ (_ : IsDomain ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))
      (_ : IsDomain ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩))),
      letI : Algebra ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) :=
        ((algebraMap ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩))).comp (v.stalkMap ⟨η, hηU⟩).hom).toAlgebra
      IsFractionRing ((pullback z T.f).presheaf.stalk (v.base ⟨η, hηU⟩)) (FractionRing ((U₀ : Scheme.{u}).presheaf.stalk ⟨η, hηU⟩)) := by p2m_exact_reverting @_root_.FermatProofs.StalkFractionFieldTranslation.solution
end
