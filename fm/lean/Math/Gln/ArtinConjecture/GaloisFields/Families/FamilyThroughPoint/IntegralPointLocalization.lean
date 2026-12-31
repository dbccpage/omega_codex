import Gln.ArtinConjecture.GaloisFields.Statements.FamilyThroughBasePoint.RankComparison
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.ResidueFieldLift
import Gln.ArtinConjecture.GaloisFields.Families.Bases.WeightGroup
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.PointReduction
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
open scoped nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.f2_21k
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem sr_isCNL_isDomain_isIntegrallyClosed {B : Base} (D : Datum B) (c : Coef B) :
    ArtinSoluble.CA.IsCNL (WeightDiamondIwasawaAlgebra D c) ∧ IsDomain (WeightDiamondIwasawaAlgebra D c) ∧ IsIntegrallyClosed (WeightDiamondIwasawaAlgebra D c) := by
  obtain ⟨⟨hd, hdvr, hcomp, -⟩, -⟩ := ArtinGalois.Fam.coefficientRingProperties_holds B c
  obtain ⟨-, -, hpc⟩ := ArtinGaloisProofs.f6_65.coefficientRing_noetherian_normal_complete c
  obtain ⟨hzp, -⟩ := ArtinGaloisProofs.f6_65.weightGroup_isFiniteZpModule_and_torsionFree D
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.f6_65.sr_normal (D := D) c
  exact ⟨{}, h1, h2⟩

theorem o_facts {B : Base} (c : Coef B) :
    ∃ (_ : IsLocalRing c.O), Finite (IsLocalRing.ResidueField c.O) := by
  obtain ⟨⟨hd, hdvr, hcomp, hfin, -⟩, -⟩ := ArtinGalois.Fam.coefficientRingProperties_holds B c
  exact ⟨inferInstance, hfin⟩

theorem point_O {B : Base} (Ep : IntermediateField ℚ_[B.p] (Ql B.p)) {A : Type} [CommRing A] [IsDomain A]
    (x0 : A →+* Ql B.p) (hx0 : ∀ a, x0 a ∈ Oof B Ep) (a0 : A) (ha0 : x0 a0 ≠ 0)
    (hbij : Function.Bijective (Localization.awayMap (algebraMap A (integralClosure A (FractionRing A))) a0)) :
    Nonempty (integralClosure A (FractionRing A) →+* Oof B Ep) := by
  set T := integralClosure A (FractionRing A) with hT
  set f := algebraMap A T with hf
  let E := RingEquiv.ofBijective _ hbij
  let x1 : Localization.Away a0 →+* Ql B.p := IsLocalization.Away.lift a0 (isUnit_iff_ne_zero.2 ha0)
  have hx1 : ∀ t, x1 (algebraMap A (Localization.Away a0) t) = x0 t := fun t =>
    IsLocalization.Away.lift_eq a0 _ t
  let y : T →+* Ql B.p := x1.comp (E.symm.toRingHom.comp (algebraMap T (Localization.Away (f a0))))
  have hyf : ∀ t, y (f t) = x0 t := by
    intro t
    have h1 : E.symm (algebraMap T _ (f t)) = algebraMap A (Localization.Away a0) t := by
      rw [RingEquiv.symm_apply_eq]
      show _ = Localization.awayMap f a0 _
      simp [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    show x1 (E.symm (algebraMap T _ (f t))) = x0 t
    rw [h1, hx1]
  have hEp : ∀ z, y z ∈ Ep := by
    intro z
    obtain ⟨⟨b, _, k, rfl⟩, hw⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers a0) (E.symm (algebraMap T _ z))
    have hs := IsLocalization.mk'_spec (Localization.Away a0) b (⟨a0 ^ k, k, rfl⟩ : Submonoid.powers a0)
    have hm : y z * x0 (a0 ^ k) = x0 b := by
      have := congrArg x1 hs
      rw [map_mul, hx1, hx1] at this
      show x1 (E.symm (algebraMap T _ z)) * x0 (a0 ^ k) = x0 b
      rw [← hw]; exact this
    have hne : x0 (a0 ^ k) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ha0
    rw [eq_div_of_mul_eq hne hm]
    exact div_mem (Subring.mem_inf.1 (hx0 b)).1 (Subring.mem_inf.1 (hx0 (a0 ^ k))).1
  let V := (Valued.v : Valuation (Ql B.p) NNReal)
  have hV : ∀ a, x0 a ∈ V.integer := fun a => (Subring.mem_inf.1 (hx0 a)).2
  let x0' : A →+* V.integer := x0.codRestrict V.integer hV
  have hO : ∀ z, y z ∈ Oof B Ep := by
    intro z
    have hint : IsIntegral V.integer (y z) :=
      IsIntegral.map_of_comp_eq x0' y (by ext t; exact (hyf t).symm) (Algebra.IsIntegral.isIntegral (R := A) z)
    exact Subring.mem_inf.2 ⟨hEp z, Valuation.Integers.mem_of_integral (Valuation.integer.integers V) hint⟩
  exact ⟨y.codRestrict _ hO⟩

end ArtinGaloisProofs.f2_21k
