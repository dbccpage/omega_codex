import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Statement
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Recognition
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.FiniteImage
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckePointsOverArithmetic
open ArtinGalois.Fam ArtinGalois.Fam.HeckePolysInterpolate ArtinGalois.Fam.HeckePointsOverArithmetic
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)

variable {B : Base}

def zpO (c : Coef B) : ℤ_[B.p] →+* c.O :=
  (algebraMap ℤ_[B.p] (Ql B.p)).codRestrict (Oof B c.Ep) fun q => by
    refine ⟨?_, ?_⟩
    · show algebraMap ℤ_[B.p] (Ql B.p) q ∈ c.Ep
      rw [show algebraMap ℤ_[B.p] (Ql B.p) q = algebraMap ℚ_[B.p] (Ql B.p) (q : ℚ_[B.p]) from rfl]
      exact IntermediateField.algebraMap_mem _ _
    · show algebraMap ℤ_[B.p] (Ql B.p) q ∈ ((Valued.v : Valuation (Ql B.p) NNReal).valuationSubring)
      have h : ‖algebraMap ℤ_[B.p] (Ql B.p) q‖ ≤ 1 := by
        rw [show algebraMap ℤ_[B.p] (Ql B.p) q = algebraMap ℚ_[B.p] (Ql B.p) (q : ℚ_[B.p]) from rfl, norm_algebraMap']
        exact PadicInt.norm_le_one q
      simpa [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe] using h

theorem ev_le (c : Coef B) (hO : CoefficientRingProperties) {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule B.p G]
    (ev : ArtinSoluble.Iwasawa c.O G →+* Ql B.p) (h1 : ∀ o : c.O, ev (algebraMap c.O _ o) = o) (a : ArtinSoluble.Iwasawa c.O G) :
    ‖ev a‖ ≤ 1 := by
  have := ArtinGaloisProofs.AnchorFamilyExistence.pComplete_coefficientRing c hO
  set o := ArtinSoluble.Iwasawa.aug c.O G a with ho
  set x := a - algebraMap c.O (ArtinSoluble.Iwasawa c.O G) o with hxd
  have hx : ArtinSoluble.Iwasawa.aug c.O G x = 0 := by
    rw [hxd, map_sub, AlgHom.commutes, ← ho]; simp
  have hψ : ev.comp ((algebraMap c.O (ArtinSoluble.Iwasawa c.O G)).comp (zpO c)) = algebraMap ℤ_[B.p] (Ql B.p) := by
    ext q; simp only [RingHom.comp_apply, h1]; rfl
  have hA : (ArtinSoluble.Iwasawa.aug c.O G).toRingHom.comp ((algebraMap c.O (ArtinSoluble.Iwasawa c.O G)).comp (zpO c)) = zpO c := by
    ext q; simp
  have ht : ‖ev x‖ ≤ 1 := by
    by_contra hlt0
    have hlt := lt_of_not_ge hlt0
    have t0 : ev x ≠ 0 := by intro h; rw [h, norm_zero] at hlt; linarith
    have hs : ‖(ev x)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hlt.le
    obtain ⟨Q, hQm, hQ⟩ := ArtinGaloisProofs.KisinCrystallineQuotient.isIntegral_padicInt_of_norm_le_one hs
    let _ : Invertible (ev x)⁻¹ := invertibleOfNonzero (inv_ne_zero t0)
    have hP : Polynomial.eval₂ (algebraMap ℤ_[B.p] (Ql B.p)) (ev x) Q.reverse = 0 := by
      have := Polynomial.eval₂_reverse_mul_pow (algebraMap ℤ_[B.p] (Ql B.p)) ((ev x)⁻¹) Q
      rw [hQ, invOf_eq_inv, inv_inv] at this
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ (inv_ne_zero t0))
    set ψ := (algebraMap c.O (ArtinSoluble.Iwasawa c.O G)).comp (zpO c)
    set zz := Polynomial.eval₂ ψ x Q.reverse
    have hz : IsUnit zz := by
      rw [ArtinSoluble.Iwasawa.isUnit_iff]
      have : ArtinSoluble.Iwasawa.aug c.O G zz = zpO c (Q.reverse.coeff 0) := by
        have := Polynomial.hom_eval₂ Q.reverse ψ (ArtinSoluble.Iwasawa.aug c.O G).toRingHom x
        rw [hA] at this
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
        rw [this, hx, Polynomial.eval₂_at_zero]
      rw [this, Polynomial.coeff_zero_reverse, hQm.leadingCoeff, map_one]
      exact isUnit_one
    have hev : ev zz = 0 := by
      rw [Polynomial.hom_eval₂, hψ]; exact hP
    exact (hz.map ev).ne_zero hev
  have hsum : a = x + algebraMap c.O _ o := by rw [hxd, sub_add_cancel]
  rw [hsum, map_add, h1]
  exact (ArtinGaloisProofs.AnchorFamilyExistence.um _ _).trans (max_le ht (ArtinGaloisProofs.AnchorFamilyExistence.norm_coe_coefficient_le_one o))

end ArtinGaloisProofs.HeckePointsOverArithmetic
