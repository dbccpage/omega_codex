import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Density
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.BaseChangeMap.SymmetricFunctionsOfPowers
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.HeckePolynomialSplitting
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.DegreeOnePlaces
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.DescentMinimalPrime
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep ArtinGalois.Fam.DescentMinimalPrime
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

section J
variable {B : Base} {D1 D2 : Datum B} {c : Coef B} {H : Type} (C : Cx D1 c H)
  (lm : bS D1 c →+* WeightDiamondIwasawaAlgebra D1 c) (hlm : ∀ s x, IsLimS D1 c s x ↔ lm s = x)
  (T2 : Cmp D2 c) (τT : bT D2 c →+* bT D1 c) (Θ : bT D1 c →+* bT D1 c)
  (Q : Ideal ((ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT))

theorem mk_descentComponentPrime_eq_zero_of_eq_zero (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (t : bT D2 c) (ht : T2.π t = 0) :
    Ideal.Quotient.mk (DescentComponentPrime C lm hlm T2 τT Θ Q) (pi0 C lm hlm (τT t)) = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, pi0_mem_descentComponentPrime C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY]
  apply mem_Qb_of_forall_eq_zero C lm hlm T2 τT Θ Q hS h61 hC hΘY
  rintro y ⟨-, x', hx'⟩
  have := RingHom.congr_fun hx' t
  simp only [RingHom.comp_apply] at this
  rw [this, ht, map_zero]

def jm (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) : T2.A →+* (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentComponentPrime C lm hlm T2 τT Θ Q :=
  (Ideal.Quotient.lift (RingHom.ker T2.π) ((Ideal.Quotient.mk _).comp ((pi0 C lm hlm).comp τT)) fun t ht => by
      rw [RingHom.comp_apply]
      exact mk_descentComponentPrime_eq_zero_of_eq_zero C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY t ht).comp
    (RingHom.quotientKerEquivOfSurjective T2.surj).symm.toRingHom

theorem jm_pi_eq_mk_pi0 (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (t : bT D2 c) :
    jm C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY (T2.π t) = Ideal.Quotient.mk _ (pi0 C lm hlm (τT t)) := by
  have e : (RingHom.quotientKerEquivOfSurjective T2.surj).symm (T2.π t) = Ideal.Quotient.mk _ t := by
    rw [RingEquiv.symm_apply_eq]; rfl
  simp only [jm, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
    Ideal.Quotient.lift_mk]

theorem componentPoint_comp_jm (lsurj : Function.Surjective lm) (hS : WeightRingProperties) (h61 : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses)
    (hΘY : ∀ y ∈ LimitsOfDescents T2 τT, y.comp Θ ∈ LimitsOfDescents T2 τT) (hΘτ : ∀ y ∈ LimitsOfDescents T2 τT, (y.comp Θ).comp τT = y.comp τT)
    (zq : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentLimitClosureIdeal C lm hlm T2 τT →+* Ql B.p) (x2 : T2.A →+* Ql B.p)
    (hzx : zq.comp (j0 C lm hlm T2 τT) = x2)
    (ψ1 : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C →+* Ql B.p)
    (hψ1 : ψ1.comp (pi0 C lm hlm) = ((zq.comp (Ideal.Quotient.mk _)).comp (pi0 C lm hlm)).comp Θ)
    (x1 : (ArtinGaloisProofs.F8F_rec.base lm hlm).X C ⧸ DescentComponentPrime C lm hlm T2 τT Θ Q →+* Ql B.p)
    (hx1 : ∀ u, x1 (Ideal.Quotient.mk _ u) = ψ1 u) :
    x1.comp (jm C lm hlm T2 τT Θ Q lsurj hS h61 hC hΘY) = x2 := by
  refine RingHom.ext fun a => ?_
  obtain ⟨t, rfl⟩ := T2.surj a
  rw [RingHom.comp_apply, jm_pi_eq_mk_pi0, hx1]
  have h1 := RingHom.congr_fun hψ1 (τT t)
  simp only [RingHom.comp_apply] at h1
  rw [h1, ← hzx, RingHom.comp_apply, j0_pi]
  have hd : pi0 C lm hlm (Θ (τT t) - τT t) ∈ DescentLimitClosureIdeal C lm hlm T2 τT := by
    rw [pi0_mem_descentLimitClosureIdeal C lm hlm T2 τT hS h61 hC]
    intro y hy
    have := RingHom.congr_fun (hΘτ y hy) t
    simp only [RingHom.comp_apply] at this
    rw [map_sub, this, sub_self]
  rw [map_sub, ← Ideal.Quotient.eq] at hd
  rw [hd]

end J
end ArtinGaloisProofs.DescentMinimalPrime
