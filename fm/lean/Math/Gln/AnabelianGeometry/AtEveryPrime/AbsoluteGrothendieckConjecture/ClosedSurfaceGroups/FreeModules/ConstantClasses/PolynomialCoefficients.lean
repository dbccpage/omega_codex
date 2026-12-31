import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.PolynomialCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.ConstantClasses.BaseField

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Norm
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Rho

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z) (n : ℕ)

def planePowerSumAtEveryPrime (N : ℕ) (f : ℕ → s.S.PS) : IteratedPowerSeries s.G.CC := ∑ i ∈ Finset.range N, planeY _ ^ i * planeRestrictionSeriesAtEveryPrime s n (f i)

def scalarPowerConstantAtEveryPrime (d : Fin s.S.g →₀ ℕ) : s.G.CC :=
  ((p : s.G.CC) ^ n * thetaZero₂AtEveryPrime s) ^ d 0 * ∏ l : Fin s.S.e, ((p : s.G.CC) ^ n * s.S.vr' l) ^ d l.succ

def planeCoeffPolynomialAtEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (k j : ℕ) : MvPolynomial (Fin s.S.e) s.G.CC :=
  ∑ i ∈ (Finset.range N).filter (· ≤ j),
    ∑ d ∈ (Finset.univ.finsuppAntidiag (k + (j - i))).filter (fun d : Fin s.S.g →₀ ℕ => d 0 = k),
      MvPolynomial.monomial (Finsupp.tail d) (MvPowerSeries.coeff d (f i) * scalarPowerConstantAtEveryPrime s n d)

theorem prod_substitutionScalars_pow_atEveryPrime (d : Fin s.S.g →₀ ℕ) :
    ∏ t, substitutionScalarsAtEveryPrime s n t ^ d t = scalarPowerConstantAtEveryPrime s n d * ∏ l, upsilonCoordAtEveryPrime s l ^ d l.succ := by
  rw [Fin.prod_univ_succ, scalarPowerConstantAtEveryPrime, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [substitutionScalarsAtEveryPrime, Fin.cons_zero, Fin.cons_succ, mul_pow]

theorem eval_planeCoeffPolynomial_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (k j : ℕ) :
    MvPolynomial.eval (upsilonCoordAtEveryPrime s) (planeCoeffPolynomialAtEveryPrime s n N f k j) = co (planePowerSumAtEveryPrime s n N f) k j := by
  unfold planeCoeffPolynomialAtEveryPrime planePowerSumAtEveryPrime
  rw [map_sum, Finset.sum_filter, co, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [planeY, ← map_pow, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs with hij
  · have := co_levelLeafSeriesToPlane s.S (substitutionScalarsAtEveryPrime s n) (f i) k (j - i)
    rw [co] at this
    rw [planeRestrictionSeriesAtEveryPrime, this, map_sum]
    refine Finset.sum_congr (by congr) fun d _ => ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_pow, prod_substitutionScalars_pow_atEveryPrime, mul_assoc]
    rfl
  · rfl

theorem scalarPowerConstant_mem_thetaBaseField_atEveryPrime (d : Fin s.S.g →₀ ℕ) : scalarPowerConstantAtEveryPrime s n d ∈ thetaBaseFieldAtEveryPrime s :=
  mul_mem (pow_mem (mul_mem (pow_mem (natCast_mem_thetaBaseField_atEveryPrime s p) n) (theta_mem_thetaBaseField_atEveryPrime s 0)) _)
    (prod_mem fun l _ => pow_mem (mul_mem (pow_mem (natCast_mem_thetaBaseField_atEveryPrime s p) n) (radiusScalar_mem_thetaBaseField_atEveryPrime s l)) _)

theorem coeff_planeCoeffPolynomial_mem_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) (hf : ∀ i d, MvPowerSeries.coeff d (f i) ∈ thetaBaseFieldAtEveryPrime s) (k j : ℕ)
    (I : Fin s.S.e →₀ ℕ) : (planeCoeffPolynomialAtEveryPrime s n N f k j).coeff I ∈ thetaBaseFieldAtEveryPrime s := by
  classical
  unfold planeCoeffPolynomialAtEveryPrime
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  refine sum_mem fun i _ => ?_
  rw [CompatibilityTheory.MvPolynomial.coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [CompatibilityTheory.MvPolynomial.coeff_monomial]
  split_ifs
  · exact mul_mem (hf i d) (scalarPowerConstant_mem_thetaBaseField_atEveryPrime s n d)
  · exact zero_mem _

theorem coeff_planeCoeffPolynomial_tail_atEveryPrime (N : ℕ) (f : ℕ → s.S.PS) {i0 : ℕ} (hi0 : i0 < N) (d0 : Fin s.S.g →₀ ℕ) :
    (planeCoeffPolynomialAtEveryPrime s n N f (d0 0) (i0 + ∑ l : Fin s.S.e, d0 l.succ)).coeff (Finsupp.tail d0) =
      MvPowerSeries.coeff d0 (f i0) * scalarPowerConstantAtEveryPrime s n d0 := by
  classical
  have hd : ∀ d : Fin s.S.g →₀ ℕ, d 0 = d0 0 → Finsupp.tail d = Finsupp.tail d0 → d = d0 := by
    intro d h0 h1
    ext t
    refine Fin.cases h0 (fun l => ?_) t
    exact congrArg (fun m => m l) h1
  unfold planeCoeffPolynomialAtEveryPrime
  rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single i0]
  · rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single d0]
    · rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl]
    · intro d hdm hne
      rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg fun h => hne (hd d (Finset.mem_filter.1 hdm).2 h)]
    · intro h
      exfalso
      apply h
      rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
      exact ⟨⟨by rw [Fin.sum_univ_succ, Nat.add_sub_cancel_left], Finset.subset_univ _⟩, rfl⟩
  · intro i hi hne
    rw [CompatibilityTheory.MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun d hdm => ?_
    rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg]
    intro h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hdm
    obtain rfl := hd d h2 h
    have h3 := (Finset.mem_finsuppAntidiag.1 h1).1
    rw [Fin.sum_univ_succ] at h3
    have h4 := (Finset.mem_filter.1 hi).2
    omega
  · intro h
    exfalso
    apply h
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.2 hi0, Nat.le_add_right _ _⟩

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.ConstantClassPlane.Norm

end
