import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.Coefficients
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal)
  {g : ℕ} (r : ℝ) [hr : Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]

theorem finsupp_exponent_sum_add {n : ℕ} (p q : Fin n →₀ ℕ) :
    ((p + q).sum fun _ k => k) = (p.sum fun _ k => k) + (q.sum fun _ k => k) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

def tatePowerBounded : Subring (polyradiusTateAlgebra C' g (fun _ : Fin g => r)) where
  carrier := {f | ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) f‖ ≤ 1}
  mul_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, map_mul, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, map_add] at *
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' := by
    intro x hx
    simp only [Set.mem_setOf_eq, map_neg, norm_neg] at *
    exact hx

theorem tatePowerBounded_gauss {f : polyradiusTateAlgebra C' g (fun _ : Fin g => r)} (hf : f ∈ tatePowerBounded r) :
    polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C') ≤ 1 := by
  have : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) f‖ ≤ 1 := hf
  rwa [norm_algebraMap_tateGaussField_eq_gaussNorm] at this

variable (a : C') (ha : ‖a‖ = r) [Fact ((ε : ℝ) < 1)] (hε : 0 < ε)
include ha

def tateReductionHom : tatePowerBounded (C' := C') (g := g) r →+* MvPolynomial (Fin g) (unitBallModSmall C' ε) where
  toFun f := tateReductionPoly ε r a hε f.1
  map_one' := by
    ext J
    rw [tateReductionPoly_coeff ε r a ha hε, rescaledCoeffClass_eq, CompatibilityTheory.MvPolynomial.coeff_one]
    change residueClassModSmall ε (coeff J (1 : MvPowerSeries (Fin g) C') * _) = _
    rw [coeff_one]
    split_ifs with h1 h2 h2
    · subst h1; simp [residueClassModSmall_one]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [zero_mul, residueClassModSmall_zero]
  map_mul' f h := by
    ext J
    rw [tateReductionPoly_coeff ε r a ha hε, CompatibilityTheory.MvPolynomial.coeff_mul, rescaledCoeffClass_eq]
    change residueClassModSmall ε (coeff J ((f : MvPowerSeries (Fin g) C') * (h : MvPowerSeries (Fin g) C')) * _) = _
    rw [coeff_mul, Finset.sum_mul]
    have hf := norm_coeff_mul_pow_sum_le_one r a ha f.1 (tatePowerBounded_gauss r f.2)
    have hh := norm_coeff_mul_pow_sum_le_one r a ha h.1 (tatePowerBounded_gauss r h.2)
    have hsplit : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal J,
        coeff p.1 (f : MvPowerSeries (Fin g) C') * coeff p.2 (h : MvPowerSeries (Fin g) C') *
          a ^ (J.sum fun _ k => k) =
        (coeff p.1 (f : MvPowerSeries (Fin g) C') * a ^ (p.1.sum fun _ k => k)) *
          (coeff p.2 (h : MvPowerSeries (Fin g) C') * a ^ (p.2.sum fun _ k => k)) := by
      intro p hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [← hp, finsupp_exponent_sum_add, pow_add]
      ring
    rw [Finset.sum_congr rfl hsplit, residueClassModSmall_sum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [residueClassModSmall_mul ε (hf p.1) (hh p.2), tateReductionPoly_coeff ε r a ha hε, tateReductionPoly_coeff ε r a ha hε]
      rfl
    · intro p _
      rw [norm_mul]
      exact mul_le_one₀ (hf p.1) (norm_nonneg _) (hh p.2)
  map_zero' := by
    ext J
    rw [tateReductionPoly_coeff ε r a ha hε, rescaledCoeffClass_eq, CompatibilityTheory.MvPolynomial.coeff_zero]
    change residueClassModSmall ε (coeff J (0 : MvPowerSeries (Fin g) C') * _) = _
    rw [map_zero, zero_mul, residueClassModSmall_zero]
  map_add' f h := by
    ext J
    rw [tateReductionPoly_coeff ε r a ha hε, CompatibilityTheory.MvPolynomial.coeff_add, tateReductionPoly_coeff ε r a ha hε, tateReductionPoly_coeff ε r a ha hε, rescaledCoeffClass_eq,
      rescaledCoeffClass_eq, rescaledCoeffClass_eq]
    change residueClassModSmall ε (coeff J ((f : MvPowerSeries (Fin g) C') + (h : MvPowerSeries (Fin g) C')) * _) = _
    rw [map_add, add_mul]
    exact residueClassModSmall_add ε (norm_coeff_mul_pow_sum_le_one r a ha f.1 (tatePowerBounded_gauss r f.2) J)
      (norm_coeff_mul_pow_sum_le_one r a ha h.1 (tatePowerBounded_gauss r h.2) J)

theorem tateReductionHom_coeff (f : tatePowerBounded (C' := C') (g := g) r) (J : Fin g →₀ ℕ) :
    (tateReductionHom ε r a ha hε f).coeff J = rescaledCoeffClass ε a (f.1 : MvPowerSeries (Fin g) C') J :=
  tateReductionPoly_coeff ε r a ha hε f.1 J

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
