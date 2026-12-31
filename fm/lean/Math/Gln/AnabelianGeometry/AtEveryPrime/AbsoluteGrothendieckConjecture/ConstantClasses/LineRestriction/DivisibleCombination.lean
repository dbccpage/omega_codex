import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.DivisibleCombination
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.LevelRings.Basic

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}

theorem low_order_coeffs_of_combination_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])} {w : IteratedPowerSeries D.K} {f : (Fin h → ℤ_[p]) → IteratedPowerSeries D.K}
    (hf : D.IsLevelDecomposition₂ n D.F w Ξ f) : co w 0 0 = ∑ ξ ∈ Ξ, co (f ξ) 0 0 ∧
      co w 1 0 = ∑ ξ ∈ Ξ, (co (f ξ) 1 0 + D.β ξ * co (f ξ) 0 0) ∧
      co w 0 1 = ∑ ξ ∈ Ξ, (co (f ξ) 0 1 + D.γ ξ * co (f ξ) 0 0) := by
  rw [hf.1]
  simp [planeCoeff_finset_sum, coeff_mul_zero_zero, coeff_mul_one_zero, coeff_mul_zero_one, co_ex]

theorem combination_low_coeff_eq_sum_components_atEveryPrime (D : PBAtEveryPrime p h) {n : ℕ} {Ξ : Finset (Fin h → ℤ_[p])}
    (hI : ∀ f g, Rep D.β (D.r n) f Ξ g → (∃ f', IsHolomorphicOverRadius D.β (D.r n) f' ∧ f = PowerSeries.X * f') →
      ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) = 0)
    {e : Fin m → IteratedPowerSeries D.K} {f : Fin m → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K} (hf : ∀ k, D.IsLevelDecomposition₂ n D.F (e k) Ξ (f k))
    (la : Fin m → D.K)
    (hv : ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ ∑ k, PowerSeries.C (la k) * restrictYZero (e k) = PowerSeries.X * v') :
    ∑ k, la k * co (e k) 0 0 = 0 ∧ ∑ k, la k * co (e k) 1 0 = ∑ ξ ∈ Ξ, ∑ k, la k * co (f k ξ) 1 0 ∧
      ∑ k, la k * co (e k) 0 1 = ∑ ξ ∈ Ξ, ∑ k, la k * co (f k ξ) 0 1 := by
  have hr := D.r_pos n
  have h0 : ∀ ξ ∈ Ξ, ∑ k, la k * co (f k ξ) 0 0 = 0 := fun ξ hξ => by
    have h1 := hI _ (fun a => ∑ k, PowerSeries.C (la k) * restrictYZero (f k a)) ⟨?_, fun a ha => ?_⟩ hv ξ hξ
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sum] at h1
      simpa only [PowerSeries.coeff_C_mul, coeff_restrictYZero] using h1
    · simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(hf k).1, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, restrictYZero_planeExp]
      ring
    · have h4 : (∑ k, PowerSeries.C (la k) * restrictYZero (f k a)) ∈ TT D.K (D.r n) := by
        refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ (mem_tateAlgebra_of_convergent hr ?_)
          (mem_tateAlgebra_of_convergent hr (converges_restrictYZero_of_twoVarTate hr (D.ρ_pos n) ((hf k).2 a ha).1))
        have h2 := converges_restrictYZero_of_twoVarTate hr (D.ρ_pos n) (twoVarTate_planeConst_and_gaussNorm hr (D.ρ_pos n) (la k)).1
        simpa [restrictYZero, kC] using h2
      rw [mem_TT, abs_of_pos hr] at h4
      exact h4
  have h3 : ∀ (b : (Fin h → ℤ_[p]) → D.K) (x : Fin m → (Fin h → ℤ_[p]) → D.K),
      ∑ k, la k * ∑ ξ ∈ Ξ, (x k ξ + b ξ * co (f k ξ) 0 0) = ∑ ξ ∈ Ξ, ∑ k, la k * x k ξ := fun b x => by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ hξ => ?_
    rw [← add_zero (∑ k, la k * x k ξ), ← mul_zero (b ξ), ← h0 ξ hξ, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [fun k => (low_order_coeffs_of_combination_atEveryPrime D (hf k)).1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero h0
  · simp only [fun k => (low_order_coeffs_of_combination_atEveryPrime D (hf k)).2.1]
    exact h3 _ _
  · simp only [fun k => (low_order_coeffs_of_combination_atEveryPrime D (hf k)).2.2]
    exact h3 _ _

end

end AbsoluteGrothendieck.ConstantClassPlane.Line
