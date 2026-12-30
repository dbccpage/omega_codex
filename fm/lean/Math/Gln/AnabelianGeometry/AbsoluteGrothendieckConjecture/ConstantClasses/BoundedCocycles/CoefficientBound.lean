import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.BoundedCocycles.CoefficientCocycle

namespace AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
open PowerSeries
noncomputable section

variable {K Γ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [Group Γ]
  [MulSemiringAction Γ K] {m : ℕ}

theorem norm_nextCoeffCocycle_le {k : ℕ} (hk : 1 ≤ k) (c : Γ → Matrix (Fin m) (Fin m) (PowerSeries K)) (A M ρ : ℝ)
    (hA : 1 ≤ A) (hM : 1 ≤ M) (hρ : 0 < ρ) (hiso : ∀ (σ : Γ) (a : K), ‖σ • a‖ = ‖a‖)
    (hcb : ∀ σ i k j, ‖coeff j (c σ i k)‖ * ρ ^ j ≤ M) (g : Matrix (Fin m) (Fin m) (PowerSeries K))
    (hgb : ∀ i l j, ‖coeff j (g i l)‖ * ρ ^ j ≤ (A * M) ^ j) (hgk : ∀ i l, coeff k (g i l) = 0)
    (σ : Γ) (i l : Fin m) : ‖ccB c g k σ i l‖ ≤ M * (A * M) ^ (k - 1) / ρ ^ k := by
  have hAM : 1 ≤ A * M := by nlinarith
  have hC : 0 ≤ M * (A * M) ^ (k - 1) / ρ ^ k := by positivity
  have e : ccB c g k σ i l = ∑ r, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal k,
      coeff q.1 (c σ i r) * σ • coeff q.2 (g r l) := by
    simp only [ccB, ccS, Matrix.map_apply, Matrix.mul_apply, map_sum, PowerSeries.coeff_mul,
      PowerSeries.coeff_map, MulSemiringAction.toRingHom_apply]
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun r _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [norm_mul, hiso]
  by_cases h2 : q.2 = k
  · rw [h2, hgk, norm_zero, mul_zero]; exact hC
  · have h2' : q.2 ≤ k - 1 := by omega
    rw [le_div_iff₀ (by positivity)]
    have e2 : ρ ^ k = ρ ^ q.1 * ρ ^ q.2 := by rw [← pow_add, hq]
    have h3 := hcb σ i r q.1
    have h4 := hgb r l q.2
    have h5 : (A * M) ^ q.2 ≤ (A * M) ^ (k - 1) := pow_le_pow_right₀ hAM h2'
    calc ‖coeff q.1 (c σ i r)‖ * ‖coeff q.2 (g r l)‖ * ρ ^ k
        = (‖coeff q.1 (c σ i r)‖ * ρ ^ q.1) * (‖coeff q.2 (g r l)‖ * ρ ^ q.2) := by rw [e2]; ring
      _ ≤ M * (A * M) ^ q.2 := by
        apply mul_le_mul h3 h4 (by positivity) (by linarith)
      _ ≤ M * (A * M) ^ (k - 1) := by
        apply mul_le_mul_of_nonneg_left h5 (by linarith)

end
end AbsoluteGrothendieck.ConstantClassPlane.BoundedCocycles
