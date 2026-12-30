import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.TeichmullerExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.ArtinHasse.LowDegreeIntegrality

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open PowerSeries AbsoluteGrothendieck.GaussFields.H1

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_coeff_lg_prime_pow_mul_le {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    (hp : ‖(p : K)‖ = (p : ℝ)⁻¹) (c : ℕ → K) (hc : ∀ n, ‖c n‖ ≤ 1) (m : ℕ) :
    ∀ j ≤ m, ‖coeff j (lg p fun n : ℕ => (p : K) ^ (m + 2) * c n)‖ ≤ ((p : ℝ)⁻¹) ^ 2 := by
  have hb0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hb1 : (p : ℝ)⁻¹ ≤ 1 := inv_prime_cast_lt_one.le
  intro j hj
  by_cases h : ∃ k, j = p ^ k
  · obtain ⟨k, rfl⟩ := h
    have hk : k < p ^ k := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    rw [coeff_p_pow_pTypicalLog, norm_div, norm_mul, norm_pow, norm_pow, hp]
    have e : ((p : ℝ)⁻¹) ^ (m + 2) = ((p : ℝ)⁻¹) ^ k * ((p : ℝ)⁻¹) ^ (m + 2 - k) := by
      rw [← pow_add]; congr 1; omega
    have h2 : ((p : ℝ)⁻¹) ^ (m + 2 - k) ≤ ((p : ℝ)⁻¹) ^ 2 :=
      pow_le_pow_of_le_one hb0.le hb1 (by omega)
    rw [e, div_le_iff₀ (pow_pos hb0 k)]
    calc ((p : ℝ)⁻¹) ^ k * ((p : ℝ)⁻¹) ^ (m + 2 - k) * ‖c k‖
        ≤ ((p : ℝ)⁻¹) ^ k * ((p : ℝ)⁻¹) ^ 2 * 1 := by
          apply mul_le_mul _ (hc k) (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ k := by ring
  · push Not at h
    rw [coeff_pTypicalLog_eq_zero_of_ne_p_pow _ h, norm_zero]
    positivity

variable (p) in
theorem artinHasseCurveStep_of_wittExponential : ArtinHasseCurveStep p := by
  intro hAH K _ _ _ _ _ E _ _ _ _ _ T x m
  have hp := T.norm_p
  obtain ⟨y, x', hx⟩ := exists_eq_sum_teichmuller_add_prime_pow_mul (p := p) (E := E) (m + 2) x
  have hseq : (fun n : ℕ => T.thetaFrobeniusIterate n x) = fun n : ℕ =>
      (∑ i ∈ Finset.range (m + 2), (p : K) ^ i * T.sharp (y i : E) ^ (p ^ n)) +
        (p : K) ^ (m + 2) * T.thetaFrobeniusIterate n x' := by
    funext n
    rw [← thetaFrobeniusIterHom_apply, hx, map_add, map_sum, map_mul, map_pow, map_natCast, thetaFrobeniusIterHom_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_natCast, thetaFrobeniusIterHom_apply, tilt_thetaN_teichmuller]
  have hc0 : ∀ c : ℕ → K, constantCoeff (lg p c) = 0 := constantCoeff_pTypicalLog
  rw [hseq, pTypicalLog_add, pTypicalLog_sum]
  rw [ex1_add (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hc0 _) (hc0 _),
    ex1_sum _ _ (fun i _ => hc0 _)]
  refine norm_coeff_mul_le_one_of_le_degree (m := m) (norm_coeff_prod_le_one_of_le_degree _ _ fun i _ j _ => teich_int hAH hp ?_ i j)
    (norm_coeff_ex1_le_one_of_le_inv_sq hp (hc0 _) (norm_coeff_lg_prime_pow_mul_le hp _ (fun n => norm_tilt_thetaN_le_one T n x') m)) m le_rfl
  rw [T.sharp_norm]
  exact (y i).2

end

end AbsoluteGrothendieck.TiltCurvesLeaf
