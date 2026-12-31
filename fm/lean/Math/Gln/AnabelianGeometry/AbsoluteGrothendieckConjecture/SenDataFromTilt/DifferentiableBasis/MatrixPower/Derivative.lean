import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.MatrixPower.Matrices

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem choose_id (a : ℤ_[p]) (k : ℕ) :
    ((k + 1 : ℕ) : ℤ_[p]) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  have hc1 : Continuous fun a : ℤ_[p] => ((k + 1 : ℕ) : ℤ_[p]) * Ring.choose a (k + 1) :=
    continuous_const.mul (PadicInt.continuous_choose (k + 1))
  have hc2 : Continuous fun a : ℤ_[p] => a * Ring.choose (a - 1) k :=
    continuous_id.mul ((PadicInt.continuous_choose k).comp (continuous_id.sub continuous_const))
  have h := PadicInt.denseRange_natCast.equalizer hc1 hc2 (by
    funext n
    simp only [Function.comp_apply]
    rcases n with _ | m
    · rw [Nat.cast_zero, zero_mul, Ring.choose_zero_succ, mul_zero]
    · have e : ((m + 1 : ℕ) : ℤ_[p]) - 1 = (m : ℤ_[p]) := by push_cast; ring
      rw [e, Ring.choose_natCast, Ring.choose_natCast]
      have := Nat.add_one_mul_choose_eq m k
      have h' : (((m + 1) * m.choose k : ℕ) : ℤ_[p]) = (((m + 1).choose (k + 1) * (k + 1) : ℕ) : ℤ_[p]) := by
        rw [this]
      push_cast at h' ⊢
      linear_combination -h')
  exact congrFun h a

variable {J : Type} [Nonempty J]

def logSeriesCoeff (k : ℕ) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] ((Ring.choose (-1 : ℤ_[p]) k : ℤ_[p]) : ℚ_[p]) / ((k + 1 : ℕ) : ℂ_[p])

def matrixLogSeries (T : nullColMatrix ℂ_[p] J) : nullColMatrix ℂ_[p] J :=
  ∑' k : ℕ, nullColScalarMatrix (logSeriesCoeff (p := p) k) * T ^ (k + 1)

theorem alg_le_one (x : ℤ_[p]) : ‖algebraMap ℚ_[p] ℂ_[p] (x : ℚ_[p])‖ ≤ 1 := by
  rw [padicComplex_norm_algebraMap, PadicInt.padic_norm_e_of_padicInt]; exact PadicInt.norm_le_one x

theorem norm_div_natCast_succ_le (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) (k : ℕ) :
    ‖x / ((k + 1 : ℕ) : ℂ_[p])‖ ≤ (k : ℝ) + 1 := by
  rw [norm_div]
  have h1 := natCast_ge_inv (p := p) (k + 1) (by omega)
  have hpos : 0 < ‖((k + 1 : ℕ) : ℂ_[p])‖ := lt_of_lt_of_le (by positivity) h1
  rw [div_le_iff₀ hpos]
  calc ‖x‖ ≤ 1 := hx
    _ = ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; field_simp
    _ ≤ ((k : ℝ) + 1) * ‖((k + 1 : ℕ) : ℂ_[p])‖ := by gcongr

theorem summable_succ_mul_pow_succ {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * r ^ (k + 1)) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
  have := (summable_nat_add_iff 1).mpr hs
  refine this.congr (fun k => ?_)
  push_cast; ring

theorem matrixLogSeries_norm (T : nullColMatrix ℂ_[p] J) (hT : ‖T‖ ≤ (p : ℝ)⁻¹) :
    ‖matrixLogSeries T‖ ≤ ‖T‖ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  unfold matrixLogSeries
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun k => ?_)
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (norm_nullColScalarMatrix_le_norm _) (norm_pow_le _ _) (norm_nonneg _) (norm_nonneg _)).trans ?_
  have hlam : ‖logSeriesCoeff (p := p) k‖ ≤ ‖((k + 1 : ℕ) : ℂ_[p])‖⁻¹ := by
    unfold logSeriesCoeff
    rw [norm_div, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) (alg_le_one _)
  have hk := natCast_ge_pow (p := p) (k + 1) (by omega)
  have hpos : 0 < ‖((k + 1 : ℕ) : ℂ_[p])‖ := lt_of_lt_of_le (by positivity) hk
  have hTk : ‖T‖ ^ k ≤ ‖((k + 1 : ℕ) : ℂ_[p])‖ := by
    refine le_trans ?_ hk
    calc ‖T‖ ^ k ≤ ((p : ℝ)⁻¹) ^ k := pow_le_pow_left₀ (norm_nonneg _) hT k
      _ = (p : ℝ) ^ (-(((k + 1 : ℕ) : ℤ) - 1)) := by
          rw [inv_pow, ← zpow_natCast, ← zpow_neg]; push_cast; ring_nf
  calc ‖logSeriesCoeff (p := p) k‖ * ‖T‖ ^ (k + 1)
      ≤ ‖((k + 1 : ℕ) : ℂ_[p])‖⁻¹ * (‖T‖ ^ k * ‖T‖) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right hlam (by positivity)
    _ = (‖T‖ ^ k * ‖((k + 1 : ℕ) : ℂ_[p])‖⁻¹) * ‖T‖ := by ring
    _ ≤ 1 * ‖T‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [mul_inv_le_iff₀ hpos, one_mul]; exact hTk
    _ = ‖T‖ := one_mul _

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
