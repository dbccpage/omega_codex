import Mathlib
import Gln.AnabelianGeometry.Foundations.Analysis.PadicLogarithm.SeriesExpansion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem add_two_le_pow_two_mul_add_one {l : ℕ} (hl2 : 2 ≤ l) (k : ℕ) : k + 2 ≤ l ^ (2 * k + 1) := by
  induction k with
  | zero => simpa using hl2
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add]
    have : 4 ≤ l ^ 2 := by nlinarith
    nlinarith

section LtL_N3_Esec
variable {K : Type} [NormedCommRing K] [IsUltrametricDist K]

omit [IsUltrametricDist K] in
theorem norm_pow_le_of_norm_one_le₂ (h1 : ‖(1:K)‖ ≤ 1) (x : K) (i : ℕ) : ‖x ^ i‖ ≤ ‖x‖ ^ i := by
  induction i with
  | zero => simpa using h1
  | succ i ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

theorem norm_pow_succ_sub_pow_succ_le₂ (h1 : ‖(1:K)‖ ≤ 1) (x y : K) (ρ : ℝ) (hρ : 0 ≤ ρ) (hx : ‖x‖ ≤ ρ) (hy : ‖y‖ ≤ ρ) (k : ℕ) :
    ‖x ^ (k + 1) - y ^ (k + 1)‖ ≤ ‖x - y‖ * ρ ^ k := by
  rw [← geom_sum₂_mul x y (k + 1)]
  refine (norm_mul_le _ _).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hρ k) (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  refine (norm_mul_le _ _).trans ?_
  have e : k = i + (k + 1 - 1 - i) := by omega
  calc ‖x ^ i‖ * ‖y ^ (k + 1 - 1 - i)‖ ≤ ρ ^ i * ρ ^ (k + 1 - 1 - i) := by
        apply mul_le_mul ((norm_pow_le_of_norm_one_le₂ h1 x i).trans (pow_le_pow_left₀ (norm_nonneg _) hx i))
          ((norm_pow_le_of_norm_one_le₂ h1 y _).trans (pow_le_pow_left₀ (norm_nonneg _) hy _)) (norm_nonneg _) (pow_nonneg hρ _)
    _ = ρ ^ k := by rw [← pow_add, ← e]

omit [IsUltrametricDist K] in
theorem padicLogarithm_one (l : ℕ) : lo l (1 : K) = 0 := by
  have : Tendsto (fun n : ℕ => Ring.inverse (l : K) ^ n * ((1 : K) ^ l ^ n - 1)) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : K)) atTop (nhds 0))
  unfold lo; exact this.limUnder_eq

variable {l : ℕ} (hp : l.Prime) (hl : ∀ x : K, ‖(l : K) * x‖ = ‖x‖ / l)
include hp hl

theorem lipschitz_norm_padicLogarithm_sub_id_sub_le [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (x y : K)
    (hx : ‖x‖ ≤ ((l : ℝ) ^ 2)⁻¹) (hy : ‖y‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    ‖(lo l (1 + x) - x) - (lo l (1 + y) - y)‖ ≤ ‖x - y‖ / l := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  have hl0 : (0:ℝ) < l := by linarith
  set ρ : ℝ := ((l : ℝ) ^ 2)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ]; exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have sx := hasSum_padicLogarithm_alternating hp hl h1 hI (1 + x) (by simpa using hx.trans_lt hρ1)
  have sy := hasSum_padicLogarithm_alternating hp hl h1 hI (1 + y) (by simpa using hy.trans_lt hρ1)
  simp only [add_sub_cancel_left] at sx sy
  have sd := (hasSum_nat_add_iff' 1).2 (sx.sub sy)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, zero_add, pow_one, Nat.cast_one, Ring.inverse_one] at sd
  have hb : ∀ k : ℕ, ‖(-1 : K) ^ (k + 1) * (Ring.inverse ((k + 1 + 1 : ℕ) : K) * x ^ (k + 1 + 1)) -
      (-1 : K) ^ (k + 1) * (Ring.inverse ((k + 1 + 1 : ℕ) : K) * y ^ (k + 1 + 1))‖ ≤ ‖x - y‖ / l := by
    intro k
    have e : (-1 : K) ^ (k + 1) * (Ring.inverse ((k + 1 + 1 : ℕ) : K) * x ^ (k + 1 + 1)) -
      (-1 : K) ^ (k + 1) * (Ring.inverse ((k + 1 + 1 : ℕ) : K) * y ^ (k + 1 + 1))
        = ((((-1 : ℤ) ^ (k + 1) : ℤ)) : K) * (Ring.inverse ((k + 1 + 1 : ℕ) : K) * (x ^ (k + 1 + 1) - y ^ (k + 1 + 1))) := by
      push_cast; ring
    rw [e]
    refine (norm_intCast_mul_le _ _).trans (((isUnit_natCast_and_norm_inverse_mul_le hp hl h1 hI (k + 1 + 1) (by omega)).2 _).trans ?_)
    have hg := norm_pow_succ_sub_pow_succ_le₂ h1 x y ρ hρ0 hx hy (k + 1)
    have hn : ((k + 2 : ℕ) : ℝ) ≤ (l : ℝ) ^ (2 * k + 1) := by exact_mod_cast add_two_le_pow_two_mul_add_one hp.two_le k
    have key : ((k + 1 + 1 : ℕ) : ℝ) * ρ ^ (k + 1) ≤ 1 / l := by
      rw [hρ, inv_pow, ← pow_mul]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ]
      have hpos : (0:ℝ) < (l : ℝ) ^ (2 * k + 1) := by positivity
      rw [show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring]
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hl0]
      nlinarith
    calc ((k + 1 + 1 : ℕ) : ℝ) * ‖x ^ (k + 1 + 1) - y ^ (k + 1 + 1)‖ ≤ ((k + 1 + 1 : ℕ) : ℝ) * (‖x - y‖ * ρ ^ (k + 1)) := by gcongr
      _ = ‖x - y‖ * (((k + 1 + 1 : ℕ) : ℝ) * ρ ^ (k + 1)) := by ring
      _ ≤ ‖x - y‖ * (1 / l) := by gcongr
      _ = ‖x - y‖ / l := by ring
  have := IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) hb
  rw [sd.tsum_eq] at this
  have e2 : lo l (1 + x) - x - (lo l (1 + y) - y) = lo l (1 + x) - lo l (1 + y) - (x - y) := by ring
  rw [e2]; exact this
theorem existsUnique_padicLogarithm_eq [CompleteSpace K] (h1 : ‖(1:K)‖ ≤ 1) (hI : IsUnit (l : K)) (z : K) (hz : ‖z‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    ∃! u : K, ‖u - 1‖ ≤ ‖z‖ ∧ lo l u = z := by
  have hl1 : (1:ℝ) < l := by exact_mod_cast hp.one_lt
  set φ : K → K := fun x => lo l (1 + x) - x with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ, padicLogarithm_one]
  have hlip : ∀ x y : K, ‖x‖ ≤ ‖z‖ → ‖y‖ ≤ ‖z‖ → ‖φ x - φ y‖ ≤ ‖x - y‖ / l :=
    fun x y hx hy => lipschitz_norm_padicLogarithm_sub_id_sub_le hp hl h1 hI x y (hx.trans hz) (hy.trans hz)
  have hmem : ∀ x : Metric.closedBall (0 : K) ‖z‖, z - φ x ∈ Metric.closedBall (0 : K) ‖z‖ := by
    intro x
    have hx : ‖(x : K)‖ ≤ ‖z‖ := mem_closedBall_zero_iff.1 x.2
    have h2 := hlip x 0 hx (by simp)
    rw [hφ0, sub_zero, sub_zero] at h2
    rw [Metric.mem_closedBall, dist_zero_right]
    have h3 := IsUltrametricDist.norm_add_le_max z (-(φ x))
    rw [norm_neg, ← sub_eq_add_neg] at h3
    exact h3.trans (max_le le_rfl (h2.trans ((div_le_self (norm_nonneg _) hl1.le).trans hx)))
  let T : Metric.closedBall (0 : K) ‖z‖ → Metric.closedBall (0 : K) ‖z‖ := fun x => ⟨z - φ x, hmem x⟩
  have : CompleteSpace (Metric.closedBall (0 : K) ‖z‖) := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : K) ‖z‖) := ⟨⟨0, by simp⟩⟩
  have hK : ((l : NNReal)⁻¹) < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hT : ContractingWith ((l : NNReal)⁻¹) T := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx : ‖(x : K)‖ ≤ ‖z‖ := mem_closedBall_zero_iff.1 x.2
    have hy : ‖(y : K)‖ ≤ ‖z‖ := mem_closedBall_zero_iff.1 y.2
    have h4 := hlip y x hy hx
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    show ‖(z - φ x) - (z - φ y)‖ ≤ _
    rw [show z - φ x - (z - φ y) = φ y - φ x by ring, norm_sub_rev (y : K)] at *
    push_cast
    rw [norm_sub_rev (x : K)] at h4
    calc ‖φ y - φ x‖ ≤ ‖(y : K) - x‖ / l := h4
      _ = (l : ℝ)⁻¹ * ‖(x : K) - y‖ := by rw [norm_sub_rev]; ring
  set x0 := ContractingWith.fixedPoint T hT with hx0
  have hfix : z - φ x0 = x0 := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt (f := T) hT)
  have hx0n : ‖(x0 : K)‖ ≤ ‖z‖ := mem_closedBall_zero_iff.1 x0.2
  refine ⟨1 + x0, ⟨by simpa using hx0n, ?_⟩, fun u hu => ?_⟩
  · have : φ x0 = z - x0 := by linear_combination -hfix
    simp only [hφ] at this
    linear_combination this
  · obtain ⟨hu1, hu2⟩ := hu
    have hy : u - 1 ∈ Metric.closedBall (0 : K) ‖z‖ := by simpa using hu1
    have hfy : Function.IsFixedPt T ⟨u - 1, hy⟩ := by
      apply Subtype.ext
      show z - φ (u - 1) = u - 1
      simp only [hφ, add_sub_cancel, hu2]; ring
    have := congrArg Subtype.val (ContractingWith.fixedPoint_unique (f := T) hT hfy)
    simp only at this
    rw [← hx0] at this
    linear_combination this
end LtL_N3_Esec
end PadicSections.G.LocalCurveModels
