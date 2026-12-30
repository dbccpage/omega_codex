import Mathlib

open Matrix Finset

namespace PadicSections
namespace Y

section EigenvalueAveragingSum
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sum_range_succ_shift_of_periodic {M : Type} [AddCommGroup M] (f : ℕ → M) (n : ℕ) (h : f n = f 0) :
    ∑ t ∈ range n, f (t + 1) = ∑ t ∈ range n, f t := by
  have h1 := Finset.sum_range_succ f n
  have h2 := Finset.sum_range_succ' f n
  rw [h] at h1
  exact add_right_cancel (h2.symm.trans h1)

noncomputable def ScaledEigenProjection (D : Matrix ι ι K) (μ : K) (n e : ℕ) (v : ι → K) : ι → K :=
  ∑ t ∈ range n, μ ^ (e * t) • (D ^ t *ᵥ v)

theorem scaledEigenProjection_eig (D : Matrix ι ι K) (μ : K) (n e : ℕ) (v : ι → K)
    (hD : D ^ n = 1) (hμ : μ ^ n = 1) :
    μ ^ e • (D *ᵥ ScaledEigenProjection D μ n e v) = ScaledEigenProjection D μ n e v := by
  unfold ScaledEigenProjection
  rw [Matrix.mulVec_sum, Finset.smul_sum]
  have hstep : ∀ t, μ ^ e • (D *ᵥ (μ ^ (e * t) • (D ^ t *ᵥ v))) =
      μ ^ (e * (t + 1)) • (D ^ (t + 1) *ᵥ v) := by
    intro t
    rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ']
    congr 1
    ring
  simp_rw [hstep]
  refine sum_range_succ_shift_of_periodic (fun t => μ ^ (e * t) • (D ^ t *ᵥ v)) n ?_
  simp only [hD, mul_zero, pow_zero, Matrix.one_mulVec, one_smul]
  rw [mul_comm e n, pow_mul, hμ, one_pow, one_smul]

theorem pow_mulVec_eq_pow_smul_of_eigenvector (D : Matrix ι ι K) (l : K) (S : ι → K) (h : D *ᵥ S = l • S) (k : ℕ) :
    D ^ k *ᵥ S = l ^ k • S := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, ← pow_succ]

theorem scaledEigenProjection_sum (D : Matrix ι ι K) (μ : K) (n : ℕ) (hμ : IsPrimitiveRoot μ n)
    (v : ι → K) (hn : 0 < n) :
    ∑ e ∈ range n, ScaledEigenProjection D μ n e v = (n : K) • v := by
  unfold ScaledEigenProjection
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro t ht ht0
    have hlt : t < n := Finset.mem_range.mp ht
    have hx : μ ^ t ≠ 1 := hμ.pow_ne_one_of_pos_of_lt ht0 hlt
    have hg : ∑ e ∈ range n, μ ^ (e * t) = 0 := by
      have h1 := geom_sum_mul (μ ^ t) n
      have h0 : (μ ^ t) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow]
      rw [h0, sub_self] at h1
      have h3 := (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hx)
      simp_rw [mul_comm _ t, pow_mul]
      exact h3
    rw [hg, zero_smul]
  · intro h; exact absurd (Finset.mem_range.mpr hn) h

theorem scaledEigenProjection_comm (D : Matrix ι ι K) (μ : K) (n e : ℕ) (v : ι → K) (s : Finset ℕ)
    (k : ℕ → ℕ) :
    ∑ i ∈ s, D ^ k i *ᵥ ScaledEigenProjection D μ n e v =
      ScaledEigenProjection D μ n e (∑ i ∈ s, D ^ k i *ᵥ v) := by
  unfold ScaledEigenProjection
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_add, add_comm]

theorem scaledEigenProjection_zero [CharZero K] (D : Matrix ι ι K) (ζ : K) (q m e : ℕ) (v : ι → K)
    (hD : D ^ (q ^ m) = 1) (hζ : IsPrimitiveRoot ζ (q ^ m)) (hq : q ≠ 0) (hm : 1 ≤ m)
    (hqe : q ∣ e) (hv : ∑ i ∈ range q, D ^ (i * q ^ (m - 1)) *ᵥ v = 0) :
    ScaledEigenProjection D ζ⁻¹ (q ^ m) e v = 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hq)
  have hμ : (ζ⁻¹) ^ (q ^ m) = 1 := by rw [inv_pow, hζ.pow_eq_one, inv_one]
  have he : D *ᵥ ScaledEigenProjection D ζ⁻¹ (q ^ m) e v = ζ ^ e • ScaledEigenProjection D ζ⁻¹ (q ^ m) e v := by
    have h := scaledEigenProjection_eig D ζ⁻¹ (q ^ m) e v hD hμ
    calc D *ᵥ ScaledEigenProjection D ζ⁻¹ (q ^ m) e v
        = ζ ^ e • (ζ⁻¹ ^ e • (D *ᵥ ScaledEigenProjection D ζ⁻¹ (q ^ m) e v)) := by
          rw [smul_smul, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hz), one_smul]
      _ = ζ ^ e • ScaledEigenProjection D ζ⁻¹ (q ^ m) e v := by rw [h]
  have h1 := scaledEigenProjection_comm D ζ⁻¹ (q ^ m) e v (range q) (fun i => i * q ^ (m - 1))
  rw [hv] at h1
  have h0 : ScaledEigenProjection D ζ⁻¹ (q ^ m) e (0 : ι → K) = 0 := by simp [ScaledEigenProjection]
  rw [h0] at h1
  simp only [pow_mulVec_eq_pow_smul_of_eigenvector D _ _ he] at h1
  have hone : ∀ i, (ζ ^ e) ^ (i * q ^ (m - 1)) = 1 := by
    intro i
    obtain ⟨c, rfl⟩ := hqe
    have hqm : q ^ m = q * q ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    have : q * c * (i * q ^ (m - 1)) = q ^ m * (c * i) := by rw [hqm]; ring
    rw [← pow_mul, this, pow_mul, hζ.pow_eq_one, one_pow]
  simp only [hone, one_smul, Finset.sum_const, Finset.card_range] at h1
  have hqK : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [← Nat.cast_smul_eq_nsmul K] at h1
  exact (smul_eq_zero.mp h1).resolve_left hqK

end EigenvalueAveragingSum

end Y
end PadicSections
