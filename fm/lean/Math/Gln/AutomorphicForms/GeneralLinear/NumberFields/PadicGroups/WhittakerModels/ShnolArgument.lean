import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection.TemperedCoefficientTruncation

theorem small_step {N : ℕ → ℝ} (h0 : 0 < N 0) (m : Monotone N) (sub : ∀ θ > (1 : ℝ), ∃ C, ∀ j, N j ≤ C * θ ^ j) {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) : ∃ j, A * (N (j + 1) - N j) < ε * N j := by
  by_contra! h
  have hη : 0 < ε / (A + 1) := by positivity
  have low (j : ℕ) : N 0 * (1 + ε / (A + 1)) ^ j ≤ N j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have : ε / (A + 1) * N j ≤ N (j + 1) - N j := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [h j, m j.le_succ]
      rw [pow_succ, ← mul_assoc]
      nlinarith
  generalize ε / (A + 1) = η at hη low
  obtain ⟨C, hC⟩ := sub (1 + η / 2) (by linarith)
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 + η / 2) / (1 + η)) (by positivity) ((div_lt_one (by positivity)).2 (by linarith))).const_mul C
  rw [mul_zero] at t
  refine (ge_of_tendsto' t fun j => ?_).not_gt h0
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact (low j).trans (hC j)

variable {H X : Type} [Group H] [MulAction H X]
theorem move_apply (ν : H →₀ ℂ) (f : X →₀ ℂ) (y : X) : (ν.sum fun g a => a • f.mapDomain (g • ·)) y = ν.sum fun g a => a * f (g⁻¹ • y) := by
  rw [Finsupp.sum_apply]
  refine Finsupp.sum_congr fun g _ => ?_
  rw [Finsupp.smul_apply, ← Finsupp.mapDomain_apply_of_injective (MulAction.injective g) f (g⁻¹ • y), smul_inv_smul, smul_eq_mul]

theorem cut_le {ν : H →₀ ℂ} {c : X → ℂ} (kill : ∀ y, (ν.sum fun g a => a * c (g⁻¹ • y)) = 0) {B₀ B₁ B₂ : Finset X} (h₁ : ∀ g ∈ ν.support, ∀ y ∈ B₀, g • y ∈ B₁)
    (h₂ : ∀ g ∈ ν.support, ∀ y ∈ B₁, g⁻¹ • y ∈ B₂) {f : X →₀ ℂ} (hf : ∀ y, f y = if y ∈ B₂ then c y else 0) :
    ((ν.sum fun g a => a • f.mapDomain (g • ·)).sum fun _ z => ‖z‖ ^ 2) ≤ (∑ g ∈ ν.support, ‖ν g‖ ^ 2) * ν.support.card * ∑ y ∈ B₂ \ B₀, ‖c y‖ ^ 2 := by
  let b (y : X) : ℝ := if y ∈ B₂ \ B₀ then ‖c y‖ ^ 2 else 0
  have b0 (y) : 0 ≤ b y := by simp only [b]; positivity
  have pt (y : X) : ‖(ν.sum fun g a => a • f.mapDomain (g • ·)) y‖ ^ 2 ≤ (∑ g ∈ ν.support, ‖ν g‖ ^ 2) * ∑ g ∈ ν.support, b (g⁻¹ • y) := by
    rw [move_apply]
    by_cases hy : y ∈ B₁
    · rw [(Finsupp.sum_congr fun g hg => by rw [hf, ite_eq_left (h₂ g hg y hy)]).trans (kill y), norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => b0 _)
    · refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp only [norm_mul]
      refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (congrArg _ (Finset.sum_congr rfl fun g hg => ?_))
      have : g⁻¹ • y ∉ B₀ := fun a => hy (by simpa using h₁ g hg _ a)
      simp only [hf, b, Finset.mem_sdiff, this, not_false_iff, and_true]
      split_ifs <;> simp
  refine (Finset.sum_le_sum fun y _ => pt y).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc, ← nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun g _ => ?_) (by positivity)
  rw [← Finset.sum_image (f := b) (MulAction.injective g⁻¹).injOn, Finset.sum_ite_mem]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity

theorem shnol_cutoff_of_subexponential_growth {S : Finset (H →₀ ℂ)} {c : X → ℂ} (kill : ∀ ν ∈ S, ∀ y, (ν.sum fun g a => a * c (g⁻¹ • y)) = 0) {B : ℕ → Finset X} (m : Monotone B) {d : ℕ}
    (mv : ∀ ν ∈ S, ∀ g ∈ ν.support, ∀ r, ∀ y ∈ B r, g • y ∈ B (r + d) ∧ g⁻¹ • y ∈ B (r + d)) (h0 : ∃ y ∈ B 0, c y ≠ 0)
    (sub : ∀ σ > (0 : ℝ), ∃ C, ∀ r, ∑ y ∈ B r, ‖c y‖ ^ 2 ≤ C * Real.exp (σ * r)) {ε : ℝ} (hε : 0 < ε) : ∃ (r : ℕ) (f : X →₀ ℂ), (∀ y, f y = if y ∈ B r then c y else 0) ∧
      ∑ ν ∈ S, ((ν.sum fun g a => a • f.mapDomain (g • ·)).sum fun _ z => ‖z‖ ^ 2) < ε * f.sum fun _ z => ‖z‖ ^ 2 := by
  have mN : Monotone fun j => ∑ y ∈ B (j * (d + d + 1)), ‖c y‖ ^ 2 := fun i j h => Finset.sum_le_sum_of_subset_of_nonneg (m (Nat.mul_le_mul_right _ h)) fun _ _ _ => by positivity
  obtain ⟨j, hj⟩ := small_step (A := ∑ ν ∈ S, (∑ g ∈ ν.support, ‖ν g‖ ^ 2) * ν.support.card)
    (by obtain ⟨y, a, b⟩ := h0; exact Finset.sum_pos' (fun _ _ => by positivity) ⟨y, by simpa using a, by positivity⟩) mN (fun θ hθ => by
      obtain ⟨C, hC⟩ := sub (Real.log θ / (d + d + 1 : ℕ)) (div_pos (Real.log_pos hθ) (by positivity))
      refine ⟨C, fun j => (hC _).trans_eq ?_⟩
      rw [Nat.cast_mul, show Real.log θ / (d + d + 1 : ℕ) * (j * (d + d + 1 : ℕ)) = j * Real.log θ by field_simp, Real.exp_nat_mul, Real.exp_log (by linarith)]) (by positivity) hε
  let f := Finsupp.indicator (B ((j + 1) * (d + d + 1))) fun y _ => c y
  have hf (y) : f y = if y ∈ B ((j + 1) * (d + d + 1)) then c y else 0 := by simp [f, Finsupp.indicator_apply]
  refine ⟨_, f, hf, (Finset.sum_le_sum fun ν hν => cut_le (B₀ := B (j * (d + d + 1))) (kill ν hν) (fun g hg y hy => (mv ν hν g hg _ y hy).1)
    (fun g hg y hy => m (by rw [add_mul]; omega) (mv ν hν g hg _ y hy).2) hf).trans_lt ?_⟩
  rw [← Finset.sum_mul, Finset.sum_sdiff_eq_sub (m (Nat.mul_le_mul_right _ j.le_succ)), Finsupp.sum_of_support_subset f (Finsupp.support_indicator_subset _ _) _ (by simp),
    Finset.sum_congr (f := fun y => ‖f y‖ ^ 2) rfl fun y hy => by rw [hf, ite_eq_left hy]]
  exact hj.trans_le (mul_le_mul_of_nonneg_left (mN j.le_succ) hε.le)

end GeneralLinearForms.LocalBijection.TemperedCoefficientTruncation
