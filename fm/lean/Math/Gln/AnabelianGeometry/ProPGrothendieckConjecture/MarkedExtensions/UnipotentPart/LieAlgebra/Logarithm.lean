import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Filter Topology IsUltrametricDist
variable {p : ℕ} [Fact p.Prime] {M : Type} [NormedRing M]
theorem inv_prime_pos_and_le_half : 0 < (p : ℝ)⁻¹ ∧ (p : ℝ)⁻¹ ≤ 2⁻¹ ∧ p * (p : ℝ)⁻¹ = 1 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  exact ⟨by positivity, inv_anti₀ two_pos this, mul_inv_cancel₀ (by positivity)⟩
theorem norm_mul_le_mul_of_le {a b : M} {x y : ℝ} (h : ‖a‖ ≤ x) (k : ‖b‖ ≤ y) : ‖a * b‖ ≤ x * y := (norm_mul_le _ _).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))
section
variable [IsUltrametricDist M]
theorem norm_add_le_of_le_ultrametric₃ {a b : M} {x : ℝ} (h : ‖a‖ ≤ x) (k : ‖b‖ ≤ x) : ‖a + b‖ ≤ x := (norm_add_le_max _ _).trans (max_le h k)
theorem norm_sub_le_of_le_ultrametric {a b : M} {x : ℝ} (h : ‖a‖ ≤ x) (k : ‖b‖ ≤ x) : ‖a - b‖ ≤ x := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_ultrametric₃ h (by rwa [norm_neg])
variable {u v : M} {m : ℝ}
theorem norm_pow_sub_one_le₆ (h : ‖u - 1‖ ≤ m) (l : m ≤ 1) (n : ℕ) : ‖u ^ n - 1‖ ≤ m := by
  have m0 := (norm_nonneg _).trans h
  induction n with
  | zero => simpa using m0
  | succ n i =>
    rw [show u ^ (n + 1) - 1 = (u ^ n - 1) * (u - 1) + (u ^ n - 1) + (u - 1) by rw [pow_succ]; noncomm_ring]
    exact norm_add_le_of_le_ultrametric₃ (norm_add_le_of_le_ultrametric₃ ((norm_mul_le_mul_of_le i h).trans (by nlinarith)) i) h
theorem norm_pow_sub_pow_sub_nsmul_le (h : ‖u - 1‖ ≤ m) (k : ‖v - 1‖ ≤ m) (l : m ≤ 1) (n : ℕ) : ‖u ^ n - v ^ n - n • (u - v)‖ ≤ m * ‖u - v‖ := by
  have m0 := (norm_nonneg _).trans h
  induction n with
  | zero => simp; positivity
  | succ n i =>
    have : ‖u ^ n - v ^ n‖ ≤ ‖u - v‖ := by
      rw [← sub_add_cancel (u ^ n - v ^ n) (n • (u - v))]
      exact norm_add_le_of_le_ultrametric₃ (i.trans (mul_le_of_le_one_left (norm_nonneg _) l)) (norm_nsmul_le _ _)
    rw [show u ^ (n + 1) - v ^ (n + 1) - (n + 1) • (u - v) = (u ^ n - v ^ n - n • (u - v)) + (u - 1) * (u ^ n - v ^ n) + (u - v) * (v ^ n - 1) by
      rw [pow_succ', pow_succ', succ_nsmul]; noncomm_ring]
    exact norm_add_le_of_le_ultrametric₃ (norm_add_le_of_le_ultrametric₃ i (norm_mul_le_mul_of_le h this)) ((norm_mul_le_mul_of_le le_rfl (norm_pow_sub_one_le₆ k l n)).trans_eq (mul_comm _ _))
end
variable [NormedAlgebra ℚ_[p] M] {u v A B : M} {m : ℝ}
variable (p) in
def laL (u A : M) : Prop := Tendsto (fun k : ℕ => ((p : ℚ_[p]) ^ k)⁻¹ • (u ^ p ^ k - 1)) atTop (𝓝 A)
theorem padic_prime_ne_zero : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
theorem tendsto_pow_prime_pow_one_of_isLog (h : laL p u A) : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1) := by
  have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul h).add_const 1
  simpa [smul_smul, padic_prime_ne_zero] using this
theorem log_one_eq_zero : laL p (1 : M) 0 := by simp [laL]
theorem isLog_pow (h : laL p u A) (n : ℕ) : laL p (u ^ n) (n • A) := by
  induction n with
  | zero => simpa using log_one_eq_zero
  | succ n i =>
    have := (Tendsto.mul i (tendsto_pow_prime_pow_one_of_isLog h)).add h
    rw [mul_one, ← succ_nsmul] at this
    refine this.congr fun k => ?_
    rw [smul_mul_assoc, ← smul_add, ← pow_mul, ← pow_mul, add_mul, one_mul, pow_add]
    congr 1; noncomm_ring
theorem log_mem_of_pow_sub_one_mem (h : laL p u A) (S : Submodule ℚ_[p] M) [FiniteDimensional ℚ_[p] M] (k : ∀ n, u ^ n - 1 ∈ S) : A ∈ S :=
  S.closed_of_finiteDimensional.mem_of_tendsto h (.of_forall fun _ => S.smul_mem _ (k _))
theorem pow_sub_one_mem_nonUnitalSubalgebra (S : NonUnitalSubalgebra ℚ_[p] M) (h : u - 1 ∈ S) (n : ℕ) : u ^ n - 1 ∈ S := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [show u ^ (n + 1) - 1 = (u ^ n - 1) * (u - 1) + (u ^ n - 1) + (u - 1) by rw [pow_succ]; noncomm_ring]
    exact add_mem (add_mem (mul_mem i h) i) h
variable [IsUltrametricDist M]
section
variable (h : ‖u - 1‖ ≤ m) (k : ‖v - 1‖ ≤ m) (l : m ≤ (p : ℝ)⁻¹)
include h k l
theorem norm_pow_prime_pow_sub_le₃ (n : ℕ) : ‖u ^ p ^ n - v ^ p ^ n‖ ≤ (p : ℝ)⁻¹ ^ n * ‖u - v‖ := by
  obtain ⟨r0, r1, -⟩ := inv_prime_pos_and_le_half (p := p)
  have l1 : m ≤ 1 := by linarith
  induction n with
  | zero => simp
  | succ n i =>
    rw [pow_succ, pow_mul, pow_mul, ← sub_add_cancel (_ - _) (p • (u ^ p ^ n - v ^ p ^ n)), pow_succ', mul_assoc]
    refine norm_add_le_of_le_ultrametric₃ ((norm_pow_sub_pow_sub_nsmul_le (norm_pow_sub_one_le₆ h l1 _) (norm_pow_sub_one_le₆ k l1 _) l1 p).trans (mul_le_mul l i (norm_nonneg _) r0.le)) ?_
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], norm_smul, Padic.norm_p]
    exact mul_le_mul_of_nonneg_left i r0.le
theorem norm_log_approx_succ_sub_le (n : ℕ) : ‖((p : ℚ_[p]) ^ (n + 1))⁻¹ • (u ^ p ^ (n + 1) - v ^ p ^ (n + 1)) - ((p : ℚ_[p]) ^ n)⁻¹ • (u ^ p ^ n - v ^ p ^ n)‖ ≤ p * m * ‖u - v‖ * (p : ℝ)⁻¹ ^ n := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  have m0 := (norm_nonneg _).trans h
  have o : ‖(1 : M) - 1‖ ≤ m := by simpa using m0
  have b : ∀ w : M, ‖w - 1‖ ≤ m → ‖w ^ p ^ n - 1‖ ≤ (p : ℝ)⁻¹ ^ n * m := fun w a => by
    have := norm_pow_prime_pow_sub_le₃ a o l n
    rw [one_pow] at this
    exact this.trans (by gcongr)
  have e := (norm_pow_sub_pow_sub_nsmul_le (b u h) (b v k) (mul_le_one₀ (pow_le_one₀ r0.le (by linarith)) m0 (by linarith)) p).trans (mul_le_mul_of_nonneg_left (norm_pow_prime_pow_sub_le₃ h k l n) (by positivity))
  rw [show ((p : ℚ_[p]) ^ n)⁻¹ = ((p : ℚ_[p]) ^ (n + 1))⁻¹ * p by have := padic_prime_ne_zero (p := p); field_simp; rw [pow_succ], mul_smul, ← smul_sub, norm_smul, norm_inv, norm_pow, Padic.norm_p,
    Nat.cast_smul_eq_nsmul, pow_succ p, pow_mul, pow_mul]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans_eq ?_
  have : (p : ℝ) ≠ 0 := left_ne_zero_of_mul_eq_one r2
  simp only [inv_pow, pow_succ]
  field_simp
theorem lipschitz_norm_log_sub_log_sub_le (a : laL p u A) (b : laL p v B) : ‖A - B - (u - v)‖ ≤ p * m * ‖u - v‖ := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  have m0 := (norm_nonneg _).trans h
  refine le_of_tendsto' ((Tendsto.sub a b).sub_const (u - v)).norm fun n => ?_
  rw [← smul_sub, sub_sub_sub_cancel_right]
  induction n with
  | zero => simp; positivity
  | succ n i =>
    rw [← sub_add_sub_cancel _ (((p : ℚ_[p]) ^ n)⁻¹ • (u ^ p ^ n - v ^ p ^ n))]
    exact norm_add_le_of_le_ultrametric₃ ((norm_log_approx_succ_sub_le h k l n).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ r0.le (by linarith)))) i
end
theorem norm_log_sub_log_sub_le_half (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (k : ‖v - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p u A) (b : laL p v B) : ‖A - B - (u - v)‖ ≤ 2⁻¹ * ‖u - v‖ := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  refine (lipschitz_norm_log_sub_log_sub_le h k (by nlinarith) a b).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rwa [sq, ← mul_assoc, r2, one_mul]
variable [FiniteDimensional ℚ_[p] M]
theorem exists_isLog_of_norm_sub_one_le (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) : ∃ A, laL p u A := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  have := FiniteDimensional.complete ℚ_[p] M
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (p : ℝ)⁻¹ (p * (p : ℝ)⁻¹ ^ 2 * ‖u - 1‖) (by linarith) fun n => ?_)
  rw [dist_comm, dist_eq_norm]
  simpa only [one_pow] using norm_log_approx_succ_sub_le (v := 1) h (by simp) (by nlinarith) n
theorem sub_one_mem_of_log_mem (S : NonUnitalSubalgebra ℚ_[p] M) (h : ‖u - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (a : laL p u A) (k : A ∈ S) : u - 1 ∈ S := by
  obtain ⟨r0, r1, r2⟩ := inv_prime_pos_and_le_half (p := p)
  have H : ∀ n : ℕ, ∃ s ∈ S, ‖u - 1 - s‖ ≤ 2⁻¹ ^ n * (p : ℝ)⁻¹ ^ 2 := fun n => by
    induction n with
    | zero => exact ⟨0, zero_mem _, by simpa only [sub_zero, pow_zero, one_mul] using h⟩
    | succ n i =>
      obtain ⟨s, m, e⟩ := i
      have t : ‖(s + 1) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
        rw [show s + 1 - 1 = u - 1 - (u - 1 - s) by abel]
        exact norm_sub_le_of_le_ultrametric h (e.trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))))
      obtain ⟨B, b⟩ := exists_isLog_of_norm_sub_one_le t
      refine ⟨s + (A - B), add_mem m (sub_mem k (log_mem_of_pow_sub_one_mem b S.toSubmodule (pow_sub_one_mem_nonUnitalSubalgebra S (by simpa using m)))), ?_⟩
      have := norm_log_sub_log_sub_le_half h t a b
      rw [show u - (s + 1) = u - 1 - s by abel, norm_sub_rev] at this
      rw [← sub_sub, pow_succ', mul_assoc]
      exact this.trans (by gcongr)
  choose s m e using H
  refine S.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto (b := atTop) (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_sub_rev _ _).trans_le (e n)) ?_)) (.of_forall m)
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2 : ℝ)⁻¹ < 1)).mul_const _
end ProPGrothendieck.MarkedExtensions₂.B
