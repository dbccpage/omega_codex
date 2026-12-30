import Gln.ForMathlib.Compatibility02.Lemmas

open Module Real

namespace NumberField

variable {F : Type*} [Field F] [NumberField F]

noncomputable def meanLogAbs (x : F) : ℝ := log |(Algebra.norm ℚ x : ℝ)| / finrank ℚ F

theorem meanLogAbs_coe (a : 𝓞 F) :
    meanLogAbs (a : F) = log |(Algebra.norm ℤ a : ℝ)| / finrank ℚ F := by
  rw [meanLogAbs, ← Algebra.coe_norm_int, Rat.cast_intCast]

theorem meanLogAbs_nonneg (a : 𝓞 F) : 0 ≤ meanLogAbs (a : F) := by
  rw [meanLogAbs_coe, log_abs]
  positivity [log_intCast_nonneg (Algebra.norm ℤ a)]

@[simp]
theorem meanLogAbs_zero : meanLogAbs (0 : F) = 0 := by
  simp [meanLogAbs]

@[simp]
theorem meanLogAbs_natCast (n : ℕ) : meanLogAbs (n : F) = log n := by
  simp [meanLogAbs, Algebra.norm_natCast, finrank_pos.ne']

@[simp]
theorem meanLogAbs_one : meanLogAbs (1 : F) = 0 := by
  simp [meanLogAbs]

theorem meanLogAbs_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    meanLogAbs (x * y) = meanLogAbs x + meanLogAbs y := by
  simp [meanLogAbs, log_mul, hx, hy, add_div]

theorem meanLogAbs_div {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    meanLogAbs (x / y) = meanLogAbs x - meanLogAbs y := by
  rw [eq_sub_iff_add_eq, ← meanLogAbs_mul (div_ne_zero hx hy) hy, div_mul_cancel₀ x hy]

theorem meanLogAbs_pow (x : F) (n : ℕ) : meanLogAbs (x ^ n) = n * meanLogAbs x := by
  simp [meanLogAbs, mul_div_assoc]

theorem abs_norm_eq_prod_embeddings (x : F) :
    |(Algebra.norm ℚ x : ℝ)| = ∏ σ : F →+* ℂ, ‖σ x‖ := by
  rw [← Complex.norm_ratCast, ← norm_prod, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.norm_eq_prod_embeddings ℚ ℂ x]
  exact congrArg _ (Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) _ _ fun _ ↦ rfl).symm

theorem exists_dvd_natCast_le_pow {z : 𝓞 F} (ne : z ≠ 0) {R : ℝ} (le : ∀ σ : F →+* ℂ, ‖σ z‖ ≤ R) :
    ∃ N : ℕ, 0 < N ∧ z ∣ N ∧ N ≤ R ^ finrank ℚ F := by
  refine ⟨(Ideal.span {z}).absNorm, by simpa [pos_iff_ne_zero],
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _), ?_⟩
  calc _ = |(Algebra.norm ℚ (z : F) : ℝ)| := by simp [← Algebra.coe_norm_int]
    _ ≤ _ := by
      grw [abs_norm_eq_prod_embeddings, le, Finset.prod_const, Finset.card_univ, Embeddings.card]

theorem sum_log_norm_embedding (x : F) :
    ∑ σ : F →+* ℂ, log ‖σ x‖ = log (Algebra.norm ℚ x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  rw [← log_prod (by simp [hx]), ← abs_norm_eq_prod_embeddings, log_abs]

theorem log_le_meanLogAbs {x : F} {q : ℝ} (hq : 0 < q) (h : ∀ σ : F →+* ℂ, q ≤ ‖σ x‖) :
    log q ≤ meanLogAbs x := by
  grw [meanLogAbs, log_abs, ← sum_log_norm_embedding, ← h]
  simp [Embeddings.card, finrank_pos.ne']

theorem meanLogAbs_le_log_of_house_le {x : F} {q : ℝ} (hq : 1 ≤ q) (h : house x ≤ q) :
    meanLogAbs x ≤ log q := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa using log_nonneg hq
  have log_le (σ : F →+* ℂ) : log ‖σ x‖ ≤ log q :=
    log_le_log (by simpa) ((norm_embedding_le_house x σ).trans h)
  grw [meanLogAbs, log_abs, ← sum_log_norm_embedding, log_le]
  simp [Embeddings.card, finrank_pos.ne']

end NumberField
