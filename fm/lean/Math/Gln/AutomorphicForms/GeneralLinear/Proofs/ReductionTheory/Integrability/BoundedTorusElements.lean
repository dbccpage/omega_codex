import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionIntegrability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem integralAdele_mul₄ {a b : Ad k} (ha : IsIntegralAdele₂ a) (hb : IsIntegralAdele₂ b) : IsIntegralAdele₂ (a * b) := by
  intro v
  rw [map_mul, norm_mul]
  exact mul_le_one₀ (ha v) (norm_nonneg _) (hb v)

theorem box_mul {a b : Ad k} {C C' : ℝ} (ha : a ∈ box C) (hb : b ∈ box C') : a * b ∈ box (C * C') := by
  refine ⟨?_, integralAdele_mul₄ ha.2 hb.2⟩
  rw [map_mul]
  exact (norm_mul_le _ _).trans (mul_le_mul ha.1 hb.1 (norm_nonneg _) ((norm_nonneg _).trans ha.1))

theorem box_mono {a : Ad k} {C C' : ℝ} (h : C ≤ C') (ha : a ∈ box C) : a ∈ box C' := ⟨ha.1.trans h, ha.2⟩

theorem norm_one_archimedean_le_one₂ : ‖(1 : EE k)‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

theorem one_box : (1 : Ad k) ∈ box 1 := by
  refine ⟨by rw [map_one]; exact norm_one_archimedean_le_one₂, fun v => ?_⟩
  rw [map_one]; simp

theorem realIdele_mem_box (hl : IdeleLogNormProperties k) (x : ℝ) : (zr k x).val ∈ box (Real.exp (x / Module.finrank ℚ k)) := by
  obtain ⟨-, h2, h3⟩ := hl.zr x
  refine ⟨?_, fun v => by rw [h3 v]; simp⟩
  rw [h2, norm_algebraMap, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le norm_one_archimedean_le_one₂

theorem logNorm_one_eq_zero (hl : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := hl.mul 1 1
  rw [mul_one] at this; linarith

theorem logNorm_inv_eq_neg (hl : IdeleLogNormProperties k) (a : (Ad k)ˣ) : ln a⁻¹ = - ln a := by
  have := hl.mul a a⁻¹
  rw [mul_inv_cancel, logNorm_one_eq_zero hl] at this; linarith

theorem logNorm_prod_eq_sum (hl : IdeleLogNormProperties k) {ι : Type} (s : Finset ι) (t : ι → (Ad k)ˣ) : ln (∏ i ∈ s, t i) = ∑ i ∈ s, ln (t i) := by
  induction s using Finset.induction_on with
  | empty => simp [logNorm_one_eq_zero hl]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, hl.mul, ih]

theorem zero_le_decayWeight (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : 0 ≤ gz N M a := by
  unfold gz; split_ifs
  · positivity
  · exact le_rfl

theorem decayWeight_le_mul_of_mem_box (N : ℕ) (M : (Ad k)ˣ) (a u : Ad k) (hu : u ∈ box 4) : gz N M a ≤ 4 ^ N * gz N M (a * u) := by
  by_cases h : IsIntegralAdele₂ (M.val * a)
  · have h' : IsIntegralAdele₂ (M.val * (a * u)) := by rw [← mul_assoc]; exact integralAdele_mul₄ h hu.2
    rw [gz, gz, if_pos h, if_pos h', ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have : ‖pinf (a * u)‖ ≤ ‖pinf a‖ * 4 := by
      rw [map_mul]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hu.1 (norm_nonneg _))
    nlinarith [norm_nonneg (pinf a)]
  · rw [gz, if_neg h]; exact mul_nonneg (by positivity) (zero_le_decayWeight _ _ _)

theorem rootCoordinate_mul_apply (t c : Fin n → (Ad k)ˣ) (i : Fin n) : rt (t * c) i = rt t i * rt c i := by
  unfold rt
  split_ifs
  · simp only [Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _
  · simp

def IsBoundedTorusElement (c : Fin n → (Ad k)ˣ) : Prop := ∀ i, (c i).val ∈ box 2 ∧ ((c i)⁻¹).val ∈ box 2

theorem isBoundedTorusElement_of_diagonal_mem (c : Fin n → (Ad k)ˣ) (h : dg c ∈ (BoundedEntriesSet₂ 2 : Set (G k n))) : IsBoundedTorusElement c := by
  intro i
  have := h i i
  simpa [dg] using this

theorem rootCoordinate_mem_box (c : Fin n → (Ad k)ˣ) (h : IsBoundedTorusElement c) (i : Fin n) : (rt c i).val ∈ box 4 := by
  unfold rt
  split_ifs with e
  · have := box_mul (h i).1 (h ⟨i.val + 1, e⟩).2
    norm_num at this; simpa using this
  · simpa using box_mono (by norm_num) (h i).1

theorem neg_ln_le_finrank_mul_log_two_of_Sml (hl : IdeleLogNormProperties k) (c : Fin n → (Ad k)ˣ) (h : IsBoundedTorusElement c) (i : Fin n) : - ln (c i) ≤ Module.finrank ℚ k * Real.log 2 := by
  rw [← logNorm_inv_eq_neg hl]; exact hl.le _ _ (h i).2

end GeneralLinearForms.Proofs₂.ReductionIntegrability
