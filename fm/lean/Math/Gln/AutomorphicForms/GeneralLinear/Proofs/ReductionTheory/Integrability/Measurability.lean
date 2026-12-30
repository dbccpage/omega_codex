import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem decayWeight_nonneg₃ (N : ℕ) (M : (Ad k)ˣ) (a : Ad k) : 0 ≤ gz N M a := by
  unfold gz; split_ifs
  · positivity
  · exact le_rfl

theorem isIntegralAdele_mul {x y : Ad k} (hx : IsIntegralAdele₂ x) (hy : IsIntegralAdele₂ y) : IsIntegralAdele₂ (x * y) := by
  intro v
  rw [map_mul]
  calc ‖pv v x * pv v y‖ ≤ ‖pv v x‖ * ‖pv v y‖ := norm_mul_le _ _
    _ ≤ 1 * 1 := mul_le_mul (hx v) (hy v) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem decayWeight_le_mul_of_integral (N : ℕ) (M : (Ad k)ˣ) (a u : Ad k) (hu : IsIntegralAdele₂ u) (h4 : ‖pinf u‖ ≤ 4) :
    gz N M a ≤ 4 ^ N * gz N M (a * u) := by
  by_cases h : IsIntegralAdele₂ (M.val * a)
  · have h' : IsIntegralAdele₂ (M.val * (a * u)) := by rw [← mul_assoc]; exact isIntegralAdele_mul h hu
    unfold gz; rw [if_pos h, if_pos h']
    have h1 : 1 + ‖pinf (a * u)‖ ≤ 4 * (1 + ‖pinf a‖) := by
      rw [map_mul]
      have := norm_mul_le (pinf a) (pinf u)
      have h2 : ‖pinf a‖ * ‖pinf u‖ ≤ ‖pinf a‖ * 4 := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      have := norm_nonneg (pinf a)
      linarith
    have hp : (0 : ℝ) < (1 + ‖pinf (a * u)‖) ^ N := by positivity
    have hq : (0 : ℝ) < (1 + ‖pinf a‖) ^ N := by positivity
    have h3 : (1 + ‖pinf (a * u)‖) ^ N ≤ 4 ^ N * (1 + ‖pinf a‖) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 N
    rw [inv_le_iff_one_le_mul₀ hq, mul_assoc, mul_comm _ ((1 + ‖pinf a‖) ^ N), ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
    exact h3
  · have : gz N M a = 0 := by unfold gz; rw [if_neg h]
    rw [this]; exact mul_nonneg (by positivity) (decayWeight_nonneg₃ _ _ _)

theorem rootCoordinate_mul (t c : Fin n → (Ad k)ˣ) (i : Fin n) : rt (t * c) i = rt t i * rt c i := by
  unfold rt
  split_ifs
  · simp only [Pi.mul_apply, mul_inv]; exact mul_mul_mul_comm _ _ _ _
  · simp

theorem mem_box_of_dg_mem_Om {c : Fin n → (Ad k)ˣ} {C : ℝ} (h : (dg c : G k n) ∈ BoundedEntriesSet₂ C) (i : Fin n) :
    (c i).val ∈ box C ∧ ((c i)⁻¹).val ∈ box C := by
  have := h i i
  simpa [dg] using this

theorem rootCoordinate_integral_and_norm_le {c : Fin n → (Ad k)ˣ} (h : (dg c : G k n) ∈ BoundedEntriesSet₂ 2) (i : Fin n) :
    IsIntegralAdele₂ (rt c i).val ∧ ‖pinf (rt c i).val‖ ≤ 4 := by
  unfold rt
  split_ifs with hi
  · have h1 := (mem_box_of_dg_mem_Om h i).1
    have h2 := (mem_box_of_dg_mem_Om h ⟨i.val + 1, hi⟩).2
    refine ⟨by rw [Units.val_mul]; exact isIntegralAdele_mul h1.2 h2.2, ?_⟩
    rw [Units.val_mul, map_mul]
    calc _ ≤ ‖pinf (c i).val‖ * ‖pinf ((c ⟨i.val + 1, hi⟩)⁻¹).val‖ := norm_mul_le _ _
      _ ≤ 2 * 2 := mul_le_mul h1.1 h2.1 (norm_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  · have h1 := (mem_box_of_dg_mem_Om h i).1
    simp only [inv_one, mul_one]
    exact ⟨h1.2, h1.1.trans (by norm_num)⟩

theorem logNorm_one₄ (hl : IdeleLogNormProperties k) : ln (1 : (Ad k)ˣ) = 0 := by
  have := hl.mul 1 1
  rw [mul_one] at this; linarith

theorem logNorm_prod (hl : IdeleLogNormProperties k) {ι : Type} (s : Finset ι) (t : ι → (Ad k)ˣ) : ln (∏ i ∈ s, t i) = ∑ i ∈ s, ln (t i) := by
  induction s using Finset.induction_on with
  | empty => simpa using logNorm_one₄ hl
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, hl.mul, ih]

theorem logNormDet_diagonal_eq_sum (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (t : Fin n → (Ad k)ˣ) : lnd (dg t : G k n) = ∑ i, ln (t i) := by
  unfold lnd; rw [hm.dg.2.1, logNorm_prod hl]

theorem logNormDet_eq_zero_of_unipotent₂ (hl : IdeleLogNormProperties k) (hm : MatApi (Ad k) n) (y : G k n) (hy : Uni y) : lnd y = 0 := by
  unfold lnd; rw [(hm.z0 y).2.2.2.2.2.2 hy, logNorm_one₄ hl]

theorem logNormDet_bounded_on_boundedSet (ho : OmApi k n) (C : ℝ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ o ∈ (BoundedEntriesSet₂ C : Set (G k n)), |lnd o| ≤ b := by
  obtain ⟨b, hb⟩ := (ho.cpt C).exists_bound_of_continuousOn ho.lnd.1.continuousOn
  exact ⟨max b 0, le_max_right _ _, fun o h => (hb o h).trans (le_max_left _ _)⟩

theorem measurable_decayWeight (hb : AdeleComponentProperties k) (N : ℕ) (M : (Ad k)ˣ) : Measurable (gz N M : Ad k → ℝ) := by
  unfold gz
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (hb.opn.isOpen.preimage (continuous_const.mul continuous_id)).measurableSet
  · have : Continuous fun a : Ad k => ((1 + ‖pinf a‖) ^ N)⁻¹ :=
      Continuous.inv₀ ((continuous_const.add hb.cont.1.norm).pow N) (fun a => by positivity)
    exact this.measurable

theorem measurable_rt_val [AdeleTopologyProperties k] (i : Fin n) : Measurable fun t : Fin n → (Ad k)ˣ => (rt t i).val := by
  have : Continuous fun t : Fin n → (Ad k)ˣ => (rt t i).val := by
    unfold rt
    split_ifs
    · exact Units.continuous_val.comp ((continuous_apply _).mul (continuous_apply _).inv)
    · exact Units.continuous_val.comp ((continuous_apply _).mul continuous_const)
  exact this.measurable

theorem measurable_ln_apply [AdeleTopologyProperties k] (hl : IdeleLogNormProperties k) (i : Fin n) : Measurable fun t : Fin n → (Ad k)ˣ => ln (t i) :=
  (hl.cont.comp (continuous_apply i)).measurable

end GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant
