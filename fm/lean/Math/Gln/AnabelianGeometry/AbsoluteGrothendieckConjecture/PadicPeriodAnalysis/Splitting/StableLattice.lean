import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.PowerBoundedStatement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

noncomputable section

theorem norm_pow_pow_apply_le_of_stable_lattice {K E : Type*} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] (U V : E →L[K] E) (No : Set E)
    (hU : ∀ w ∈ No, U w ∈ No) (hV : ∀ w ∈ No, V w ∈ No)
    (hb : ∃ Kb : ℝ, ∀ w ∈ No, ‖w‖ ≤ Kb) (ho : ∃ δ : ℝ, 0 < δ ∧ ∀ w : E, ‖w‖ ≤ δ → w ∈ No) :
    ∃ C : ℝ, ∀ (j k : ℕ) (w : E), ‖(U ^ k) ((V ^ j) w)‖ ≤ C * ‖w‖ := by
  obtain ⟨Kb, hKb⟩ := hb
  obtain ⟨δ, hδ, hδN⟩ := ho
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
  have hstab : ∀ (j k : ℕ), ∀ w ∈ No, (U ^ k) ((V ^ j) w) ∈ No := by
    intro j k w hw
    have hVj : ∀ j, ∀ w ∈ No, (V ^ j) w ∈ No := by
      intro j
      induction j with
      | zero => intro w hw; simpa using hw
      | succ j ih => intro w hw; rw [pow_succ', ContinuousLinearMap.mul_apply]; exact hV _ (ih w hw)
    have hUk : ∀ k, ∀ w ∈ No, (U ^ k) w ∈ No := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih => intro w hw; rw [pow_succ', ContinuousLinearMap.mul_apply]; exact hU _ (ih w hw)
    exact hUk k _ (hVj j w hw)
  refine ⟨Kb * δ⁻¹ * ‖c‖, fun j k w => ?_⟩
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  obtain ⟨a, ha0, hsmall, -, hinv⟩ := rescale_to_shell hc hδ hw
  have hmem : (U ^ k) ((V ^ j) (a • w)) ∈ No := hstab j k _ (hδN _ hsmall.le)
  have h1 : ‖a‖ * ‖(U ^ k) ((V ^ j) w)‖ ≤ Kb := by
    rw [← norm_smul, ← map_smul, ← map_smul]; exact hKb _ hmem
  have hKb0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb _ hmem)
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr ha0
  calc ‖(U ^ k) ((V ^ j) w)‖ = ‖a‖⁻¹ * (‖a‖ * ‖(U ^ k) ((V ^ j) w)‖) := by
        field_simp
    _ ≤ (δ⁻¹ * ‖c‖ * ‖w‖) * Kb := mul_le_mul hinv h1 (by positivity) (by positivity)
    _ = Kb * δ⁻¹ * ‖c‖ * ‖w‖ := by ring

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
