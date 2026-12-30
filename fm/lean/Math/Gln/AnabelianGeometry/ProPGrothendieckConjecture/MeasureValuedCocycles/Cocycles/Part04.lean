import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [Fact p.Prime]

private theorem toZModPow_eq_of_le_of_toZModPow_eq {N n : ℕ} (h : N ≤ n) {s t : ℤ_[p]} (e : PadicInt.toZModPow n s = PadicInt.toZModPow n t) :
    PadicInt.toZModPow N s = PadicInt.toZModPow N t := by
  rw [← PadicInt.cast_toZModPow _ _ h, e, PadicInt.cast_toZModPow _ _ h]

private theorem he_one (N k : ℕ) (s t : ℤ_[p]) (e : PadicInt.toZModPow (N + k) s = PadicInt.toZModPow (N + k) t)
    (h : PadicInt.toZModPow N s ≠ 0) : (t : ℚ_[p]) ≠ 0 ∧ ∃ z : ℤ_[p], (z : ℚ_[p]) = s / t ∧ PadicInt.toZModPow k z = 1 := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  rw [toZModPow_eq_of_le_of_toZModPow_eq (Nat.le_add_right N k) e, ← map_zero (PadicInt.toZModPow N), Ne, toZModPow_eq_iff_norm_sub_le₃, sub_zero, not_le] at h
  rw [toZModPow_eq_iff_norm_sub_le₃] at e
  have h0 : (0 : ℝ) < ‖t‖ := lt_trans (zpow_pos hp0 _) h
  have ht : (t : ℚ_[p]) ≠ 0 := by
    rw [← norm_pos_iff]; exact h0
  have hn : ‖((s - t : ℤ_[p]) : ℚ_[p]) / t‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_div]
    change ‖s - t‖ / ‖t‖ ≤ _
    rw [div_le_iff₀ h0]
    refine e.trans ?_
    rw [show (-((N + k : ℕ) : ℤ)) = -(k : ℤ) + -(N : ℤ) by push_cast; ring, zpow_add₀ hp0.ne']
    exact mul_le_mul_of_nonneg_left h.le (zpow_pos hp0 _).le
  have hn1 : ‖((s - t : ℤ_[p]) : ℚ_[p]) / t‖ ≤ 1 := hn.trans (zpow_le_one_of_nonpos₀ hp.le (by simp))
  let y : ℤ_[p] := ⟨_, hn1⟩
  refine ⟨ht, y + 1, ?_, ?_⟩
  · rw [PadicInt.coe_add]
    change ((s - t : ℤ_[p]) : ℚ_[p]) / t + 1 = _
    rw [PadicInt.coe_sub]
    field_simp
    ring
  · rw [← map_one (PadicInt.toZModPow k), toZModPow_eq_iff_norm_sub_le₃, add_sub_cancel_right]
    exact hn

theorem measure_cocycle_lemma_four : LocallyConstantContinuousLift := by
  classical
  intro p _ j k d φ h0
  obtain ⟨N, hN⟩ := exists_level_of_isLocallyConstant φ φ.isLocallyConstant
  let τ : (Fin j → ℤ_[p]) → Fin j → ℤ_[p] := fun t i => ((PadicInt.toZModPow (N + k) (t i)).val : ℤ_[p])
  have hτ : ∀ t i, PadicInt.toZModPow (N + k) (τ t i) = PadicInt.toZModPow (N + k) (t i) := fun t i => by
    simp only [τ, map_natCast, ZMod.natCast_zmod_val]
  have hτ' : ∀ t, φ (τ t) = φ t := fun t => hN _ _ fun i => toZModPow_eq_of_le_of_toZModPow_eq (Nat.le_add_right N k) (hτ t i)
  let G : (Fin j → ℤ_[p]) → (Fin j → ℤ_[p]) → ℚ_[p] := fun s t =>
    if h : ∃ i, PadicInt.toZModPow N (s i) ≠ 0 then ((φ s).val : ℚ_[p]) * ((s h.choose : ℚ_[p]) / t h.choose) ^ d else 0
  have hz : ∀ t, ∃ z : ℤ_[p], (z : ℚ_[p]) = G (τ t) t ∧ PadicInt.toZModPow k z = φ t := fun t => by
    by_cases h : ∃ i, PadicInt.toZModPow N (τ t i) ≠ 0
    · obtain ⟨-, z, h1, h2⟩ := he_one N k _ _ (hτ t h.choose) h.choose_spec
      refine ⟨((φ (τ t)).val : ℤ_[p]) * z ^ d, ?_, ?_⟩
      · simp only [G, dif_pos h, ← h1]
        push_cast
        rfl
      · simp only [map_mul, map_pow, h2, map_natCast, ZMod.natCast_zmod_val, one_pow, mul_one, hτ']
    · refine ⟨0, by simp only [G, dif_neg h]; rfl, ?_⟩
      rw [← hτ', map_zero, ← h0]
      push Not at h
      exact hN _ _ fun i => by rw [h]; exact map_zero _
  choose Φ h1 h2 using hz
  refine ⟨N + k, Φ, ?_, h2, fun u hu t => ?_⟩
  · refine Topology.IsEmbedding.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun t => ?_)
    have ev : ∀ᶠ t' in nhds t, τ t' = τ t := by
      have : ∀ᶠ t' in nhds t, ∀ i, PadicInt.toZModPow (N + k) (t' i) = PadicInt.toZModPow (N + k) (t i) :=
        Filter.eventually_all.2 fun i => ((isLocallyConstant_toZModPow₉ (N + k)).comp_continuous (continuous_apply i)).eventually_eq t
      filter_upwards [this] with t' h
      funext i
      simp only [τ, h]
    have c : ContinuousAt (G (τ t)) t := by
      by_cases h : ∃ i, PadicInt.toZModPow N (τ t i) ≠ 0
      · have h3 := (he_one N k _ _ (hτ t h.choose) h.choose_spec).1
        simp only [G, dif_pos h]
        have h4 : ContinuousAt (fun t' : Fin j → ℤ_[p] => (t' h.choose : ℚ_[p])) t :=
          (continuous_subtype_val.comp (continuous_apply h.choose)).continuousAt
        exact continuousAt_const.mul ((continuousAt_const.div h4 h3).pow d)
      · simp only [G, dif_neg h]
        exact continuousAt_const
    refine c.congr ?_
    filter_upwards [ev] with t' h
    rw [← h]
    exact (h1 t').symm
  · have e : τ (fun i => u * t i) = τ t := by
      funext i
      simp only [τ, map_mul, hu, one_mul]
    apply Subtype.ext
    have hu0 : ((u : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.2 u.ne_zero
    rw [PadicInt.coe_mul, PadicInt.coe_pow, h1, h1, e]
    by_cases h : ∃ i, PadicInt.toZModPow N (τ t i) ≠ 0
    · simp only [G, dif_pos h, PadicInt.coe_mul]
      rw [mul_left_comm, ← mul_pow, ← mul_div_assoc, mul_div_mul_left _ _ hu0]
    · simp only [G, dif_neg h, mul_zero]
end ProPGrothendieck.MeasureValuedCocycles
