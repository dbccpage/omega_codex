import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

namespace ProPGrothendieck.MarkedLine
open NoncommPowerSeries
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem cm_pow (i : Fin n) (j : ℕ) : ∀ w, (X i ^ j : NoncommPowerSeries p n) w = if w = List.replicate j i then 1 else 0 := by
  induction j with
  | zero => intro w; simp [one_apply]
  | succ j ih =>
    intro w; rw [pow_succ']
    cases w with
    | nil => simp [List.replicate_succ]
    | cons a w => rw [X_mul_cons, ih]; by_cases h : a = i <;> simp [List.replicate_succ, h]
theorem cm_dvd (i : Fin n) (j : ℕ) (c : ℤ_[p]) (f : NoncommPowerSeries p n) (h : ∀ w : List (Fin n), w.length = j + 1 → c ∣ (f * X i - X i * f : NoncommPowerSeries p n) w) (u : List (Fin n)) :
    ∀ v : List (Fin n), (u ++ v).length = j → (∃ b ∈ u, b ≠ i) → c ∣ f (u ++ v) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    intro v hl ⟨b, hb, hi⟩
    have k := h ((a :: u ++ v) ++ [i]) (by rw [List.length_append, hl]; rfl)
    rw [noncommSeries_sub_apply, mul_X_concat, if_pos rfl, List.cons_append, List.cons_append, X_mul_cons] at k
    by_cases ha : a = i
    · rw [if_pos ha, List.append_assoc] at k
      have := ih (v ++ [i]) (by simp at hl ⊢; omega) ⟨b, (List.mem_cons.1 hb).resolve_left (ha ▸ hi), hi⟩
      simpa using k.add this
    · simpa [ha] using k
theorem cm_key (i : Fin n) (j : ℕ) (c : ℤ_[p]) (f : NoncommPowerSeries p n) (hf : f ∈ J p n j) (h : ∀ w : List (Fin n), w.length = j + 1 → c ∣ (f * X i - X i * f : NoncommPowerSeries p n) w) :
    ∃ (d : ℤ_[p]) (g : NoncommPowerSeries p n), g ∈ J p n j ∧ f - d • X i ^ j - c • g ∈ J p n (j + 1) := by
  have : ∀ w : List (Fin n), ∃ y, (w.length < j → y = 0) ∧ (w.length < j + 1 → (f - f (List.replicate j i) • X i ^ j : NoncommPowerSeries p n) w = c * y) := by
    intro w
    rw [noncommSeries_sub_apply, noncommSeries_smul_apply, cm_pow]
    by_cases hr : w = List.replicate j i
    · exact ⟨0, fun _ => rfl, fun _ => by simp [hr]⟩
    by_cases hl : w.length = j
    · obtain ⟨y, hy⟩ := cm_dvd i j c f h w [] (by simpa using hl) (by
        by_contra k; push Not at k; exact hr (List.eq_replicate_iff.2 ⟨hl, k⟩))
      exact ⟨y, fun _ => by omega, fun _ => by simpa [hr] using hy⟩
    · exact ⟨0, fun _ => rfl, fun _ => by simp [hr, hf w (by omega)]⟩
  choose g h1 h2 using this
  exact ⟨_, g, h1, fun w hw => sub_eq_zero.2 (h2 w hw)⟩
theorem cm_main : CommutatorWithGenerator := by
  intro p _ n i j
  refine ⟨fun f hf h => ?_, fun c hc w _ f hf h => ?_⟩
  · obtain ⟨d, g, -, k⟩ := cm_key i j 0 f hf fun w hw => by rw [h w (by omega)]
    exact ⟨d, by simpa using k⟩
  · obtain ⟨d, g, hg, k⟩ := cm_key i j c f hf fun v hv => ⟨w v, (sub_eq_zero.1 (h v (by omega))).symm⟩
    refine ⟨g, hg, J_smul hc ?_⟩
    have k2 := J_mul (X_mem i) k
    have k1 := J_mul k (X_mem i)
    rw [add_comm] at k2
    convert add_mem h (sub_mem k1 k2) using 1
    simp only [smul_sub, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
    abel
end ProPGrothendieck.MarkedLine
