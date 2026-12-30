import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.Walls.Lemmas

open Finset
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorWalls
open GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

theorem part2 (n : ℕ) (d : Bool) : ∀ τ τ' (a : Fin n × Bool) b, τ ≤ τ' → IsPositiveRoot d τ' a b → IsPositiveRoot d τ a b ∨
    ∃ α : RadicalRoot d n, τ ≤ wall α ∧ wall α < τ' ∧ a.2 = true ∧
    ((a.1 = α.1.1 ∧ b = if α.1.1 = α.1.2 then none else some (α.1.2, true)) ∨ (a.1 = α.1.2 ∧ b = some (α.1.1, true))) := by
  intro τ τ' a b hτ hP
  by_cases hQ : IsPositiveRoot d τ a b
  · exact Or.inl hQ
  right
  obtain ⟨hR, hw⟩ := hP
  have hw' : ¬ (0 < wt τ a + b.elim 0 (wt τ)) := fun h => hQ ⟨hR, h⟩
  obtain ⟨i, s⟩ := a
  rcases b with _ | ⟨j, t⟩
  · have hd : d = true := hR
    rw [option_elim_none] at hw hw'
    cases s
    · exfalso; rw [wt_f] at hw hw'; linarith
    · rw [wt_t] at hw hw'
      refine ⟨⟨(i, i), .inr ⟨rfl, hd⟩⟩, ?_, ?_, rfl, Or.inl ⟨rfl, by simp⟩⟩
      · rw [wall_eq]; linarith
      · rw [wall_eq]; linarith
  · have hji : j ≠ i := hR
    rw [option_elim_some] at hw hw'
    cases s <;> cases t
    · exfalso; rw [wt_f, wt_f] at hw hw'; linarith
    · exfalso; rw [wt_f, wt_t] at hw hw'; linarith
    · exfalso; rw [wt_t, wt_f] at hw hw'; linarith
    · rw [wt_t, wt_t] at hw hw'
      rcases lt_or_gt_of_ne (Ne.symm hji) with h | h
      · refine ⟨⟨(i, j), .inl h⟩, ?_, ?_, rfl, Or.inl ⟨rfl, ?_⟩⟩
        · rw [wall_eq]; linarith
        · rw [wall_eq]; linarith
        · simp [Ne.symm hji]
      · refine ⟨⟨(j, i), .inl h⟩, ?_, ?_, rfl, Or.inr ⟨rfl, rfl⟩⟩
        · rw [wall_eq]; linarith
        · rw [wall_eq]; linarith

theorem part3 (n : ℕ) (d : Bool) : ∀ (a : Fin n × Bool) b, IsPositiveRoot d 0 a b →
    (a.2 = false ∧ ∀ c ∈ b, c.2 = true → a.1 < c.1) ∨ (a.2 = true ∧ ∃ j < a.1, b = some (j, false)) := by
  rintro ⟨i, s⟩ b ⟨hR, hw⟩
  have hi := W_pos i
  rcases b with _ | ⟨j, t⟩
  · rw [option_elim_none] at hw
    cases s
    · left; exact ⟨rfl, by simp⟩
    · exfalso; rw [wt_t] at hw; linarith
  · rw [option_elim_some] at hw
    have hj := W_pos j
    cases s <;> cases t
    · left; refine ⟨rfl, ?_⟩; intro c hc hct; simp at hc; subst hc; simp at hct
    · left; refine ⟨rfl, ?_⟩; intro c hc _; simp at hc; subst hc
      rw [wt_f, wt_t] at hw
      exact (W_lt j i).mp (by linarith)
    · right; refine ⟨rfl, j, ?_, rfl⟩
      rw [wt_t, wt_f] at hw
      exact (W_lt i j).mp (by linarith)
    · exfalso; rw [wt_t, wt_t] at hw; linarith

theorem count_lt {n : ℕ} {d : Bool} {i j : Fin n} (h : i < j) :
    (cN d (W n i + W n j) i : ℤ) + cN d (W n i + W n j) j + 1 + i.val + j.val = 2 * n - 2 + d.toNat := by
  rw [cN_eq_card_filter_add_card_filter, cN_eq_card_filter_add_card_filter]
  have e1 : univ.filter (fun m : Fin n => (i < m ∨ (i = m ∧ d = true)) ∧ W n i + W n m < W n i + W n j) = Ioi j := by
    ext m; simp only [mem_filter, mem_univ, true_and, mem_Ioi, add_lt_add_iff_left, W_lt]
    exact ⟨fun hm => hm.2, fun hm => ⟨Or.inl (h.trans hm), hm⟩⟩
  have e2 : univ.filter (fun m : Fin n => m < i ∧ W n m + W n i < W n i + W n j) = ∅ := by
    ext m; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rw [add_comm (W n i), add_lt_add_iff_right, W_lt]
    exact fun hm => absurd (hm.1.trans h) (lt_asymm hm.2)
  have e3 : univ.filter (fun m : Fin n => (j < m ∨ (j = m ∧ d = true)) ∧ W n j + W n m < W n i + W n j) =
      univ.filter (fun m : Fin n => j < m ∨ (j = m ∧ d = true)) := by
    ext m; simp only [mem_filter, mem_univ, true_and]
    rw [add_comm (W n i), add_lt_add_iff_left, W_lt]
    refine ⟨fun hm => hm.1, fun hm => ⟨hm, ?_⟩⟩
    rcases hm with hm | ⟨hm, -⟩
    · exact h.trans hm
    · exact hm ▸ h
  have e4 : univ.filter (fun m : Fin n => m < j ∧ W n m + W n j < W n i + W n j) = Ioo i j := by
    ext m; simp only [mem_filter, mem_univ, true_and, mem_Ioo]
    rw [add_lt_add_iff_right, W_lt]; exact and_comm
  rw [e1, e2, e3, e4, Fin.card_Ioi, card_empty, card_or, Fin.card_Ioo]
  have := j.isLt
  have : i.val < j.val := h
  generalize d.toNat = t
  push_cast
  omega

theorem count_eq {n : ℕ} (i : Fin n) :
    (cN true (W n i + W n i) i : ℤ) + cN true (W n i + W n i) i + 1 + i.val + i.val = 2 * n - 2 + (true).toNat := by
  rw [cN_eq_card_filter_add_card_filter]
  have e1 : univ.filter (fun m : Fin n => (i < m ∨ (i = m ∧ true = true)) ∧ W n i + W n m < W n i + W n i) = Ioi i := by
    ext m; simp only [mem_filter, mem_univ, true_and, mem_Ioi, add_lt_add_iff_left, W_lt]
    exact ⟨fun hm => hm.2, fun hm => ⟨Or.inl hm, hm⟩⟩
  have e2 : univ.filter (fun m : Fin n => m < i ∧ W n m + W n i < W n i + W n i) = ∅ := by
    ext m; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rw [add_lt_add_iff_right, W_lt]
    exact fun hm => lt_asymm hm.1 hm.2
  rw [e1, e2, Fin.card_Ioi, card_empty, Bool.toNat_true]
  have := i.isLt
  push_cast
  omega

theorem part4 (n : ℕ) (d : Bool) (α : RadicalRoot d n) : 0 < wall α ∧ wall α ≤ 2 * 3 ^ n ∧ Even (wall α) ∧
    IsPositiveRoot d (wall α - 1) (α.1.1, false) (if α.1.1 = α.1.2 then none else some (α.1.2, false)) ∧
    (cN d (wall α) α.1.1 : ℤ) + cN d (wall α) α.1.2 + 1 + α.1.1.val + α.1.2.val = 2 * n - 2 + d.toNat := by
  obtain ⟨⟨i, j⟩, h⟩ := α
  rw [wall_eq]
  dsimp only
  have hi := W_pos i; have hj := W_pos j; have hi' := W_le i; have hj' := W_le j
  refine ⟨by linarith, by linarith, (W_odd i).add_odd (W_odd j), ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      refine ⟨(h.resolve_left (lt_irrefl _)).2, ?_⟩
      rw [option_elim_none, wt_f]; linarith
    · rw [if_neg hij]
      refine ⟨Ne.symm hij, ?_⟩
      rw [option_elim_some, wt_f, wt_f]; linarith
  · rcases h with h | ⟨h1, hd⟩
    · exact count_lt h
    · have h2 : i = j := h1
      subst h2; subst hd
      exact count_eq i

theorem part5 (n : ℕ) (d : Bool) (i : Fin n) : (cN d (2 * 3 ^ n + 1) i : ℤ) = n - 1 + d.toNat := by
  rw [cN_eq_card_filter_add_card_filter]
  have hi := W_le i
  have e1 : univ.filter (fun m : Fin n => (i < m ∨ (i = m ∧ d = true)) ∧ W n i + W n m < 2 * 3 ^ n + 1) =
      univ.filter (fun m : Fin n => i < m ∨ (i = m ∧ d = true)) := by
    ext m; simp only [mem_filter, mem_univ, true_and]; have := W_le m
    exact ⟨And.left, fun hm => ⟨hm, by linarith⟩⟩
  have e2 : univ.filter (fun m : Fin n => m < i ∧ W n m + W n i < 2 * 3 ^ n + 1) = Iio i := by
    ext m; simp only [mem_filter, mem_univ, true_and, mem_Iio]; have := W_le m
    exact ⟨And.left, fun hm => ⟨hm, by linarith⟩⟩
  rw [e1, e2, card_or, Fin.card_Iio]
  have := i.isLt
  generalize d.toNat = t
  push_cast
  omega

theorem main : St_wall := by
  intro n d
  exact ⟨inj n d, part2 n d, part3 n d, fun α => part4 n d α, fun i => part5 n d i⟩

end GeneralLinearForms.Proofs₂.SpinorWalls
