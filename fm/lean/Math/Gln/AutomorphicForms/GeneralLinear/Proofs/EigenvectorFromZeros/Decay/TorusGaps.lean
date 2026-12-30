import Mathlib

namespace GeneralLinearForms.Proofs₂.EigenvectorDecay

theorem comb (m : ℕ) (hm : 2 ≤ m) (c b : ℝ) (c0 : 0 ≤ c) (x : Fin m → ℝ) (hx : ∀ i j, i ≤ j → x j ≤ x i + c) (hs : ∑ i, x i ≤ b) :
    ∃ D : ℝ, ((∃ i : ℕ, 0 < i ∧ i < m ∧ ∀ a b' : Fin m, a.val < i → i ≤ b'.val → x b' - x a ≤ -D) ∨ (∀ j, x j ≤ -D)) ∧
      ∀ j, |x j| ≤ |b| + 3 * (m : ℝ) ^ 2 * c + (m : ℝ) ^ 2 * D := by
  set X : ℕ → ℝ := fun i => if h : i < m then x ⟨i, h⟩ else 0 with hX
  have Xe : ∀ j : Fin m, X j.val = x j := fun j => by simp [hX, j.2]
  set f : ℕ → ℝ := fun i => Nat.casesOn i (-X 0) fun i => X i - X (i + 1) with hf
  obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image (Finset.range m) f ⟨0, Finset.mem_range.2 (by omega)⟩
  rw [Finset.mem_range] at hi0
  set D₀ := f i0 with hD
  have low : ∀ j, j < m → -((j : ℝ) + 1) * D₀ ≤ X j := by
    intro j
    induction j with
    | zero =>
      intro h
      have : -X 0 ≤ D₀ := hmax 0 (Finset.mem_range.2 h)
      simp; linarith
    | succ j ih =>
      intro h
      have h1 := ih (by omega)
      have : X j - X (j + 1) ≤ D₀ := hmax (j + 1) (Finset.mem_range.2 h)
      push_cast; linarith
  have hDc : 0 ≤ D₀ + c := by
    have : X 0 - X 1 ≤ D₀ := hmax 1 (Finset.mem_range.2 (by omega))
    have h2 := hx ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.le_def])
    rw [← Xe, ← Xe] at h2
    simp only at h2
    linarith
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have lowm : ∀ j : Fin m, -((m : ℝ) * (D₀ + c)) ≤ x j := fun j => by
    have h1 := low j.val j.2
    rw [Xe] at h1
    have h2 : ((j.val : ℝ) + 1) ≤ m := by exact_mod_cast j.2
    have h3 : ((j.val : ℝ) + 1) * (D₀ + c) ≤ m * (D₀ + c) := mul_le_mul_of_nonneg_right h2 hDc
    have h4 : 0 ≤ ((j.val : ℝ) + 1) * c := by positivity
    nlinarith
  refine ⟨D₀ - 2 * c, ?_, fun j => ?_⟩
  · rcases i0 with _ | i
    · right
      intro j
      have h1 := hx ⟨0, by omega⟩ j (by simp [Fin.le_def])
      rw [← Xe ⟨0, by omega⟩] at h1
      have : D₀ = -X 0 := rfl
      simp only at h1
      linarith
    · left
      refine ⟨i + 1, by omega, hi0, fun a b' ha hb => ?_⟩
      have h1 := hx ⟨i + 1, hi0⟩ b' (by simpa [Fin.le_def] using hb)
      have h2 := hx a ⟨i, by omega⟩ (by simp only [Fin.le_def]; omega)
      rw [← Xe ⟨i + 1, hi0⟩] at h1
      rw [← Xe ⟨i, by omega⟩] at h2
      have : D₀ = X i - X (i + 1) := rfl
      simp only at h1 h2
      linarith
  · have e : |b| + 3 * (m : ℝ) ^ 2 * c + (m : ℝ) ^ 2 * (D₀ - 2 * c) = |b| + (m : ℝ) ^ 2 * (D₀ + c) := by ring
    rw [e, abs_le]
    have hmm : (m : ℝ) * (D₀ + c) ≤ (m : ℝ) ^ 2 * (D₀ + c) := by
      refine mul_le_mul_of_nonneg_right ?_ hDc
      nlinarith
    constructor
    · have := lowm j
      have := abs_nonneg b
      linarith
    · have h1 : x j + ∑ i ∈ Finset.univ.erase j, x i = ∑ i, x i := Finset.add_sum_erase _ _ (Finset.mem_univ j)
      have h2 : ∑ i ∈ Finset.univ.erase j, -((m : ℝ) * (D₀ + c)) ≤ ∑ i ∈ Finset.univ.erase j, x i :=
        Finset.sum_le_sum fun i _ => lowm i
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      have h3 : ((m - 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      have h4 : ((m - 1 : ℕ) : ℝ) * ((m : ℝ) * (D₀ + c)) ≤ m * ((m : ℝ) * (D₀ + c)) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
      have := le_abs_self b
      nlinarith

end GeneralLinearForms.Proofs₂.EigenvectorDecay
