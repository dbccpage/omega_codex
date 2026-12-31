module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Relations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def fillExponent (w : ι → ℕ) (i₀ : ι) (W L : ℕ) (a : {j // j ≠ i₀} → Fin (L + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i =>
    if h : i = i₀ then W - ∑ j : {j // j ≠ i₀}, w j * (a j : ℕ) else (a ⟨i, h⟩ : ℕ)

theorem fillExponent_injective (w : ι → ℕ) (i₀ : ι) (W L : ℕ) : Function.Injective (fillExponent w i₀ W L) := by
  intro a b h
  funext j
  apply Fin.ext
  have hj := DFunLike.congr_fun h j.1
  simpa [fillExponent, j.2] using hj

theorem weight_fillExponent {w : ι → ℕ} {i₀ : ι} {W L : ℕ} (hi₀ : w i₀ = 1)
    (hW : ∑ j : {j // j ≠ i₀}, w j * L ≤ W) (a : {j // j ≠ i₀} → Fin (L + 1)) :
    ∑ i, w i * fillExponent w i₀ W L a i = W := by
  have hle : ∑ j : {j // j ≠ i₀}, w j * (a j : ℕ) ≤ W :=
    le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (a j).isLt)) hW
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀]
  have hrest : ∑ i : {i // i ≠ i₀}, w i * fillExponent w i₀ W L a i =
      ∑ j : {j // j ≠ i₀}, w j * (a j : ℕ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [fillExponent, j.2]
  have h0 : fillExponent w i₀ W L a i₀ = W - ∑ j : {j // j ≠ i₀}, w j * (a j : ℕ) := by
    simp [fillExponent]
  rw [hrest, h0, hi₀, one_mul]
  omega

theorem degree_fillExponent {w : ι → ℕ} {i₀ : ι} {W L : ℕ} (hw : ∀ i, 1 ≤ w i) (hi₀ : w i₀ = 1)
    (hW : ∑ j : {j // j ≠ i₀}, w j * L ≤ W) (a : {j // j ≠ i₀} → Fin (L + 1)) :
    ∑ i, fillExponent w i₀ W L a i ≤ W := by
  calc ∑ i, fillExponent w i₀ W L a i ≤ ∑ i, w i * fillExponent w i₀ W L a i :=
        Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hw i)
    _ = W := weight_fillExponent hi₀ hW a

theorem two_mul_rows_le (n r k C Q : ℕ) (hr : n + 2 ≤ r) (hk : 1 ≤ k) (hC : 1 ≤ C) :
    2 * (Q * (2 * (C * (r * k * (2 * Q * (3 * C * k * r) ^ n - 1) + 1)) + 1) ^ n) ≤
      (2 * Q * (3 * C * k * r) ^ n) ^ (r - 1) := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · simp
  obtain ⟨X, hX⟩ : ∃ X, X = 3 * C * k * r := ⟨_, rfl⟩
  rw [← hX]
  obtain ⟨S, hS⟩ : ∃ S, S = 2 * Q * X ^ n := ⟨_, rfl⟩
  rw [← hS]
  have hXpos : 0 < X := by
    rw [hX]
    have hC' : 0 < C := hC
    have hk' : 0 < k := hk
    have hr' : 0 < r := by omega
    positivity
  have hSpos : 0 < S := by
    rw [hS]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hQ) (pow_pos hXpos n)
  have hT : 2 * (C * (r * k * (S - 1) + 1)) + 1 ≤ X * S := by
    obtain ⟨s, hs⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel, hX]
    have hkr : 1 ≤ k * r := by simpa using Nat.mul_le_mul hk (show 1 ≤ r by omega)
    have hCkr : C ≤ C * (k * r) := Nat.le_mul_of_pos_right _ hkr
    nlinarith [Nat.zero_le (C * (k * r) * s)]
  calc 2 * (Q * (2 * (C * (r * k * (S - 1) + 1)) + 1) ^ n) ≤ 2 * (Q * (X * S) ^ n) := by
        gcongr
    _ = S ^ (n + 1) := by
        rw [mul_pow, pow_succ, hS]
        ring
    _ ≤ S ^ (r - 1) := Nat.pow_le_pow_right hSpos (by omega)

end AbcNumberFields.ThetaHeights.Relations
