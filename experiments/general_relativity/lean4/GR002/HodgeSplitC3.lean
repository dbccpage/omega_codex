import GR002.LinearEnergy

/-!
# Hodge Split `ℓ¹` Inflation Ratio on `Rat³` (Global Supremum `7/3`)

Evaluates the Hodge-decomposition `ℓ¹` split ratio
`R_split(w) = (‖exact_comp w‖₁ + ‖harmonic w‖₁) / ‖w‖₁` on `Rat³` at the three
standard basis vectors (`7/3`) and on constant nonzero vectors (`1`), proves
that `mean (d0 w) = 0`, and establishes the global `ℓ¹` upper bound
`‖exact_comp w‖₁ + ‖harmonic w‖₁ ≤ (7/3) ‖w‖₁` and global supremum
`R_split(w) ≤ 7/3` for all `w ≠ (0, 0, 0)` (attained at `(1, 0, 0)`).

AuthorityEffect: None.
-/

namespace GR002.HodgeSplitC3

open GR002.LinearEnergy (rat_abs_add_le rat_abs_mul)

def d0 (w : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (-w.1 + w.2.1, -w.2.1 + w.2.2, -w.2.2 + w.1)

def mean (w : Rat × Rat × Rat) : Rat :=
  (w.1 + w.2.1 + w.2.2) / 3

def harmonic (w : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (mean w, mean w, mean w)

def exact_comp (w : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (w.1 - mean w, w.2.1 - mean w, w.2.2 - mean w)

def l1_norm (w : Rat × Rat × Rat) : Rat :=
  Rat.abs w.1 + Rat.abs w.2.1 + Rat.abs w.2.2

def R_split (w : Rat × Rat × Rat) : Rat :=
  (l1_norm (exact_comp w) + l1_norm (harmonic w)) / l1_norm w

theorem mean_d0_zero (w : Rat × Rat × Rat) :
    mean (d0 w) = 0 := by
  dsimp [mean, d0]
  grind

theorem e0_split_inflation :
    R_split (1, 0, 0) = 7 / 3 := by
  dsimp [R_split, exact_comp, harmonic, mean, l1_norm, Rat.abs]
  grind

theorem e1_split_inflation :
    R_split (0, 1, 0) = 7 / 3 := by
  dsimp [R_split, exact_comp, harmonic, mean, l1_norm, Rat.abs]
  grind

theorem e2_split_inflation :
    R_split (0, 0, 1) = 7 / 3 := by
  dsimp [R_split, exact_comp, harmonic, mean, l1_norm, Rat.abs]
  grind

theorem nonzero_equal_ratio (s : Rat) (hs : s ≠ 0) :
    (3 * Rat.abs s) / (3 * Rat.abs s) = 1 := by
  have hne : 3 * Rat.abs s ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h3 | habs
    · exact (by decide : (3 : Rat) ≠ 0) h3
    · exact hs (Rat.abs_eq_zero_iff.mp habs)
  rw [Rat.div_def, Rat.mul_inv_cancel _ hne]

theorem const_split_inflation (s : Rat) (hs : s ≠ 0) :
    R_split (s, s, s) = 1 := by
  have hmean : mean (s, s, s) = s := by
    dsimp [mean]
    grind
  have hexact : exact_comp (s, s, s) = (0, 0, 0) := by
    dsimp [exact_comp]
    rw [hmean]
    apply Prod.ext
    · grind
    · apply Prod.ext <;> grind
  have hl1_exact : l1_norm (exact_comp (s, s, s)) = 0 := by
    rw [hexact]
    dsimp [l1_norm, Rat.abs]
    grind
  have hl1_harm : l1_norm (harmonic (s, s, s)) = 3 * Rat.abs s := by
    dsimp [harmonic, l1_norm]
    rw [hmean]
    grind
  have hl1_w : l1_norm (s, s, s) = 3 * Rat.abs s := by
    dsimp [l1_norm]
    grind
  dsimp [R_split]
  rw [hl1_exact, hl1_harm, hl1_w, Rat.zero_add]
  exact nonzero_equal_ratio s hs

private theorem abs_two_thirds : Rat.abs (2 / 3 : Rat) = 2 / 3 := by
  dsimp [Rat.abs]; split <;> grind

private theorem abs_neg_one_third : Rat.abs (-1 / 3 : Rat) = 1 / 3 := by
  dsimp [Rat.abs]; split <;> grind

private theorem abs_one_third : Rat.abs (1 / 3 : Rat) = 1 / 3 := by
  dsimp [Rat.abs]; split <;> grind

private theorem abs_sub_mean_le (x y z : Rat) :
    Rat.abs (x - (x + y + z) / 3) ≤
      (2 / 3 : Rat) * Rat.abs x + (1 / 3 : Rat) * Rat.abs y + (1 / 3 : Rat) * Rat.abs z := by
  have heq : x - (x + y + z) / 3 =
      (2 / 3 : Rat) * x + ((-1 / 3 : Rat) * y + (-1 / 3 : Rat) * z) := by grind
  rw [heq]
  have h1 := rat_abs_add_le ((2 / 3 : Rat) * x) ((-1 / 3 : Rat) * y + (-1 / 3 : Rat) * z)
  have h2 := rat_abs_add_le ((-1 / 3 : Rat) * y) ((-1 / 3 : Rat) * z)
  rw [rat_abs_mul, abs_two_thirds] at h1
  rw [rat_abs_mul, rat_abs_mul, abs_neg_one_third] at h2
  grind

private theorem l1_harmonic_le (w : Rat × Rat × Rat) :
    l1_norm (harmonic w) ≤ l1_norm w := by
  dsimp [l1_norm, harmonic, mean]
  have hmul : (w.1 + w.2.1 + w.2.2) / 3 = (1 / 3 : Rat) * (w.1 + w.2.1 + w.2.2) := by grind
  rw [hmul, rat_abs_mul, abs_one_third]
  have h1 := rat_abs_add_le (w.1 + w.2.1) w.2.2
  have h2 := rat_abs_add_le w.1 w.2.1
  grind

/-- Global `ℓ¹` bound on `Rat³`: `‖exact_comp w‖₁ + ‖harmonic w‖₁ ≤ (7/3) ‖w‖₁`. -/
theorem hodge_split_global_l1_bound (w : Rat × Rat × Rat) :
    l1_norm (exact_comp w) + l1_norm (harmonic w) ≤ (7 / 3 : Rat) * l1_norm w := by
  have h1 := abs_sub_mean_le w.1 w.2.1 w.2.2
  have h2 := abs_sub_mean_le w.2.1 w.1 w.2.2
  have h3 := abs_sub_mean_le w.2.2 w.1 w.2.1
  have hm2 : w.2.1 - (w.1 + w.2.1 + w.2.2) / 3 = w.2.1 - (w.2.1 + w.1 + w.2.2) / 3 := by grind
  have hm3 : w.2.2 - (w.1 + w.2.1 + w.2.2) / 3 = w.2.2 - (w.2.2 + w.1 + w.2.1) / 3 := by grind
  rw [← hm2] at h2
  rw [← hm3] at h3
  have hh := l1_harmonic_le w
  dsimp [l1_norm, exact_comp, mean] at h1 h2 h3 hh ⊢
  grind

private theorem l1_norm_pos_of_ne_zero {w : Rat × Rat × Rat} (hw : w ≠ (0, 0, 0)) :
    0 < l1_norm w := by
  have h01 : 0 ≤ Rat.abs w.1 := Rat.abs_nonneg
  have h02 : 0 ≤ Rat.abs w.2.1 := Rat.abs_nonneg
  have h03 : 0 ≤ Rat.abs w.2.2 := Rat.abs_nonneg
  have hnn : 0 ≤ l1_norm w := by dsimp [l1_norm]; grind
  have hne : l1_norm w ≠ 0 := by
    intro hl1
    dsimp [l1_norm] at hl1
    have ha1 : Rat.abs w.1 = 0 := by grind
    have ha2 : Rat.abs w.2.1 = 0 := by grind
    have ha3 : Rat.abs w.2.2 = 0 := by grind
    have hw1 : w.1 = 0 := Rat.abs_eq_zero_iff.mp ha1
    have hw2 : w.2.1 = 0 := Rat.abs_eq_zero_iff.mp ha2
    have hw3 : w.2.2 = 0 := Rat.abs_eq_zero_iff.mp ha3
    apply hw
    apply Prod.ext
    · exact hw1
    · apply Prod.ext
      · exact hw2
      · exact hw3
  exact Rat.lt_of_le_of_ne hnn hne.symm

/-- Global supremum upper bound on `Rat³ \ {0}`: `R_split w ≤ 7 / 3`. -/
theorem hodge_split_global_ratio_le (w : Rat × Rat × Rat) (hw : w ≠ (0, 0, 0)) :
    R_split w ≤ 7 / 3 := by
  have hpos : 0 < l1_norm w := l1_norm_pos_of_ne_zero hw
  have hne : l1_norm w ≠ 0 := by grind
  have hbd := hodge_split_global_l1_bound w
  have hmul : R_split w * l1_norm w = l1_norm (exact_comp w) + l1_norm (harmonic w) := by
    dsimp [R_split]
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.mul_one]
  by_cases hle : R_split w ≤ 7 / 3
  · exact hle
  · have hgt : (7 / 3 : Rat) < R_split w := Rat.not_le.mp hle
    have hdiff : 0 < (R_split w - (7 / 3 : Rat)) * l1_norm w :=
      Rat.mul_pos (by grind) hpos
    have hexp : (R_split w - (7 / 3 : Rat)) * l1_norm w =
        (l1_norm (exact_comp w) + l1_norm (harmonic w)) - (7 / 3 : Rat) * l1_norm w := by
      rw [← hmul]
      grind
    rw [hexp] at hdiff
    exact False.elim (by grind)

/-- The global bound `7 / 3` on `Rat³ \ {0}` is attained at `(1, 0, 0)`. -/
theorem hodge_split_global_supremum_attained :
    (∀ w : Rat × Rat × Rat, w ≠ (0, 0, 0) → R_split w ≤ 7 / 3) ∧
      R_split (1, 0, 0) = 7 / 3 :=
  ⟨hodge_split_global_ratio_le, e0_split_inflation⟩

end GR002.HodgeSplitC3
