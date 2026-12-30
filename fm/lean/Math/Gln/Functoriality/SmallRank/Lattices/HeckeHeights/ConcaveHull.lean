import Gln.Functoriality.SmallRank.Lattices.HeckeHeights.Statement

namespace CellEstimates.ExpPolynomialsAndLatticeHeights
open Set

def IsConcaveSeq (n : ℕ) (c : ℕ → ℝ) : Prop := ∀ k, k + 2 ≤ n → c k + c (k + 2) ≤ 2 * c (k + 1)

variable {n : ℕ} {d c P : ℕ → ℝ}

lemma hull_le (hm : ∀ k ≤ n, d k ≤ c k) (hc : IsConcaveSeq n c) {j : ℕ} (hj : j ≤ n) :
    hull n d j ≤ c j := by
  refine csInf_le ⟨d j, ?_⟩ ⟨c, hm, hc, rfl⟩
  rintro x ⟨c', h1, _, rfl⟩; exact h1 j hj

lemma le_hull_of {j : ℕ} {y : ℝ}
    (h : ∀ c : ℕ → ℝ, (∀ k ≤ n, d k ≤ c k) → IsConcaveSeq n c → y ≤ c j) : y ≤ hull n d j := by
  refine le_csInf ⟨_, fun _ => ∑ k ∈ Finset.range (n + 1), |d k|, ?_, ?_, rfl⟩ ?_
  · intro k hk
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |d k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega)))
  · intro k _; simp only; linarith
  · rintro x ⟨c, h1, h2, rfl⟩; exact h c h1 h2

lemma le_hull {j : ℕ} (hj : j ≤ n) : d j ≤ hull n d j := le_hull_of fun _ h _ => h j hj

lemma concave_hull : IsConcaveSeq n (hull n d) := by
  intro k hk
  have : (hull n d k + hull n d (k + 2)) / 2 ≤ hull n d (k + 1) := le_hull_of fun c h1 h2 => by
    have := hull_le h1 h2 (j := k) (by omega)
    have := hull_le h1 h2 hk
    have := h2 k hk
    linarith
  linarith

lemma concave_update_sub (hP : IsConcaveSeq n P) (j : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i, j = i + 1 → j < n → 2 * ε ≤ 2 * P (i + 1) - P i - P (i + 2)) :
    IsConcaveSeq n (fun k => if k = j then P k - ε else P k) := by
  intro k hk
  have := hP k hk
  by_cases h1 : k + 1 = j
  · have := h k h1.symm (by omega)
    simp only [if_pos h1, if_neg (show k ≠ j by omega), if_neg (show k + 2 ≠ j by omega)]
    linarith
  · simp only [if_neg h1]
    split_ifs <;> linarith

lemma hull_vertex {j : ℕ} (hj : j ≤ n) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i, j = i + 1 → j < n → 2 * ε ≤ 2 * hull n d (i + 1) - hull n d i - hull n d (i + 2)) :
    hull n d j = d j := by
  refine le_antisymm ?_ (le_hull hj)
  by_contra hlt
  push Not at hlt
  have hε' : 0 < min ε (hull n d j - d j) := lt_min hε (by linarith)
  have h1 := concave_update_sub (concave_hull (n := n) (d := d)) j hε'.le (fun i hi hn => by
    have := h i hi hn
    have := min_le_left ε (hull n d j - d j)
    linarith)
  have h2 := hull_le (d := d) (fun k hk => by
    have := min_le_right ε (hull n d j - d j)
    have := le_hull (d := d) hk
    split_ifs with hh
    · subst hh; linarith
    · linarith) h1 hj
  simp only [if_true] at h2
  linarith

lemma hull_zero : hull n d 0 = d 0 := hull_vertex (Nat.zero_le _) one_pos fun i hi => by omega

lemma hull_top : hull n d n = d n := hull_vertex le_rfl one_pos fun i _ hi => by omega

lemma slope_anti (hP : IsConcaveSeq n P) {a b : ℕ} (hab : a ≤ b) (hb : b + 1 ≤ n) :
    P (b + 1) - P b ≤ P (a + 1) - P a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    have := ih (by omega)
    have := hP b (by omega)
    linarith

lemma isConcaveSeq_key (hP : IsConcaveSeq n P) {i a : ℕ} (ha : a ≤ i) (m : ℕ) (hm : i + 1 + (m + 1) ≤ n) :
    P a + P (i + 1 + (m + 1)) - P (i + 1) ≤
      P (a + (m + 1)) - (2 * P (i + 1) - P i - P (i + 2)) := by
  induction m with
  | zero =>
    have := slope_anti hP ha (by omega)
    simp only [zero_add]
    linarith
  | succ m ih =>
    have h1 := ih (by omega)
    have h2 := slope_anti hP (a := a + (m + 1)) (b := i + 1 + (m + 1)) (by omega) (by omega)
    have e1 : i + 1 + (m + 1 + 1) = i + 1 + (m + 1) + 1 := by ring
    have e2 : a + (m + 1 + 1) = a + (m + 1) + 1 := by ring
    rw [e1, e2]; linarith

lemma lower_of_slope {s : ℝ} (a m : ℕ) (h : ∀ k, a ≤ k → k < a + m → s ≤ P (k + 1) - P k) :
    P a + m * s ≤ P (a + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := ih fun k h1 h2 => h k h1 (by omega)
    have := h (a + m) (by omega) (by omega)
    rw [← add_assoc]; push_cast; linarith

lemma upper_of_slope {s : ℝ} (a m : ℕ) (h : ∀ k, a ≤ k → k < a + m → P (k + 1) - P k ≤ s) :
    P (a + m) ≤ P a + m * s := by
  have := lower_of_slope (P := fun k => -P k) (s := -s) a m fun k h1 h2 => by
    have := h k h1 h2; linarith
  linarith

lemma term_nonneg (hP : IsConcaveSeq n P) (h0 : P 0 = 0) {j : ℕ} (hj : j < n) :
    0 ≤ P j - j * P n / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := lower_of_slope (P := P) 0 j fun k _ h2 => slope_anti hP (a := k) (b := j) (by omega) hj
  have h2 := upper_of_slope (P := P) j (n - j) fun k h1 h2 => slope_anti hP h1 (by omega)
  rw [zero_add, h0] at h1
  rw [show j + (n - j) = n by omega, Nat.cast_sub hj.le] at h2
  have h3 : (0 : ℝ) ≤ n - j := by rw [sub_nonneg]; exact_mod_cast hj.le
  have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [sub_nonneg, div_le_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_le_mul_of_nonneg_left h1 h3]

lemma term_le (hP : IsConcaveSeq n P) (h0 : P 0 = 0) {Γ : ℝ} (hΓ : 0 ≤ Γ)
    (h : ∀ i, i + 2 ≤ n → 2 * P (i + 1) - P i - P (i + 2) ≤ Γ) {j : ℕ} (hj : j < n) :
    P j - j * P n / n ≤ n ^ 2 * Γ := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := upper_of_slope (P := P) 0 j fun k _ h2 =>
    slope_anti hP (a := 0) (b := k) (by omega) (by omega)
  have h2 : ∀ k, k < n → P (0 + 1) - P 0 - k * Γ ≤ P (k + 1) - P k := by
    intro k hk
    have := lower_of_slope (P := fun k => P (k + 1) - P k) (s := -Γ) 0 k fun i _ hi => by
      have := h i (by omega); linarith
    simp only [zero_add] at this ⊢; linarith
  have h3 := lower_of_slope (P := P) (s := P (0 + 1) - P 0 - n * Γ) 0 n fun k _ hk => by
    have h4 := h2 k (by omega)
    have h5 : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    nlinarith
  simp only [zero_add, h0] at h1 h3
  have h4 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h5 : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  have h6 : (j : ℝ) * (P 1 - 0 - n * Γ) ≤ j * P n / n := by
    rw [le_div_iff₀ hn]; nlinarith [mul_le_mul_of_nonneg_left h3 h4]
  nlinarith [mul_le_mul_of_nonneg_right h5 (mul_nonneg hn.le hΓ)]

end CellEstimates.ExpPolynomialsAndLatticeHeights
