import Gln.GaussianModel.Cohomology.Formula.Slices.SlopeBounds

noncomputable section
namespace GaussianCohomology.Formula.Slices
open Finset
variable {N : Type} [Ring N] [Norm N] [Neumann N] {A U V W : Submodule N N} {B : Subring N} {s t δ : ℝ} {x y e : N}

structure Maximises (B : Subring N) (x y : N) (t s δ : ℝ) (A V W : Submodule N N) : Prop where
  definable : Definable B W
  le : V ≤ W
  max (X) : Definable B X → V ≤ X → theta x y t A X - s * exc A X ≤ theta x y t A W - s * exc A W + δ

theorem Maximises.row (h : Maximises B x y t s δ U V W) (m : e ∈ B) (i : e * e = e) (a : Commute e x) (b : Commute e y) (u : e ∈ keeping U) (v : e ∈ keeping V)
    (w : e ∈ keeping W) : Maximises B x y t s δ (img U e) V W := ⟨h.definable, h.le, fun X d l => by
  have split {Y} (k : e ∈ keeping Y) : theta x y t U Y = theta x y t U (pre Y e) + theta x y t U (pre Y (1 - e)) ∧ exc U Y = exc U (pre Y e) + exc U (pre Y (1 - e)) := by
    have p {A} (a : e ∈ keeping A) : exc A Y = exc A (pre Y e) + exc A (pre Y (1 - e)) := by rw [relDim_split_idempotent i a k, relDim_img_eq_relDim_pre, relDim_img_eq_relDim_pre]
    exact ⟨by unfold theta; rw [p (keeping_img u a), p (keeping_img u b)]; ring, p u⟩
  have p := h.max _ ((d.pre m).inf (h.definable.pre (sub_mem (one_mem _) m))) fun u n => ⟨l (v u n), h.le (sub_mem (one_mem _) v u n)⟩
  have q := split (Y := pre X e ⊓ pre W (1 - e)) fun u n => by simpa [mul_assoc, mul_sub, i] using n.1
  rw [show pre (pre X e ⊓ pre W (1 - e)) e = pre X e by ext; simp [mul_assoc, mul_sub, i],
    show pre (pre X e ⊓ pre W (1 - e)) (1 - e) = pre W (1 - e) by ext; simp [mul_assoc, mul_sub, sub_mul, i]] at q
  rw [q.1, q.2, (split w).1, (split w).2] at p
  simp only [theta_img a b, relDim_img_eq_relDim_pre]; linarith⟩

variable (h : Summands B x y) (a : Definable B A) (v : Definable B V) (t0 : 0 ≤ t) (t1 : t ≤ 1) {m : ℕ} {W : ℕ → Submodule N N}
include h a v

include t0 t1 in
theorem sum_maximisers (pos : 0 < m) (max : ∀ k : ℕ, Maximises B x y t (k / m - 1) δ A V (W k)) :
    |∑ k ∈ range (2 * m), exc A (W k) - m * (theta x y t A V + exc A V)| ≤ exc A V + (2 * m + 1) * m * δ := by
  have m0 : (0 : ℝ) < m := mod_cast pos
  let H (k : ℕ) (X) := m * theta x y t A X - (k - m) * exc A X
  have top (k X) (d : Definable B X) (l : V ≤ X) : H k X ≤ H k (W k) + m * δ := by have := (max k).max X d l; field_simp at this; simp only [H]; linarith
  have sum (n : ℕ) : H 0 (W 0) - H n (W n) - n * m * δ ≤ ∑ k ∈ range n, exc A (W k) ∧
      ∑ k ∈ range n, exc A (W k) + exc A (W n) ≤ H 0 (W 0) - H n (W n) + n * m * δ + exc A V := by
    induction n with
    | zero => simpa using relDim_mono le_rfl (max 0).le
    | succ n k =>
      have p := top n _ (max (n + 1)).definable (max _).le
      have q := top (n + 1) _ (max n).definable (max _).le
      simp only [H, sum_range_succ] at p q k ⊢; push_cast at p q k ⊢; constructor <;> linarith [k.1, k.2]
  have first := top 0 V v le_rfl
  have last := top (2 * m) ⊤ .top le_top
  have p := (abs_le.1 (h.abs_le (a.inf (max 0).definable) t0 t1 V)).1
  have q := (abs_le.1 (h.abs_le a t0 t1 (W (2 * m)))).2
  have e := relDim_inf A (W 0) V
  rw [inf_eq_right.2 (max 0).le] at e
  rw [show H (2 * m) ⊤ = 0 by simp [H, theta, relDim_of_le]] at last
  obtain ⟨lo, hi⟩ := sum (2 * m)
  simp only [H, e, h.split a (max 0).definable v (max 0).le t] at first last lo hi ⊢; push_cast at first last lo hi
  rw [abs_le]; constructor <;> nlinarith [relDim_nonneg₃ A (W (2 * m)), relDim_nonneg₃ A V]

theorem le_sum_maximisers {l : ℕ} (pos : 0 < l) (max : ∀ k : ℕ, Maximises B x y t (k / ↑(l * l) - 1) δ A V (W k)) {X} (d : Definable B X) (lo : V ≤ X) :
    l * l * (theta x y t A V - 2 * δ) + l * theta x y t A X - exc A V ≤ ∑ k ∈ range (2 * (l * l)), theta x y t A (W k) := by
  have l0 : (0 : ℝ) < l := mod_cast pos
  have low (k) (m : k ∈ range (l * l)) : theta x y t A V - δ ≤ theta x y t A (W k) := by
    have : (k : ℝ) / ↑(l * l) ≤ 1 := div_le_one_of_le₀ (mod_cast (mem_range.1 m).le) (by positivity)
    nlinarith [(max k).max V v le_rfl, relDim_mono (le_refl A) (max k).le]
  have high (k : ℕ) (Y) (d : Definable B Y) (lo : V ≤ Y) : theta x y t A Y - k / (l * l) * exc A Y - δ ≤ theta x y t A (W (l * l + k)) := by
    have := (max (l * l + k)).max Y d lo
    rw [show (↑(l * l + k) / ↑(l * l) - 1 : ℝ) = k / (l * l) by push_cast; field_simp; ring] at this
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k / (l * l)) (relDim_nonneg₃ A (W (l * l + k)))]
  have mid (k) (m : k ∈ range l) : theta x y t A X - exc A V / l ≤ theta x y t A (W (l * l + k)) + δ := by
    have : k / (l * l) * exc A X ≤ l / (l * l) * exc A V := by gcongr; exacts [relDim_nonneg₃ .., (mem_range.1 m).le]
    rw [show l / (l * l) * exc A V = exc A V / l by field_simp] at this
    linarith [high k X d lo]
  have p := sum_le_sum low
  have q := (sum_le_sum mid).trans (sum_le_sum_of_subset_of_nonneg (range_mono l.le_mul_self) fun k _ _ => by
    have := high k ⊤ .top le_top
    rw [show theta x y t A ⊤ = 0 by simp [theta, relDim_of_le], relDim_of_le le_top] at this; linarith)
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_mul] at p q
  rw [mul_sub, mul_div_cancel₀ _ l0.ne'] at q
  rw [two_mul (l * l), sum_range_add]; linarith

end GaussianCohomology.Formula.Slices
