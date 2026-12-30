import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.LatticeCount
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Product
import Mathlib.Data.Int.Star
import Mathlib.Data.Pi.Interval

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Cartan
open Matrix Chevalley
variable {ι : Type} [Fintype ι] [DecidableEq ι] (C : Cartan ι) {μ : ι → ℤ}

def IsSmall (μ : ι → ℤ) : Prop := μ ≠ 0 ∧ ∀ α : C.Root, 2 ≤ μ ⬝ᵥ α.co → μ = α.wt

theorem span_isSmall (μ) : μ ∈ Submodule.span ℤ {μ | C.IsSmall μ} := by
  let N (μ : ι → ℤ) := ∑ β : C.Root, (μ ⬝ᵥ β.co) ^ 2
  have pos {μ} (ne : μ ≠ 0) : 0 < N μ := have ⟨i, h⟩ := Function.ne_iff.1 ne
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨C.simple i, by simpa [sq_pos_iff] using h⟩
  induction e : (N μ).toNat using Nat.strong_induction_on generalizing μ with | _ k ih
  obtain rfl | ne := eq_or_ne μ 0
  · exact zero_mem _
  by_cases! h : ∀ α : C.Root, 2 ≤ μ ⬝ᵥ α.co → μ = α.wt
  · exact Submodule.subset_span ⟨ne, h⟩
  obtain ⟨α, l, ne⟩ := h
  have q (k : ℤ) : N (μ - k • α.wt) = N μ + k * (N (μ - α.wt) - N μ + (k - 1) * N α.wt) := by
    simp only [N, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by simp; ring
  have r : N (α.refl.wt μ) = N μ := (Fintype.sum_bijective _ (MulAction.bijective α.refl) _ _ (by simp)).symm
  rw [Root.refl_wt, q, add_eq_left, mul_eq_zero, or_iff_right (by omega)] at r
  have p := pos (sub_ne_zero.2 ne)
  have p' := pos α.wt_ne_zero
  have : N (μ - α.wt) + N α.wt ≤ N μ := by nlinarith
  simpa using add_mem (ih _ (by omega) (μ - α.wt) rfl) (ih _ (by omega) α.wt rfl)

namespace IsSmall
variable {C} (h : C.IsSmall μ) (i : ι)
include h

theorem neg : C.IsSmall (-μ) := ⟨neg_ne_zero.2 h.1, fun α l => by simp [h.2 (-α) (by simpa using l)]⟩
theorem wt (w : C.Weyl) : C.IsSmall (w.wt μ) := ⟨by simpa using h.1, fun α l => by simp [h.2 (w⁻¹ • α) (by simpa [Weyl.wt_dot] using l)]⟩
theorem eq_iff : μ = C.A i ↔ 2 ≤ μ i := ⟨by simp +contextual, by simpa using h.2 (C.simple i)⟩
theorem le_two : μ i ≤ 2 := (le_total _ 2).elim id fun l => by simp [(h.eq_iff i).2 l]
theorem neg_two_le : -2 ≤ μ i := neg_le.1 (h.neg.le_two i)
theorem eq_neg_iff : μ = -C.A i ↔ μ i ≤ -2 := by rw [← neg_eq_iff_eq_neg, h.neg.eq_iff, Pi.neg_apply, le_neg]

theorem sub_iff : C.IsSmall (μ - C.A i) ↔ μ i = 1 := by
  refine ⟨fun k => ?_, fun e => by simpa [Root.refl_wt, e] using h.wt (C.s i)⟩
  have p := mt (h.eq_iff i).2 (sub_ne_zero.1 k.1)
  have q := mt (k.eq_neg_iff i).2 (by simpa using h.1)
  simp at q; omega

theorem add_iff : C.IsSmall (μ + C.A i) ↔ μ i = -1 := by
  rw [← neg_eq_iff_eq_neg, ← Pi.neg_apply, ← h.neg.sub_iff, ← neg_add']
  exact ⟨neg, fun k => by simpa only [neg_neg] using k.neg⟩

theorem ne_sub (k) : μ ≠ C.A i - C.A k := fun e => (C.simple k).wt_ne_zero <| by
  obtain rfl | ne := eq_or_ne k i
  · exact (h.1 (by simpa using e)).elim
  · simpa [e] using (h.eq_iff i).2 (by simpa [e] using C.finite.offDiag_nonpos k i ne)
end IsSmall

namespace Standard
open Classical

abbrev Small := {μ // C.IsSmall μ}
abbrev Short := {i // C.IsSmall (C.A i)}

instance : Fintype (Small C) :=
  ((Set.finite_Icc (-2 : ι → ℤ) 2).subset (t := {μ | C.IsSmall μ}) fun _ h => ⟨h.neg_two_le, h.le_two⟩).fintype
instance : Fintype (Short C) := .ofFinite _

def wt : Small C ⊕ Short C → ι → ℤ := Sum.elim (·.1) 0

def op (i : ι) (δ : ι → ℤ) : Matrix (Small C ⊕ Short C) (Small C ⊕ Short C) ℤ :=
  fromBlocks (of fun μ κ => if μ.1 = κ.1 + δ then 1 else 0) (of fun μ j => if μ.1 = δ then |C.A i j| else 0)
    (of fun j κ => if j.1 = i then if κ.1 = -δ then 1 else 0 else 0) 0

theorem homog_op (i δ) : Homog (wt C) δ (op C i δ) := by rintro (a | a) (b | b) <;> simp +contextual [op, wt]

theorem sum_val {X : Type} [DecidableEq X] {p : X → Prop} [Fintype {x // p x}] (x : X) (f : {x // p x} → ℤ) :
    ∑ y : {x // p x}, (if y.1 = x then f y else 0) = if h : p x then f ⟨x, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨x, h⟩] <;> simp +contextual
  · exact Finset.sum_eq_zero fun y _ => by simp [show y.1 ≠ x from fun e => h (e ▸ y.2)]

theorem A_inj {i k} : C.A i = C.A k ↔ i = k := (Root.wt_injective.comp (simple_injective (C := C))).eq_iff

variable {C} in
theorem A_symm {i k} (p : C.IsSmall (C.A i)) (q : C.IsSmall (C.A k)) : C.A i k = C.A k i := by
  obtain rfl | ne := eq_or_ne i k
  · rfl
  have no (i k) : C.A i ≠ -C.A k := fun e => (C.A_reg_pos i).not_gt (by simpa [e] using C.A_reg_pos k)
  have := mt (p.eq_neg_iff k).2 (no i k); have := mt (q.eq_neg_iff i).2 (no k i)
  have := C.finite.offDiag_nonpos i k ne; have := C.finite.offDiag_nonpos k i ne.symm; have := C.finite.zero_comm i k
  omega

theorem mul_small (i k δ ε) (s : C.IsSmall (-ε) → C.IsSmall (C.A k)) (μ κ : Small C) : (op C i δ * op C k ε) (.inl μ) (.inl κ) =
    if μ.1 = κ.1 + ε + δ then (if C.IsSmall (κ.1 + ε) then 1 else 0) + if κ.1 = -ε then |C.A i k| else 0 else 0 := by
  simp only [op, fromBlocks_multiply, fromBlocks_apply₁₁]
  simp only [Matrix.add_apply, mul_apply, of_apply, mul_ite, mul_one, mul_zero, sum_val]
  by_cases e : κ.1 = -ε
  · simp [e, sum_val, s (e ▸ κ.2), show ¬C.IsSmall 0 from (·.1 rfl)]
  · simp [e, sum_val]; split_ifs <;> rfl

theorem lie_op (i k) : op C i (C.A i) * op C k (-C.A k) - op C k (-C.A k) * op C i (C.A i) = if i = k then diagonal (wt C · i) else 0 := by
  ext a b
  rw [show (if i = k then diagonal (wt C · i) else 0) a b = if i = k ∧ a = b then wt C a i else 0 by by_cases e : i = k <;> simp [e, diagonal_apply]]
  obtain (⟨μ, p⟩ | j) := a <;> obtain (⟨κ, q⟩ | l) := b
  · rw [Matrix.sub_apply, mul_small _ _ _ _ _ (by simp), mul_small _ _ _ _ _ fun h => by simpa using h.neg, add_right_comm κ (C.A i)]
    simp only [← sub_eq_add_neg, neg_neg, q.sub_iff, q.add_iff, q.eq_iff, q.eq_neg_iff]
    obtain rfl | ne := eq_or_ne i k
    · have := q.le_two i; have := q.neg_two_le i
      by_cases e : μ = κ <;> simp [e, wt]; omega
    by_cases e : μ = κ - C.A k + C.A i
    swap; simp [e, ne]
    have h₁ := (p.sub_iff i).symm.trans (.trans (by simp [e]) (q.sub_iff k))
    have h₂ := (p.add_iff k).symm.trans (.trans (by rw [e]; abel_nf) (q.add_iff i))
    have h₃ := (p.eq_iff i).symm.trans (.trans (by simp [e, sub_eq_zero]) (q.eq_iff k))
    have h₄ := (p.eq_neg_iff k).symm.trans (.trans (by constructor <;> intro f; exacts [by linear_combination f - e, by linear_combination f + e]) (q.eq_neg_iff i))
    have b₁ := p.le_two i; have b₂ := p.neg_two_le k; have := q.le_two k; have := q.neg_two_le i
    have a₁ := C.finite.offDiag_nonpos i k ne; have a₂ := C.finite.offDiag_nonpos k i ne.symm; have := C.finite.zero_comm i k
    simp only [e, ne, Pi.add_apply, Pi.sub_apply, A_self, abs_of_nonpos a₁, abs_of_nonpos a₂, false_and, ↓reduceIte] at h₁ h₂ h₃ h₄ b₁ b₂ ⊢
    omega
  all_goals simp only [op, fromBlocks_multiply, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, Matrix.sub_apply, mul_apply, of_apply, mul_ite, mul_one, mul_zero, sum_val]
  · simp [neg_add_eq_sub, ← sub_eq_add_neg, p.ne_sub]
  · have h₁ : κ + -C.A k ≠ -C.A i := fun e => q.ne_sub k i (by linear_combination e)
    have h₂ : κ + C.A i ≠ C.A k := fun e => q.ne_sub k i (by linear_combination e)
    simp [h₁, h₂]
  · obtain rfl | ne := eq_or_ne i k
    · simp [wt, show C.IsSmall (-C.A i) ↔ C.IsSmall (C.A i) from ⟨fun h => by simpa using h.neg, .neg⟩]
    · simp [A_inj, ne, ne.symm]

theorem dvd_op (i δ) (h : δ = C.A i ∨ δ = -C.A i) (k a b) : (k.factorial : ℤ) ∣ (op C i δ ^ k) a b := by
  by_cases z : (op C i δ ^ k) a b = 0
  · simp [z]
  obtain l | l := le_or_gt k 1
  · simp [Nat.factorial_eq_one.2 l]
  have e := congr_fun ((homog_op C i δ).pow k a b z) i
  have e : wt C a i - wt C b i = k * 2 ∨ wt C a i - wt C b i = -(k * 2) :=
    h.imp (fun h => by simpa [h, nsmul_eq_mul] using e) fun h => by simpa [h, nsmul_eq_mul] using e
  have bound (a) : -2 ≤ wt C a i ∧ wt C a i ≤ 2 := by obtain a | a := a; exacts [⟨a.2.neg_two_le i, a.2.le_two i⟩, by simp [wt]]
  have p := bound a; have q := bound b
  obtain rfl : k = 2 := by omega
  obtain a | a := a <;> obtain b | b := b <;> simp only [wt, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply] at e p q <;> try omega
  have : ¬C.IsSmall (b.1 + δ) := by obtain rfl | rfl := h <;> simp only [← sub_eq_add_neg, b.2.add_iff, b.2.sub_iff] <;> omega
  rw [sq, mul_small _ _ _ _ _ fun s => by obtain rfl | rfl := h; exacts [by simpa using s.neg, by simpa using s]]
  simp [this]; split_ifs <;> simp

def form : Matrix (Short C) (Short C) ℤ := of fun i j => |C.A i j|

theorem posDef_form : (form C).PosDef := by
  refine .of_dotProduct_mulVec_pos (by ext i j; simp [form, A_symm i.2 j.2]) fun x ne => ?_
  obtain ⟨c, p, e⟩ : 2 ∈ C.cone := C.sum_pos_roots ▸ sum_mem fun α m => Root.Pos.mem_cone (by simpa using m)
  have row (i : ι) (s : Finset ι) (m : i ∈ s) : 2 ≤ ∑ j ∈ s, c j * C.A j i := (congr_fun e i).trans_le <|
    Finset.sum_le_sum_of_subset_of_nonneg (N := ℤᵒᵈ) s.subset_univ fun j _ h => mul_nonpos_of_nonneg_of_nonpos (α := ℤ) (p j) (C.finite.offDiag_nonpos j i (by grind))
  have pos (i) : (0 : ℚ) < c i := by have := row i {i} (by simp); simp at this ⊢; omega
  let t (i j : Short C) : ℚ := x i ^ 2 / c i * (c j * C.A j i)
  have t0 : 0 < ∑ i, ∑ j, t i j := by
    have (i : Short C) : (0 : ℚ) < ∑ j : Short C, (c j * C.A j i : ℚ) := by
      exact_mod_cast two_pos.trans_le ((row i (.map (.subtype _) (.univ : Finset (Short C))) (by simp [i.2])).trans_eq (Finset.sum_map ..))
    obtain ⟨i, h⟩ := Function.ne_iff.1 ne
    simp only [t, ← Finset.mul_sum]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (div_nonneg (sq_nonneg _) (pos i).le) (this i).le) ⟨i, by simp, mul_pos (div_pos (by simpa [sq_pos_iff]) (pos i)) (this i)⟩
  have le (i j) : t i j + t j i ≤ 2 * (x i * (form C i j * x j) : ℤ) := by
    obtain rfl | ne := eq_or_ne i j
    · have := pos i; simp [t, form]; field_simp; linarith
    have a := C.finite.offDiag_nonpos i j (Subtype.val_injective.ne ne)
    have := pos i; have := pos j
    simp only [t, form, of_apply, abs_of_nonpos a, A_symm j.2 i.2]
    rw [← sub_nonpos]
    convert mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 a) (show (0 : ℚ) ≤ (x i * c j + x j * c i) ^ 2 / (c i * c j) by positivity) using 1
    push_cast; field_simp; ring
  have := Finset.sum_le_sum (s := .univ) fun i _ => Finset.sum_le_sum (s := .univ) fun j _ => le i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Int.cast_sum] at this
  rw [Finset.sum_comm (f := fun i j => t j i)] at this
  exact Int.cast_pos.1 (pos_of_mul_pos_right ((add_pos t0 t0).trans_le this) zero_le_two)
end Standard

open Standard in
def standard : Chevalley C (Small C ⊕ Short C) where
  wt := Standard.wt C
  span_wt := eq_top_iff.2 fun μ _ => Submodule.span_mono (fun μ h => by exact ⟨.inl ⟨μ, h⟩, rfl⟩) (C.span_isSmall μ)
  e i := op C i (C.A i)
  f i := op C i (-C.A i)
  wt_e i a b ne := sub_eq_iff_eq_add'.1 (homog_op C i _ a b ne)
  wt_f i a b ne := sub_eq_iff_eq_add'.1 (homog_op C i _ a b ne)
  lie := lie_op C
  dvd_e i := dvd_op C i _ (.inl rfl)
  dvd_f i := dvd_op C i _ (.inr rfl)
  exists_form := ⟨_, posDef_blocks .one (posDef_form C), fun i => by
    simp only [op, fromBlocks_transpose, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, transpose_zero, add_zero, zero_add, Matrix.mul_one, Matrix.one_mul]
    congr 1 <;> ext a b
    · simp [eq_add_neg_iff_add_eq, eq_comm]
    · simp only [mul_apply, transpose_apply, of_apply, ite_mul, zero_mul, sum_val]
      by_cases e : a.1 = -C.A i
      exacts [by simp [e, form, show C.IsSmall (C.A i) by simpa [e] using a.2.neg], by simp [e]]
    · simp only [mul_apply, transpose_apply, of_apply, mul_ite, mul_zero, sum_val]
      by_cases e : b.1 = C.A i
      exacts [by have s := e ▸ b.2; simp [e, form, s, A_symm s a.2], by simp [e]]⟩

end ArthurParameters.Cartan
