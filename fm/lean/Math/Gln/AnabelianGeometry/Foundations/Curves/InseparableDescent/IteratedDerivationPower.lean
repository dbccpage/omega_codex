import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InseparableDescent.IteratedLeibniz

noncomputable section

open Classical

namespace PadicSections.G.DerivationIterateRules

open PadicSections.G.Mv PadicSections.G.DerivationOnSubset

variable {R : Type} [Field R] {S : Subfield R} {δ : R → R}

theorem d_neg (h : DerOn S δ) {a : R} (ha : a ∈ S) : δ (-a) = -δ a := by
  have := (h a ha (-a) (S.neg_mem ha)).2.1
  rw [add_neg_cancel, derOn_zero h] at this
  linear_combination -this

theorem d_sub (h : DerOn S δ) {a b : R} (ha : a ∈ S) (hb : b ∈ S) : δ (a - b) = δ a - δ b := by
  rw [sub_eq_add_neg, (h a ha _ (S.neg_mem hb)).2.1, d_neg h hb, ← sub_eq_add_neg]

theorem d_natCast (h : DerOn S δ) (n : ℕ) : δ (n : R) = 0 := by
  induction n with
  | zero => simpa using derOn_zero h
  | succ n ih =>
    rw [Nat.cast_succ, (h _ (natCast_mem S n) 1 S.one_mem).2.1, ih, derOn_one h, add_zero]

theorem d_inv (h : DerOn S δ) {a : R} (ha : a ∈ S) (h0 : δ a = 0) : δ a⁻¹ = 0 := by
  by_cases hz : a = 0
  · rw [hz, inv_zero, derOn_zero h]
  have := (h a ha a⁻¹ (S.inv_mem ha)).2.2
  rw [mul_inv_cancel₀ hz, derOn_one h, h0, mul_zero, add_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left hz

theorem derOn_const_mul (h : DerOn S δ) {c a : R} (hc : c ∈ S) (hc0 : δ c = 0) (ha : a ∈ S) :
    δ (c * a) = c * δ a := by
  rw [(h c hc a ha).2.2, hc0, mul_zero, add_zero]

theorem d_pow_mul (h : DerOn S δ) {x g : R} (hx : x ∈ S) (hg : g ∈ S) (h1 : δ x = 1) (h0 : δ g = 0)
    (m : ℕ) : δ (x ^ (m + 1) * g) = ((m + 1 : ℕ) : R) * (x ^ m * g) := by
  induction m with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_one]
    rw [(h x hx g hg).2.2, h0, h1]; ring
  | succ m ih =>
    have hm : x ^ (m + 1) * g ∈ S := S.mul_mem (S.pow_mem hx _) hg
    rw [show x ^ (m + 1 + 1) * g = x * (x ^ (m + 1) * g) by ring, (h x hx _ hm).2.2, ih, h1]
    push_cast; ring

theorem d_iter_mem (h : DerOn S δ) (n : ℕ) {a : R} (ha : a ∈ S) : δ^[n] a ∈ S := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact (h _ ih _ ih).1

theorem d_iter_zero (h : DerOn S δ) (n : ℕ) : δ^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, derOn_zero h]

theorem d_iter_pow_mul (h : DerOn S δ) {x g : R} (hx : x ∈ S) (hg : g ∈ S) (h1 : δ x = 1)
    (h0 : δ g = 0) (e : ℕ) : δ^[e] (x ^ e * g) = (e.factorial : R) * g := by
  induction e generalizing g with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply, d_pow_mul h hx hg h1 h0 e]
    have hc : ((e + 1 : ℕ) : R) ∈ S := natCast_mem S _
    have hcg : ((e + 1 : ℕ) : R) * g ∈ S := S.mul_mem hc hg
    have h0' : δ (((e + 1 : ℕ) : R) * g) = 0 := by rw [derOn_const_mul h hc (d_natCast h _) hg, h0, mul_zero]
    rw [show ((e + 1 : ℕ) : R) * (x ^ e * g) = x ^ e * (((e + 1 : ℕ) : R) * g) by ring, ih hcg h0',
      Nat.factorial_succ]
    push_cast; ring

end PadicSections.G.DerivationIterateRules
