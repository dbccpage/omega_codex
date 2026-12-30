import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

section DA7

variable {O C : Type} [Field O] [Field C]

private theorem map_zero_of_additive_on_subring (R : Subring O) (ev : O → C)
    (hadd : ∀ x ∈ R, ∀ y ∈ R, ev (x + y) = ev x + ev y) : ev 0 = 0 := by
  have h := hadd 0 R.zero_mem 0 R.zero_mem
  rw [add_zero] at h
  have : ev 0 + 0 = ev 0 + ev 0 := by rw [add_zero]; exact h
  exact (add_left_cancel this).symm

private theorem map_neg_of_additive_on_subring (R : Subring O) (ev : O → C)
    (hadd : ∀ x ∈ R, ∀ y ∈ R, ev (x + y) = ev x + ev y) {x : O} (hx : x ∈ R) : ev (-x) = -ev x := by
  have h := hadd x hx (-x) (R.neg_mem hx)
  rw [add_neg_cancel, map_zero_of_additive_on_subring R ev hadd] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

private theorem map_pow_of_multiplicative_on_subring (R : Subring O) (ev : O → C) (h1 : ev 1 = 1)
    (hmul : ∀ x ∈ R, ∀ y ∈ R, ev (x * y) = ev x * ev y) {x : O} (hx : x ∈ R) :
    ∀ m : ℕ, ev (x ^ m) = ev x ^ m
  | 0 => by simpa using h1
  | m + 1 => by
    rw [pow_succ, hmul _ (R.pow_mem hx m) _ hx, map_pow_of_multiplicative_on_subring R ev h1 hmul hx m, pow_succ]

end DA7

theorem mem_algebraicConstants_of_eval_pow_eq {K : Type} [Field K] {p : ℕ} (D : HE.Datum K) (hE : HE.EvAx p D) {i0 : ℕ}
    {x : D.Om} (hx : x ∈ D.R i0) {N : ℕ} (hN : 1 ≤ N)
    (h : ∀ S : Set (ValuationSubring K), S.Finite →
      ∃ u ∈ D.PL, HE.below u ∉ S ∧ (D.ev i0 u x) ^ (p ^ N) = D.ev i0 u x) :
    x ∈ HE.algebraicConstants p D := by
  by_contra hne
  set y : D.Om := x ^ (p ^ N) - x with hy
  have hy0 : y ≠ 0 := by
    intro h0
    exact hne ⟨N, hN, sub_eq_zero.1 h0⟩
  have hyR : y ∈ D.R i0 := (D.R i0).sub_mem ((D.R i0).pow_mem hx _) hx
  obtain ⟨j, hj⟩ := hE.2.1 y⁻¹
  set k := max i0 j
  have hyk : y ∈ D.R k := hE.1 (le_max_left i0 j) hyR
  have hyik : y⁻¹ ∈ D.R k := hE.1 (le_max_right i0 j) hj
  obtain ⟨S0, hS0, h0⟩ := hE.2.2.2.2 i0
  obtain ⟨S1, hS1, h1⟩ := hE.2.2.2.2 k
  obtain ⟨u, hu, hbu, hfix⟩ := h (S0 ∪ S1) (hS0.union hS1)
  have hb0 : HE.below u ∉ S0 := fun hh => hbu (Or.inl hh)
  have hb1 : HE.below u ∉ S1 := fun hh => hbu (Or.inr hh)
  obtain ⟨e1, ering, -, elev, -⟩ := h0 u hu hb0
  obtain ⟨f1, fring, -, -, -⟩ := h1 u hu hb1
  have hadd0 : ∀ a ∈ D.R i0, ∀ b ∈ D.R i0, D.ev i0 u (a + b) = D.ev i0 u a + D.ev i0 u b :=
    fun a ha b hb => (ering a ha b hb).1
  have hmul0 : ∀ a ∈ D.R i0, ∀ b ∈ D.R i0, D.ev i0 u (a * b) = D.ev i0 u a * D.ev i0 u b :=
    fun a ha b hb => (ering a ha b hb).2
  have hev0 : D.ev i0 u y = 0 := by
    rw [hy, sub_eq_add_neg, hadd0 _ ((D.R i0).pow_mem hx _) _ ((D.R i0).neg_mem hx),
      map_neg_of_additive_on_subring (D.R i0) (D.ev i0 u) hadd0 hx,
      map_pow_of_multiplicative_on_subring (D.R i0) (D.ev i0 u) e1 hmul0 hx, hfix, add_neg_cancel]
  have hevk : D.ev k u y = 0 := by rw [elev k (le_max_left i0 j) y hyR, hev0]
  have hm := (fring y hyk y⁻¹ hyik).2
  rw [mul_inv_cancel₀ hy0, f1, hevk, zero_mul] at hm
  exact one_ne_zero hm

end HR
end G
end PadicSections
