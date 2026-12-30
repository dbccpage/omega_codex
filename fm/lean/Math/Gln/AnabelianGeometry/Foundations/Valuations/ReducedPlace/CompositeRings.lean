import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CompositeRingCongruentToConstant

variable {k T : Type} [Field k] [Field T] (O : ValuationSubring T) (φ : k →+* T)
  (u : ValuationSubring k)

def IsCongruentToIntegralConstant (x : T) : Prop := ∃ c, u.valuation c ≤ 1 ∧ O.valuation (x - φ c) < 1

def congruentToMaximalConstant (x : T) : Prop := ∃ c, u.valuation c < 1 ∧ O.valuation (x - φ c) < 1

variable {O φ u}

theorem mem_O (hφ : ∀ c, φ c ∈ O) {x : T} (hx : IsCongruentToIntegralConstant O φ u x) : O.valuation x ≤ 1 := by
  obtain ⟨c, -, hc⟩ := hx
  have e : x = (x - φ c) + φ c := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hc.le ((O.valuation_le_one_iff _).2 (hφ c)))

theorem wu_of_congruentToMaximalConstant {x : T} (hx : congruentToMaximalConstant O φ u x) : IsCongruentToIntegralConstant O φ u x := by
  obtain ⟨c, h1, h2⟩ := hx
  exact ⟨c, h1.le, h2⟩

theorem wu_of_constant (c : k) (hc : u.valuation c ≤ 1) : IsCongruentToIntegralConstant O φ u (φ c) :=
  ⟨c, hc, by simp⟩

theorem congruentToMaximalConstant_const (c : k) (hc : u.valuation c < 1) : congruentToMaximalConstant O φ u (φ c) :=
  ⟨c, hc, by simp⟩

theorem wu_closed_add {x y : T} (hx : IsCongruentToIntegralConstant O φ u x) (hy : IsCongruentToIntegralConstant O φ u y) : IsCongruentToIntegralConstant O φ u (x + y) := by
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨d, hd, hyd⟩ := hy
  refine ⟨c + d, (Valuation.map_add _ _ _).trans (max_le hc hd), ?_⟩
  have e : x + y - φ (c + d) = (x - φ c) + (y - φ d) := by rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hxc hyd)

theorem wu_closed_neg {x : T} (hx : IsCongruentToIntegralConstant O φ u x) : IsCongruentToIntegralConstant O φ u (-x) := by
  obtain ⟨c, hc, hxc⟩ := hx
  refine ⟨-c, by rw [Valuation.map_neg]; exact hc, ?_⟩
  have e : -x - φ (-c) = -(x - φ c) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]
  exact hxc

theorem wu_closed_mul (hφ : ∀ c, φ c ∈ O) {x y : T} (hx : IsCongruentToIntegralConstant O φ u x) (hy : IsCongruentToIntegralConstant O φ u y) :
    IsCongruentToIntegralConstant O φ u (x * y) := by
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨d, hd, hyd⟩ := hy
  refine ⟨c * d, by rw [map_mul]; exact mul_le_one' hc hd, ?_⟩
  have e : x * y - φ (c * d) = (x - φ c) * y + φ c * (y - φ d) := by rw [map_mul]; ring
  rw [e]
  have hy1 : O.valuation y ≤ 1 := mem_O hφ ⟨d, hd, hyd⟩
  have hc1 : O.valuation (φ c) ≤ 1 := (O.valuation_le_one_iff _).2 (hφ c)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy1) hxc
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc1) hyd

theorem congruentToMaximalConstant_add {x y : T} (hx : congruentToMaximalConstant O φ u x) (hy : congruentToMaximalConstant O φ u y) : congruentToMaximalConstant O φ u (x + y) := by
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨d, hd, hyd⟩ := hy
  refine ⟨c + d, lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hc hd), ?_⟩
  have e : x + y - φ (c + d) = (x - φ c) + (y - φ d) := by rw [map_add]; ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hxc hyd)

theorem congruentToMaximalConstant_neg {x : T} (hx : congruentToMaximalConstant O φ u x) : congruentToMaximalConstant O φ u (-x) := by
  obtain ⟨c, hc, hxc⟩ := hx
  refine ⟨-c, by rw [Valuation.map_neg]; exact hc, ?_⟩
  have e : -x - φ (-c) = -(x - φ c) := by rw [map_neg]; ring
  rw [e, Valuation.map_neg]
  exact hxc

theorem congruentToMaximalConstant_mul (hφ : ∀ c, φ c ∈ O) {x y : T} (hx : IsCongruentToIntegralConstant O φ u x) (hy : congruentToMaximalConstant O φ u y) :
    congruentToMaximalConstant O φ u (x * y) := by
  obtain ⟨c, hc, hxc⟩ := hx
  obtain ⟨d, hd, hyd⟩ := hy
  refine ⟨c * d, by rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hd, ?_⟩
  have e : x * y - φ (c * d) = (x - φ c) * y + φ c * (y - φ d) := by rw [map_mul]; ring
  rw [e]
  have hy1 : O.valuation y ≤ 1 := mem_O hφ ⟨d, hd.le, hyd⟩
  have hc1 : O.valuation (φ c) ≤ 1 := (O.valuation_le_one_iff _).2 (hφ c)
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hy1) hxc
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc1) hyd

end CompositeRingCongruentToConstant
end G
end PadicSections

namespace PadicSections
namespace G
namespace CompositeRingCongruentToConstant

variable {k T : Type} [Field k] [Field T] {O : ValuationSubring T} {φ : k →+* T}
  {u : ValuationSubring k}

theorem congruentToMaximalConstant_zero : congruentToMaximalConstant O φ u 0 := ⟨0, by simp, by simp⟩

theorem const_eq (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) {c c' : k}
    (h : O.valuation (φ c - φ c') < 1) : c = c' := by
  by_contra hne
  have := hφ (c - c') (sub_ne_zero.2 hne)
  rw [map_sub] at this
  exact absurd h (by rw [this]; exact lt_irrefl 1)

theorem not_congruentToMaximalConstant_one (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) : ¬ congruentToMaximalConstant O φ u 1 := by
  rintro ⟨c, hc, h⟩
  have e := const_eq hφ (c := 1) (c' := c) (by rw [map_one]; exact h)
  rw [← e, Valuation.map_one] at hc
  exact lt_irrefl 1 hc

theorem congruentToMaximalConstant_of_pow (hφO : ∀ c, φ c ∈ O) (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1) {x : T}
    (hx : IsCongruentToIntegralConstant O φ u x) {d : ℕ} (_hd : 1 ≤ d) (hxd : congruentToMaximalConstant O φ u (x ^ d)) : congruentToMaximalConstant O φ u x := by
  obtain ⟨c, hc, hxc⟩ := hx
  have hpow : ∀ m : ℕ, IsCongruentToIntegralConstant O φ u (x ^ m) ∧ O.valuation (x ^ m - φ (c ^ m)) < 1 := by
    intro m
    induction m with
    | zero => exact ⟨⟨1, by simp, by simp⟩, by simp⟩
    | succ m ih =>
      obtain ⟨-, h2⟩ := ih
      have hm := wu_closed_mul hφO ⟨c ^ m, by rw [map_pow]; exact pow_le_one' hc m, h2⟩ ⟨c, hc, hxc⟩
      refine ⟨by rw [pow_succ]; exact hm, ?_⟩
      have e : x ^ (m + 1) - φ (c ^ (m + 1)) = (x ^ m - φ (c ^ m)) * x + φ (c ^ m) * (x - φ c) := by
        rw [map_pow, map_pow, pow_succ, pow_succ]; ring
      rw [e]
      have hx1 : O.valuation x ≤ 1 := mem_O hφO ⟨c, hc, hxc⟩
      have hc1 : O.valuation (φ (c ^ m)) ≤ 1 := (O.valuation_le_one_iff _).2 (hφO _)
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hx1) h2
      · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' hc1) hxc
  obtain ⟨c', hc', hxc'⟩ := hxd
  have h2 := (hpow d).2
  have e : φ (c ^ d) - φ c' = (x ^ d - φ c') - (x ^ d - φ (c ^ d)) := by ring
  have hlt : O.valuation (φ (c ^ d) - φ c') < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hxc' h2)
  have hcc := const_eq hφ hlt
  refine ⟨c, ?_, hxc⟩
  rw [← hcc, map_pow] at hc'
  by_contra hge
  push Not at hge
  exact absurd hc' (not_lt.2 (one_le_pow₀ hge))

theorem congruentToMaximalConstant_sum {ι : Type} (s : Finset ι) (f : ι → T) (h : ∀ i ∈ s, congruentToMaximalConstant O φ u (f i)) :
    congruentToMaximalConstant O φ u (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (congruentToMaximalConstant_zero : congruentToMaximalConstant O φ u 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact congruentToMaximalConstant_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem congruentToMaximalConstant_of_root (hφO : ∀ c, φ c ∈ O) (hφ : ∀ c : k, c ≠ 0 → O.valuation (φ c) = 1)
    {x : T} (hx : IsCongruentToIntegralConstant O φ u x) (p : Polynomial T) (hp : p.Monic) (hr : p.eval x = 0)
    (hc : ∀ j < p.natDegree, congruentToMaximalConstant O φ u (p.coeff j)) : congruentToMaximalConstant O φ u x := by
  have hd : 1 ≤ p.natDegree := by
    by_contra h0
    push Not at h0
    have : p.natDegree = 0 := by omega
    rw [Polynomial.Monic.natDegree_eq_zero hp] at this
    rw [this, Polynomial.eval_one] at hr
    exact one_ne_zero hr
  have hs := hp.as_sum
  have e : x ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    have := congrArg (Polynomial.eval x) hs
    rw [hr] at this
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C] at this
    linear_combination -this
  have hxm : ∀ i : ℕ, IsCongruentToIntegralConstant O φ u (x ^ i) := by
    intro i
    induction i with
    | zero => exact ⟨1, by simp, by simp⟩
    | succ i ih => rw [pow_succ]; exact wu_closed_mul hφO ih hx
  refine congruentToMaximalConstant_of_pow hφO hφ hx hd ?_
  rw [e]
  refine congruentToMaximalConstant_neg (congruentToMaximalConstant_sum _ _ fun i hi => ?_)
  rw [mul_comm]
  exact congruentToMaximalConstant_mul hφO (hxm i) (hc i (Finset.mem_range.1 hi))

end CompositeRingCongruentToConstant
end G
end PadicSections
