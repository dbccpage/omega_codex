import Mathlib

namespace PadicSections
namespace G

theorem eq_zero_of_card_frobenius_fixed {A : Type} [Field A] (p : ℕ) [hp : Fact p.Prime] [CharP A p] (n j : ℕ)
    (hj : j < n) (T : Finset A) (hT : T.card = p ^ n) (h : ∀ c ∈ T, c ^ (p ^ j) = c) : j = 0 := by
  classical
  by_contra hne
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.2 hne
  have hp1 : 1 < p ^ j := Nat.one_lt_pow hne hp.out.one_lt
  let P : Polynomial A := Polynomial.X ^ (p ^ j) - Polynomial.X
  have hdeg : P.natDegree = p ^ j := by
    simp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp1]
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this
    omega
  have hc := Polynomial.card_le_degree_of_subset_roots (p := P) (Z := T) (fun z hz => by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, h z hz, sub_self])
  rw [hdeg, hT] at hc
  have : p ^ j < p ^ n := Nat.pow_lt_pow_right hp.out.one_lt hj
  omega

theorem mem_of_card_eq_of_pow_eq_self {A : Type} [Field A] (q : ℕ) (hq : 1 < q) (T : Finset A) (hT : T.card = q)
    (h : ∀ c ∈ T, c ^ q = c) (c : A) (hc : c ^ q = c) : c ∈ T := by
  classical
  by_contra hn
  let P : Polynomial A := Polynomial.X ^ q - Polynomial.X
  have hdeg : P.natDegree = q := by
    simp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq]
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg Polynomial.natDegree h0
    rw [hdeg, Polynomial.natDegree_zero] at this
    omega
  have hroot : ∀ z, z ^ q = z → z ∈ P.roots := fun z hz => by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, hz, sub_self]
  have hcard := Polynomial.card_le_degree_of_subset_roots (p := P) (Z := insert c T) (fun z hz => by
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact hroot _ hc
    · exact hroot _ (h z hz))
  rw [Finset.card_insert_of_notMem hn, hdeg, hT] at hcard
  omega

end G
end PadicSections
