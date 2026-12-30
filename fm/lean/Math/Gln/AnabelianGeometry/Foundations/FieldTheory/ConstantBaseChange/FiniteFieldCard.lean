import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.RootApproximation

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE Polynomial

theorem aeval_mem_valuationSubring_of_finite {k M : Type} [Field k] [Field M] [Algebra k M] [Finite k]
    (v : ValuationSubring M) (y : M) (hy : y ∈ v) (Q : k[X]) : aeval y Q ∈ v := by
  induction Q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact v.add_mem _ _ hf hg
  | monomial m c =>
    rw [aeval_monomial]
    refine v.mul_mem _ _ ?_ (v.pow_mem hy m)
    exact mem_of_pow_eq_self_of_two_le v _ (Nat.card k) (two_le_natCard_field k)
      (by rw [← map_pow, pow_natCard_eq_self₂])

theorem valuation_aeval_mul_prod_lt_one {k M ι : Type} [Field k] [Field M] [Algebra k M] [Finite k]
    [DecidableEq ι] (v : ValuationSubring M) (y : M) (hy : y ∈ v) (N : k[X]) (s : Finset ι)
    (g : ι → k[X]) (j : ι) (hj : j ∈ s) (hlt : v.valuation (aeval y (g j)) < 1) :
    v.valuation (aeval y (N * ∏ x ∈ s, g x)) < 1 := by
  rw [← Finset.mul_prod_erase s g hj, map_mul, map_mul, map_mul, map_mul]
  have h1 : v.valuation (aeval y N) ≤ 1 :=
    (v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_finite v y hy N)
  have h2 : v.valuation (aeval y (∏ x ∈ s.erase j, g x)) ≤ 1 :=
    (v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_finite v y hy _)
  calc v.valuation (aeval y N) * (v.valuation (aeval y (g j)) *
        v.valuation (aeval y (∏ x ∈ s.erase j, g x)))
      ≤ v.valuation (aeval y (g j)) * v.valuation (aeval y (∏ x ∈ s.erase j, g x)) :=
        mul_le_of_le_one_left' h1
    _ ≤ v.valuation (aeval y (g j)) := mul_le_of_le_one_right' h2
    _ < 1 := hlt

theorem valuation_aeval_mul_lt_one {k M : Type} [Field k] [Field M] [Algebra k M] [Finite k]
    (v : ValuationSubring M) (y : M) (hy : y ∈ v) (P N : k[X])
    (hlt : v.valuation (aeval y P) < 1) : v.valuation (aeval y (P * N)) < 1 := by
  rw [map_mul, map_mul]
  have h1 : v.valuation (aeval y N) ≤ 1 :=
    (v.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_finite v y hy N)
  exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hlt

theorem aeval_ne_zero_of_transcendental₂ {k M : Type} [Field k] [Field M] [Algebra k M] (y : M)
    (hy : Transcendental k y) (Q : k[X]) (hQ : Q ≠ 0) : aeval y Q ≠ 0 :=
  fun h => hy ⟨Q, hQ, h⟩

theorem ne_zero_of_transcendental_field {k M : Type} [Field k] [Field M] [Algebra k M] (y : M)
    (hy : Transcendental k y) : y ≠ 0 := by
  have := aeval_ne_zero_of_transcendental₂ y hy X X_ne_zero
  simpa using this

theorem exists_natCard_eq_char_pow {k : Type} [Field k] [Finite k] (p : ℕ) [CharP k p] :
    ∃ r : ℕ, 1 ≤ r ∧ Nat.card k = p ^ r := by
  letI := Fintype.ofFinite k
  obtain ⟨n, -, hn⟩ := FiniteField.card k p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

end KummerReductionSourceData
end G
end PadicSections
