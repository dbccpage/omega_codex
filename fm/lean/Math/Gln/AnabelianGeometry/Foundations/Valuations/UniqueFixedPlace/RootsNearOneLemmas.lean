import Gln.AnabelianGeometry.Foundations.Valuations.UniqueFixedPlace.Statements

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem valuation_eq_one_of_pow_eq_one₅ (W : ValuationSubring A) {x : A} {n : ℕ} (hn : n ≠ 0)
    (h : W.valuation x ^ n = 1) : W.valuation x = 1 := by
  rcases lt_trichotomy (W.valuation x) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 hn))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hn))

theorem valuation_natCast_eq_one₃ (W : ValuationSubring A) (r : ℕ) (hs : ∃ s : ℕ, (r : A) * s = 1) :
    W.valuation (r : A) = 1 := by
  obtain ⟨s, hs⟩ := hs
  have h1 : W.valuation (r : A) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (natCast_mem W r)
  have h2 : W.valuation (s : A) ≤ 1 :=
    (ValuationSubring.valuation_le_one_iff _ _).2 (natCast_mem W s)
  have h3 : W.valuation (r : A) * W.valuation (s : A) = 1 := by rw [← map_mul, hs, map_one]
  apply le_antisymm h1
  calc (1 : _) = W.valuation (r : A) * W.valuation (s : A) := h3.symm
    _ ≤ W.valuation (r : A) * 1 := by gcongr
    _ = W.valuation (r : A) := mul_one _

theorem valuation_one_sub_rootOfUnity_eq_one (W : ValuationSubring A) (r : ℕ) (hr : 0 < r)
    (hs : ∃ s : ℕ, (r : A) * s = 1) {η : A} (hη : η ^ r = 1) (h1 : η ≠ 1) :
    W.valuation (1 - η) = 1 := by
  have hvη : W.valuation η = 1 :=
    valuation_eq_one_of_pow_eq_one₅ W hr.ne' (by rw [← map_pow, hη, map_one])
  have hηW : η ∈ W := (ValuationSubring.valuation_le_one_iff _ _).1 hvη.le
  have hgeom : ∑ j ∈ Finset.range r, η ^ j = 0 := by
    have := geom_sum_mul η r
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1)
  have hstep : ∀ j : ℕ, (1 - η) * ∑ i ∈ Finset.range j, η ^ i = 1 - η ^ j := by
    intro j
    have := geom_sum_mul η j
    linear_combination -this
  have key : (r : A) = (1 - η) * ∑ j ∈ Finset.range r, ∑ i ∈ Finset.range j, η ^ i := by
    rw [Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib, hgeom]
    simp
  have hSW : (∑ j ∈ Finset.range r, ∑ i ∈ Finset.range j, η ^ i) ∈ W :=
    sum_mem fun j _ => sum_mem fun i _ => pow_mem hηW i
  have hsub : (1 - η) ∈ W := sub_mem (one_mem W) hηW
  have hv1 := (ValuationSubring.valuation_le_one_iff _ _).2 hsub
  have hvS := (ValuationSubring.valuation_le_one_iff _ _).2 hSW
  apply le_antisymm hv1
  calc (1 : _) = W.valuation (r : A) := (valuation_natCast_eq_one₃ W r hs).symm
    _ = W.valuation (1 - η) * W.valuation
        (∑ j ∈ Finset.range r, ∑ i ∈ Finset.range j, η ^ i) := by rw [key, map_mul]
    _ ≤ W.valuation (1 - η) * 1 := by gcongr
    _ = W.valuation (1 - η) := mul_one _

theorem valuation_lt_one_iff_inv_not_mem₇ (W : ValuationSubring A) {y : A} (hy : y ≠ 0) :
    W.valuation y < 1 ↔ y⁻¹ ∉ W := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, not_le,
    one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))]

theorem valuation_map_lt_one_of_fixes {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hf : FixesValuationSubring g W) {y : A}
    (h : W.valuation y < 1) : W.valuation (g y) < 1 := by
  by_cases hy : y = 0
  · rw [hy, map_zero, map_zero]; exact zero_lt_one
  have hgy : g y ≠ 0 := by
    intro h0; apply hy; exact (map_eq_zero_iff g g.injective).1 h0
  rw [valuation_lt_one_iff_inv_not_mem₇ W hgy, ← map_inv₀, fixesValuationSubring_iff.1 hf]
  exact (valuation_lt_one_iff_inv_not_mem₇ W hy).1 h

end G
end PadicSections
