import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.FiniteFieldCard

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial IntermediateField

theorem valuation_algebraMap_eq_one_of_finite {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k]
    (u : ValuationSubring L) (c : k) (hc : c ≠ 0) : u.valuation (algebraMap k L c) = 1 :=
  valuation_eq_one_of_pow_eq_self₅ u _ (Nat.card k) (two_le_natCard_field k)
    (by rw [← map_pow, pow_natCard_eq_self₂]) (by simpa using hc)

theorem valuation_aeval_eq_one_of_coeff_zero_ne₃ {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k]
    (u : ValuationSubring L) (y : L) (hy : y ∈ u) (hy1 : u.valuation y < 1) (q : k[X])
    (hq : q.coeff 0 ≠ 0) : u.valuation (aeval y q) = 1 := by
  have hdec : aeval y q = algebraMap k L (q.coeff 0) + aeval y (divX q) * y := by
    conv_lhs => rw [← divX_mul_X_add q]
    simp only [map_add, map_mul, aeval_X, aeval_C]
    ring
  rw [hdec, Valuation.map_add_eq_of_lt_left, valuation_algebraMap_eq_one_of_finite u _ hq]
  rw [valuation_algebraMap_eq_one_of_finite u _ hq, map_mul]
  have h1 : u.valuation (aeval y (divX q)) ≤ 1 :=
    (u.valuation_le_one_iff _).2 (aeval_mem_valuationSubring_of_finite u y hy _)
  exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hy1

theorem valuation_aeval_eq_pow_rootMultiplicity₄ {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k]
    (u : ValuationSubring L) (y : L) (hy : y ∈ u) (hy1 : u.valuation y < 1) (g : k[X])
    (hg : g ≠ 0) : u.valuation (aeval y g) = u.valuation y ^ (g.rootMultiplicity 0) := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg 0
  have hq0 : q.coeff 0 ≠ 0 := by
    intro h
    apply hnd
    rw [map_zero, sub_zero]
    exact X_dvd_iff.2 h
  have : aeval y g = y ^ (g.rootMultiplicity 0) * aeval y q := by
    conv_lhs => rw [hq]
    simp
  rw [this, map_mul, map_pow, valuation_aeval_eq_one_of_coeff_zero_ne₃ u y hy hy1 q hq0, mul_one]

theorem ratFunc_mem_iff_rootMultiplicity_le {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k]
    (y : L) (htr : Transcendental k y) (u : ValuationSubring L) (hy : y ∈ u)
    (hy1 : u.valuation y < 1) (r : RatFunc k) :
    ((RatFunc.algEquivOfTranscendental y htr r : IntermediateField.adjoin k {y}) : L) ∈ u ↔
      r.denom.rootMultiplicity 0 ≤ r.num.rootMultiplicity 0 := by
  rw [RatFunc.algEquivOfTranscendental_apply]
  by_cases hr : r = 0
  · subst hr
    simp
  have hn : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hd : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  have hy0 : y ≠ 0 := ne_zero_of_transcendental_field y htr
  have hv0 : 0 < u.valuation y := by
    rw [pos_iff_ne_zero]; simpa using hy0
  have hdn : aeval y r.denom ≠ 0 := aeval_ne_zero_of_transcendental₂ y htr _ hd
  rw [← u.valuation_le_one_iff, map_div₀, valuation_aeval_eq_pow_rootMultiplicity₄ u y hy hy1 _ hn,
    valuation_aeval_eq_pow_rootMultiplicity₄ u y hy hy1 _ hd, div_le_one₀ (pow_pos hv0 _),
    pow_le_pow_iff_right_of_lt_one₀ hv0 hy1]

theorem le_of_valuation_generator_lt_one {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k]
    (y : L) (htr : Transcendental k y) (hgen : IntermediateField.adjoin k {y} = ⊤)
    (u1 u2 : ValuationSubring L) (h1 : y ∈ u1 ∧ u1.valuation y < 1)
    (h2 : y ∈ u2 ∧ u2.valuation y < 1) : u1 ≤ u2 := by
  intro f hf
  have hfm : f ∈ IntermediateField.adjoin k {y} := by rw [hgen]; trivial
  obtain ⟨r, hr⟩ := (RatFunc.algEquivOfTranscendental y htr).surjective ⟨f, hfm⟩
  have hf' : ((RatFunc.algEquivOfTranscendental y htr r : IntermediateField.adjoin k {y}) : L) = f := by
    rw [hr]
  rw [← hf'] at hf ⊢
  exact (ratFunc_mem_iff_rootMultiplicity_le y htr u2 h2.1 h2.2 r).2 ((ratFunc_mem_iff_rootMultiplicity_le y htr u1 h1.1 h1.2 r).1 hf)

theorem subsingleton_zeros_of_generator {k L : Type} [Field k] [Field L] [Algebra k L] [Finite k]
    (y : L) (htr : Transcendental k y) (hgen : IntermediateField.adjoin k {y} = ⊤) :
    {u : ValuationSubring L | y ∈ u ∧ u.valuation y < 1}.Subsingleton := fun u1 h1 u2 h2 =>
  le_antisymm (le_of_valuation_generator_lt_one y htr hgen u1 u2 h1 h2) (le_of_valuation_generator_lt_one y htr hgen u2 u1 h2 h1)

end KummerReductionSourceData
end G
end PadicSections
