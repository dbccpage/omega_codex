import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Polynomial
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Fractions
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.InfinityValuation
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierPlaces.Weight

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section
variable {k Y : Type} [Field k] [Field Y] [Algebra k Y]

theorem bivariateAeval_modByMonic_artinSchreier (p : ℕ) (hp : 2 ≤ p) (f : k[X]) (z y : Y)
    (hrel : y ^ p - y = aeval z f) (Q : k[X][X]) :
    BivariateAeval z y (Q %ₘ ArtinSchreierBivariatePoly p f) = BivariateAeval z y Q ∧
      (Q %ₘ ArtinSchreierBivariatePoly p f).natDegree < p := by
  have hm := artinSchreierBivariatePoly_monic p hp f
  have hP1 : ArtinSchreierBivariatePoly p f ≠ 1 := by
    intro h
    have := artinSchreierBivariatePoly_natDegree p hp f
    rw [h, natDegree_one] at this; omega
  constructor
  · have := congrArg (BivariateAeval z y) (modByMonic_add_div Q (ArtinSchreierBivariatePoly p f))
    rw [map_add, map_mul, bivariateAeval_P p f z y hrel, zero_mul, add_zero] at this
    exact this
  · have := natDegree_modByMonic_lt Q hm hP1
    rwa [artinSchreierBivariatePoly_natDegree p hp f] at this

theorem bivariateWeightedDegree_le_criterion (p : ℕ) (hp : p.Prime) (f : k[X]) (hf : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hrel : y ^ p - y = aeval z f) (V : B.HPlace k Y)
    (hzV : z ∉ V.1) (α β : k[X][X]) (hβ : BivariateAeval z y β ≠ 0) :
    BivariateAeval z y α / BivariateAeval z y β ∈ V.1 ↔
      (α %ₘ ArtinSchreierBivariatePoly p f = 0 ∨
        BivariateWeightedDegree p f.natDegree (α %ₘ ArtinSchreierBivariatePoly p f) ≤
          BivariateWeightedDegree p f.natDegree (β %ₘ ArtinSchreierBivariatePoly p f)) := by
  obtain ⟨hz, -, -⟩ := artinSchreier_valuation_at_infinity p hp.two_le f hf z y hrel V hzV
  obtain ⟨hαe, hαd⟩ := bivariateAeval_modByMonic_artinSchreier p hp.two_le f z y hrel α
  obtain ⟨hβe, hβd⟩ := bivariateAeval_modByMonic_artinSchreier p hp.two_le f z y hrel β
  have hβ0 : β %ₘ ArtinSchreierBivariatePoly p f ≠ 0 := by
    intro h; apply hβ; rw [← hβe, h, map_zero]
  by_cases hα0 : α %ₘ ArtinSchreierBivariatePoly p f = 0
  · have : BivariateAeval z y α = 0 := by rw [← hαe, hα0, map_zero]
    simp only [this, zero_div, hα0, true_or, iff_true]
    exact V.1.zero_mem
  · simp only [hα0, false_or]
    have hvα := valuation_bivariateAeval_pow_eq_weightedDegree p hp f hf hpd z y hrel V hzV _ hαd hα0
    have hvβ := valuation_bivariateAeval_pow_eq_weightedDegree p hp f hf hpd z y hrel V hzV _ hβd hβ0
    rw [hαe] at hvα
    rw [hβe] at hvβ
    have hvβ0 : V.1.valuation (BivariateAeval z y β) ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact hβ
    rw [← V.1.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.mpr hvβ0),
      ← pow_le_pow_iff_left₀ zero_le zero_le hp.ne_zero, hvα, hvβ,
      pow_le_pow_iff_right₀ hz]

theorem artinSchreier_place_at_infinity_unique (p : ℕ) (hp : p.Prime) (f : k[X]) (hf : 0 < f.natDegree)
    (hpd : ¬ p ∣ f.natDegree) (z y : Y) (hrel : y ^ p - y = aeval z f)
    (hgen : ∀ a : Y, a ∈ IntermediateField.adjoin k ({z, y} : Set Y))
    (V V' : B.HPlace k Y) (hV : z ∉ V.1) (hV' : z ∉ V'.1) : V = V' := by
  apply Subtype.ext
  ext x
  obtain ⟨α, β, hβ, rfl⟩ := exists_eq_bivariateAeval_div z y hgen x
  rw [bivariateWeightedDegree_le_criterion p hp f hf hpd z y hrel V hV α β hβ,
    bivariateWeightedDegree_le_criterion p hp f hf hpd z y hrel V' hV' α β hβ]

end

end G
end PadicSections
