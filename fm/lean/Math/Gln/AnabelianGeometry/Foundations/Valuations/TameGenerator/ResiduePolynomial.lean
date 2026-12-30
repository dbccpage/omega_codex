import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.NormalisedUniformizer
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FixesRootsOfUnity
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.AlgebraicOverPolynomials

namespace PadicSections
namespace G

open Polynomial

theorem exists_polynomial_valuation_aeval_lt_one {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (W : ValuationSubring A) (hW : W ≠ ⊤) (b : E)
    (hb : algebraMap E A b ∈ W) :
    ∃ f : ka[X], f ≠ 0 ∧ W.valuation (algebraMap E A (aeval b f)) < 1 := by
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have hF : B.IsFunField ka E := hS.2.2.2.1
  have : Finite ka := hS.2.1
  let w : Valuation E W.ValueGroup := W.valuation.comap (algebraMap E A)
  have hwv : ∀ x, w x = W.valuation (algebraMap E A x) := fun x => rfl
  have hka : ∀ c : ka, w (algebraMap ka E c) ≤ 1 := by
    intro c
    rw [hwv, ValuationSubring.valuation_le_one_iff]
    by_cases hc : c = 0
    · simp [hc]
    have : Fintype ka := Fintype.ofFinite ka
    have h1 : c ^ (Fintype.card ka - 1) = 1 := FiniteField.pow_card_sub_one_eq_one c hc
    have hm : Fintype.card ka - 1 ≠ 0 := by
      have := Fintype.one_lt_card (α := ka); omega
    refine mem_valuationSubring_of_pow_eq_one W hm ?_
    rw [← map_pow, ← map_pow, h1, map_one, map_one]
  have hbW : w b ≤ 1 := by rw [hwv]; exact (ValuationSubring.valuation_le_one_iff _ _).mpr hb
  have hpolyle : ∀ f : ka[X], w (aeval b f) ≤ 1 := by
    intro f
    rw [aeval_eq_sum_range]
    refine w.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    exact mul_le_one' (hka _) (pow_le_one' hbW _)
  by_cases htr : Transcendental ka b
  · by_contra H
    push Not at H
    have hunit : ∀ r ∈ Algebra.adjoin ka ({b} : Set E), r ≠ 0 → w r = 1 := by
      intro r hr hr0
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
      obtain ⟨f, rfl⟩ := hr
      have hf0 : f ≠ 0 := by rintro rfl; simp at hr0
      exact le_antisymm (hpolyle f) (H f hf0)
    have hmem : ∀ e : E, w e ≤ 1 := by
      intro e
      obtain ⟨q, hq0, hqe⟩ := PadicSections.Y.isAlgebraic_adjoin_of_transcendental₉ hF htr e
      by_contra hlt
      push Not at hlt
      have hw0 : w e ^ q.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt))
      rw [aeval_eq_sum_range, Finset.sum_range_succ] at hqe
      have hlt2 : w (∑ i ∈ Finset.range q.natDegree, q.coeff i • e ^ i) < w e ^ q.natDegree := by
        refine w.map_sum_lt hw0 fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Algebra.smul_def, map_mul, map_pow]
        have hc : w (algebraMap _ E (q.coeff i)) ≤ 1 := by
          by_cases h0 : (q.coeff i : E) = 0
          · have : algebraMap (Algebra.adjoin ka ({b} : Set E)) E (q.coeff i) = 0 := h0
            rw [this, map_zero]; exact zero_le
          · exact (hunit _ (q.coeff i).2 h0).le
        calc w (algebraMap _ E (q.coeff i)) * w e ^ i ≤ 1 * w e ^ i := by gcongr
          _ = w e ^ i := one_mul _
          _ < w e ^ q.natDegree := pow_lt_pow_right₀ hlt hi
      have hlc : (q.coeff q.natDegree : E) ≠ 0 := by
        intro h0
        apply hq0
        rw [← leadingCoeff_eq_zero]
        exact Subtype.ext h0
      have heq : w (q.coeff q.natDegree • e ^ q.natDegree) = w e ^ q.natDegree := by
        rw [Algebra.smul_def, map_mul, map_pow]
        rw [show algebraMap _ E (q.coeff q.natDegree) = (q.coeff q.natDegree : E) from rfl,
          hunit _ (q.coeff q.natDegree).2 hlc, one_mul]
      have : q.coeff q.natDegree • e ^ q.natDegree =
          -(∑ i ∈ Finset.range q.natDegree, q.coeff i • e ^ i) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact hqe
      rw [this, Valuation.map_neg] at heq
      rw [heq] at hlt2
      exact lt_irrefl _ hlt2
    obtain ⟨e, he0, he⟩ := exists_lt_ne (E := E) W hW
    have h1 := hmem e⁻¹
    rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr (by simpa [hwv] using he0))] at h1
    rw [← hwv] at he
    exact absurd he (not_lt.mpr h1)
  · rw [Transcendental, not_not] at htr
    obtain ⟨f, hf0, hfb⟩ := htr
    exact ⟨f, hf0, by rw [hfb, map_zero, map_zero]; exact zero_lt_one⟩

end G
end PadicSections
