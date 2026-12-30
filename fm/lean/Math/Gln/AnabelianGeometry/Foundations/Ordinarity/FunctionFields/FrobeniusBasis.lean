import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

theorem frobeniusUniformizerPowersSpanImplication_holds (q : ℕ) : FrobeniusUniformizerPowersSpanImplication.{u} q := by
  intro hR hI hU k F _ _ _ _ _ hq hF V t ht h
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have : Fact q.Prime := ⟨hq⟩
  have hq0 : q ≠ 0 := hq.ne_zero
  obtain ⟨c, hc0, hc⟩ := hR k F hq hF (Fin.lastCases h (fun j : Fin q => t ^ (j : ℕ)))
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at hc
  by_cases hl : c (Fin.last q) = 0
  · exfalso
    rw [hl, zero_pow hq0, zero_mul, add_zero] at hc
    have hz := hI F hq t (hU k F hq.two_le V t ht) (fun j => c (Fin.castSucc j)) hc
    apply hc0
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun hz j
  · refine ⟨fun j => -(c (Fin.castSucc j)) / c (Fin.last q), ?_⟩
    have key : ∑ j : Fin q, c (Fin.castSucc j) ^ q * t ^ (j : ℕ) = -(c (Fin.last q) ^ q * h) :=
      eq_neg_of_add_eq_zero_left hc
    have hlq : c (Fin.last q) ^ q ≠ 0 := pow_ne_zero _ hl
    have e : ∀ j : Fin q, (-(c (Fin.castSucc j)) / c (Fin.last q)) ^ q * t ^ (j : ℕ) =
        -(c (Fin.castSucc j) ^ q * t ^ (j : ℕ)) / c (Fin.last q) ^ q := by
      intro j
      rw [div_pow, neg_pow, neg_one_pow_char F q]
      ring
    simp_rw [e]
    rw [← Finset.sum_div, Finset.sum_neg_distrib, key, neg_neg]
    field_simp

end Z
end PadicSections
