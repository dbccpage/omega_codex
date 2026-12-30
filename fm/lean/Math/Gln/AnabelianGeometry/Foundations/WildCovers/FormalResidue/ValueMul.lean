import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.Statements
import Gln.AnabelianGeometry.Foundations.WildCovers.FormalResidue.ValueTail

namespace PadicSections
namespace Y

theorem isAdicSeriesValue_mul {O : Type*} [CommRing O] {π a c d : O} (ha : a ∈ Ideal.span {π})
    (f g : PowerSeries O) (hf : IsAdicSeriesValue π f a c) (hg : IsAdicSeriesValue π g a d) :
    IsAdicSeriesValue π (f * g) a (c * d) := by
  intro M
  obtain ⟨N1, h1⟩ := hf M
  obtain ⟨N2, h2⟩ := hg M
  refine ⟨max M (max N1 N2), fun N hN => ?_⟩
  have hM : M ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have key : (PowerSeries.trunc N f * PowerSeries.trunc N g - PowerSeries.trunc N (f * g)).eval a
      ∈ Ideal.span {π ^ M} := by
    refine eval_mem_span_pow_of_coeff_eq_zero ha _ fun k hk => ?_
    have hkN : k < N := lt_of_lt_of_le hk hM
    have h := congrArg (fun p => Polynomial.coeff p k) (PowerSeries.trunc_trunc_mul_trunc (n := N) f g)
    simp only [PowerSeries.coeff_trunc, if_pos hkN, ← Polynomial.coe_mul, Polynomial.coeff_coe] at h
    rw [Polynomial.coeff_sub, h, PowerSeries.coeff_trunc, if_pos hkN, sub_self]
  have e1 := h1 N hN1
  have e2 := h2 N hN2
  have hid : c * d - (PowerSeries.trunc N (f * g)).eval a =
      c * (d - (PowerSeries.trunc N g).eval a) + (PowerSeries.trunc N g).eval a *
        (c - (PowerSeries.trunc N f).eval a) +
      (PowerSeries.trunc N f * PowerSeries.trunc N g - PowerSeries.trunc N (f * g)).eval a := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul]; ring
  rw [hid]
  exact add_mem (add_mem (Ideal.mul_mem_left _ _ e2) (Ideal.mul_mem_left _ _ e1)) key

end Y
end PadicSections
