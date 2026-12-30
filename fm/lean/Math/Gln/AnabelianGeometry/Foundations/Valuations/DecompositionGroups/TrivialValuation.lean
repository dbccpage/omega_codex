import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.ConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Valuations.Places.ResidueSection

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

theorem valuation_eq_one_of_mem_of_inv_mem₁₄ {L : Type} [Field L] (w : ValuationSubring L) {c : L} (h0 : c ≠ 0) (h1 : c ∈ w)
    (h2 : c⁻¹ ∈ w) : w.valuation c = 1 := by
  have a1 := (w.valuation_le_one_iff c).mpr h1
  have a2 := (w.valuation_le_one_iff c⁻¹).mpr h2
  by_contra hne
  have hlt : w.valuation c < 1 := lt_of_le_of_ne a1 hne
  have := mul_lt_one_of_lt_of_le hlt a2
  rw [← map_mul, mul_inv_cancel₀ h0, map_one] at this
  exact lt_irrefl _ this

theorem valuationSubring_eq_top_of_comap_eq_top₄ {E L : Type} [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L]
    (w : ValuationSubring L) (h : w.comap (algebraMap E L) = ⊤) : w = ⊤ := by
  have hE : ∀ a : E, algebraMap E L a ∈ w := fun a => by
    have : a ∈ w.comap (algebraMap E L) := by rw [h]; exact ValuationSubring.mem_top _
    exact this
  rw [eq_top_iff]
  intro x _
  by_contra hx
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ w.zero_mem)
  set y := x⁻¹ with hyd
  have hy0 : y ≠ 0 := inv_ne_zero hx0
  have hy : w.valuation y < 1 := by rw [valuation_lt_one_iff_inv_not_mem w hy0, hyd, inv_inv]; exact hx
  have hint : IsIntegral E y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hc0 := minpoly.coeff_zero_ne_zero hint hy0
  have hev := minpoly.aeval E y
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at hev
  simp only [pow_zero, Algebra.smul_def, mul_one] at hev
  have hval : w.valuation (algebraMap E L ((minpoly E y).coeff 0)) < 1 := by
    have e := eq_neg_of_add_eq_zero_right hev
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [map_mul]
    calc w.valuation (algebraMap E L ((minpoly E y).coeff (i + 1))) * w.valuation (y ^ (i + 1))
        ≤ 1 * w.valuation (y ^ (i + 1)) :=
          mul_le_mul' ((w.valuation_le_one_iff _).mpr (hE _)) (le_refl _)
      _ = w.valuation y ^ (i + 1) := by rw [one_mul, map_pow]
      _ < 1 := pow_lt_one₀ zero_le hy (Nat.succ_ne_zero i)
  have hne : algebraMap E L ((minpoly E y).coeff 0) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (algebraMap E L).injective]; exact hc0
  have h1 := valuation_eq_one_of_mem_of_inv_mem₁₄ w hne (hE _) (by rw [← map_inv₀]; exact hE _)
  rw [h1] at hval
  exact lt_irrefl _ hval

end AffineCurveCorrespondences
end G
end PadicSections
