import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.ParameterSpan
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Field F]
  [Algebra A F] [Algebra L F]

theorem place_valuation_const_eq_one₄ (P : HPlace A F) {c : A} (hc : c ≠ 0) :
    P.1.valuation (algebraMap A F c) = 1 := by
  have h1 := (P.1.valuation_le_one_iff _).2 (P.2.1 c)
  have h2 := (P.1.valuation_le_one_iff _).2 (P.2.1 c⁻¹)
  have h3 : P.1.valuation (algebraMap A F c) * P.1.valuation (algebraMap A F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have : P.1.valuation (algebraMap A F c) * P.1.valuation (algebraMap A F c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this; exact lt_irrefl _ this

theorem valuation_algebraMap_unif_lt_one (V : HPlace k L) (P : HPlace A F) (hPV : P.1.comap (algebraMap L F) = V.1)
    {t : L} (ht : IsUnif V t) : P.1.valuation (algebraMap L F t) < 1 := by
  have h := ht.1
  rw [← hPV, valuation_comap_ringHom_lt_one_iff] at h
  exact h

theorem mem_place_of_mem_span_image (V : HPlace k L) (P : HPlace A F) (hPV : P.1.comap (algebraMap L F) = V.1)
    {d : F} (hd : d ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L))) : d ∈ P.1 := by
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have : v ∈ P.1.comap (algebraMap L F) := by rw [hPV]; exact hv
    exact this
  | zero => exact P.1.zero_mem
  | add x y _ _ hx hy => exact P.1.add_mem _ _ hx hy
  | smul a x _ hx => rw [Algebra.smul_def]; exact P.1.mul_mem _ _ (P.2.1 a) hx

theorem valuation_const_add_unif_mul_eq_one (V : HPlace k L) (P : HPlace A F) (hPV : P.1.comap (algebraMap L F) = V.1)
    {t : L} (ht : IsUnif V t) {c : A} (hc : c ≠ 0) {u' : F}
    (hu' : u' ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L))) :
    P.1.valuation (algebraMap A F c + algebraMap L F t * u') = 1 := by
  have h1 := place_valuation_const_eq_one₄ P hc
  have h2 : P.1.valuation (algebraMap L F t * u') < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (valuation_algebraMap_unif_lt_one V P hPV ht)
      ((P.1.valuation_le_one_iff _).2 (mem_place_of_mem_span_image V P hPV hu'))
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [h1]; exact h2), h1]

end G
end PadicSections
