import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.RootsModuloMaximalIdeal
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.QuadraticRepresentation

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace PlaceChartPoint

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem const_eq (V : PadicSections.B.HPlace K F) {c : K} (h : V.1.valuation (algebraMap K F c) < 1) :
    c = 0 := by
  by_contra hc
  rw [cval V c hc] at h
  exact lt_irrefl _ h

theorem sq_sub (V : PadicSections.B.HPlace K F) {z : F} {w : K}
    (h : V.1.valuation (z - algebraMap K F w) < 1) :
    V.1.valuation (z ^ 2 - algebraMap K F (w ^ 2)) < 1 := by
  have hz : V.1.valuation z ≤ 1 := le_of_lt_sub V h
  have e : z ^ 2 - algebraMap K F (w ^ 2) = (z - algebraMap K F w) * (z + algebraMap K F w) := by
    rw [map_pow]; ring
  rw [e]
  exact mul_lt V h ((V.1.valuation.map_add _ _).trans (max_le hz (cle V w)))

theorem triv [IsAlgClosed K] (V : PadicSections.B.HPlace K F) {s : F} (hs : V.1.valuation s ≤ 1)
    (H : ∀ c : K, 1 ≤ V.1.valuation (s - algebraMap K F c)) :
    ∀ l ∈ IntermediateField.adjoin K ({s} : Set F), V.1.valuation l ≤ 1 := by
  intro l hl
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K l).1 hl
  by_cases hq : aeval s q = 0
  · rw [hq, div_zero, map_zero]; exact zero_le
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 : 1 ≤ V.1.valuation (aeval s q) := by
    by_contra hh
    push Not at hh
    obtain ⟨c, hc⟩ := split V hq0 hh
    exact absurd hc (not_lt.2 (H c))
  rw [map_div₀]
  exact div_le_one_of_le₀ ((aeval_le V hs r).trans h1) zero_le

theorem trivOn [IsAlgClosed K] (V : PadicSections.B.HPlace K F) {s : F} (hs : V.1.valuation s ≤ 1)
    (H : ∀ c : K, 1 ≤ V.1.valuation (s - algebraMap K F c)) :
    V.1.valuation.IsTrivialOn (IntermediateField.adjoin K ({s} : Set F)) := by
  refine ⟨fun a ha => ?_⟩
  have ha' : (a : F) ≠ 0 := by simpa using ha
  have h1 := triv V hs H a a.2
  have h2 := triv V hs H (a : F)⁻¹ (IntermediateField.inv_mem _ a.2)
  change V.1.valuation (a : F) = 1
  refine le_antisymm h1 ?_
  have h3 : V.1.valuation (a : F) * V.1.valuation (a : F)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha', map_one]
  calc (1 : V.1.ValueGroup) = _ := h3.symm
    _ ≤ V.1.valuation (a : F) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

theorem transc [IsAlgClosed K] (V : PadicSections.B.HPlace K F) {s : F}
    (H : ∀ c : K, 1 ≤ V.1.valuation (s - algebraMap K F c)) : Transcendental K s := by
  rintro ⟨p, hp, he⟩
  obtain ⟨c, hc⟩ := split V hp (by rw [he, map_zero]; exact zero_lt_one)
  exact absurd hc (not_lt.2 (H c))

theorem chart1 [IsAlgClosed K] {f : K[X]} (C : KCurve K F f) (V : PadicSections.B.HPlace K F)
    (hx : V.1.valuation C.x ≤ 1) : ∃ a : K, V.1.valuation (C.x - algebraMap K F a) < 1 := by
  by_contra H
  push Not at H
  have T := triv V hx H
  apply V.2.2
  refine eq_top_iff.2 (fun z _ => (V.1.valuation_le_one_iff z).1 ?_)
  obtain ⟨A, hA, B, hB, rfl⟩ := rep C (IntermediateField.mem_adjoin_simple_self K C.x) z
  have hy : V.1.valuation C.y ≤ 1 := le_one_of_sq V (by rw [C.eq]; exact aeval_le V hx f)
  refine (V.1.valuation.map_add _ _).trans (max_le (T A hA) ?_)
  rw [map_mul]
  calc V.1.valuation B * V.1.valuation C.y ≤ 1 * 1 := mul_le_mul' (T B hB) hy
    _ = 1 := one_mul 1

end PlaceChartPoint
end K
end PadicSections

end
