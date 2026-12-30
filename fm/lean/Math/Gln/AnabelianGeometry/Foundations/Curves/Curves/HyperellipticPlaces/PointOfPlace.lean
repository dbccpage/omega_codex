import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.FirstChart
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.SecondChart
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticPlaces.Algebraicity

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

theorem placeAtSomeChartPoint_holds : PlaceAtSomeChartPoint.{u} := by
  intro K F _ _ _ _ f g C hS V
  have hdeg : f.natDegree ≤ 2 * g + 2 := by rcases hS.2.2.2 with h | h <;> omega
  by_cases hx : V.1.valuation C.x ≤ 1
  · left
    obtain ⟨a, ha⟩ := PlaceChartPoint.chart1 C V hx
    have h2 : V.1.valuation (C.y ^ 2 - algebraMap K F (f.eval a)) < 1 := by
      rw [C.eq]; exact PlaceChartPoint.aeval_sub V ha f
    obtain ⟨b, -, hb⟩ := PlaceChartPoint.sqrt V h2
    exact ⟨a, b, ha, hb⟩
  · right
    push Not at hx
    have ht : V.1.valuation C.x⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx
    obtain ⟨w, -, hw⟩ := PlaceChartPoint.sqrt V (PlaceChartPoint.inf_sq C g hdeg V ht)
    exact ⟨w, by rw [map_zero, sub_zero]; exact ht, hw⟩

theorem placePointOnCurve_holds : PlacePointOnCurve.{u} := by
  intro K F _ _ _ _ f g C hS V
  have hdeg : f.natDegree ≤ 2 * g + 2 := by rcases hS.2.2.2 with h | h <;> omega
  have fin : ∀ {z : F} {c d : K}, V.1.valuation (z - algebraMap K F c) < 1 →
      V.1.valuation (z - algebraMap K F d) < 1 → d = c := by
    intro z c d h1 h2
    have e : algebraMap K F (d - c) = (z - algebraMap K F c) - (z - algebraMap K F d) := by
      rw [map_sub]; ring
    have : V.1.valuation (algebraMap K F (d - c)) < 1 := by
      rw [e]; exact lt_of_le_of_lt (V.1.valuation.map_sub _ _) (max_lt h1 h2)
    exact sub_eq_zero.1 (PlaceChartPoint.const_eq V this)
  refine ⟨fun a b hab => ?_, fun w hw => ?_⟩
  · have h2 : V.1.valuation (C.y ^ 2 - algebraMap K F (f.eval a)) < 1 := by
      rw [C.eq]; exact PlaceChartPoint.aeval_sub V hab.1 f
    exact fin h2 (PlaceChartPoint.sq_sub V hab.2)
  · have ht : V.1.valuation C.x⁻¹ < 1 := by
      have := hw.1; rwa [map_zero, sub_zero] at this
    exact fin (PlaceChartPoint.inf_sq C g hdeg V ht) (PlaceChartPoint.sq_sub V hw.2)

theorem PlaceChartPoint.resid {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] {f : K[X]}
    (C : KCurve K F f) (V : PadicSections.B.HPlace K F) (h : F) (hv : V.1.valuation h ≤ 1) :
    ∃ c : K, V.1.valuation (h - algebraMap K F c) < 1 := by
  by_contra H
  push Not at H
  have hT := PlaceChartPoint.transc V H
  have := PlaceChartPoint.trivOn V hv H
  by_cases hx : V.1.valuation C.x ≤ 1
  · obtain ⟨a, ha⟩ := PlaceChartPoint.chart1 C V hx
    set s := C.x - algebraMap K F a with hsdef
    have hxs : C.x ∈ IntermediateField.adjoin K ({s} : Set F) := by
      have : C.x = s + algebraMap K F a := by rw [hsdef]; ring
      rw [this]
      exact add_mem (IntermediateField.mem_adjoin_simple_self K s)
        (IntermediateField.algebraMap_mem _ a)
    have hys : C.y ^ 2 = aeval s (f.comp (X + Polynomial.C a)) := by
      rw [C.eq, aeval_comp]; simp [hsdef]
    have hal := PlaceChartPoint.alg C (f.comp (X + Polynomial.C a)) hxs hys hT
    have hs0 : s ≠ 0 := by
      intro h0
      apply C.tr
      exact ⟨X - Polynomial.C a, X_sub_C_ne_zero a, by simpa [hsdef] using h0⟩
    exact Valuation.transcendental_of_ne_one (IntermediateField.adjoin K ({h} : Set F)) s hs0
      ha.ne hal
  · push Not at hx
    have hal := PlaceChartPoint.alg C f (IntermediateField.mem_adjoin_simple_self K C.x) C.eq hT
    exact Valuation.transcendental_of_ne_one (IntermediateField.adjoin K ({h} : Set F)) C.x
      (PlaceChartPoint.x_ne C) hx.ne' hal

theorem hyperellipticPlaceDegreeOne_holds : HyperellipticPlaceDegreeOne.{u} := by
  intro K F _ _ _ _ f g C hS V
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have nz : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    intro h0
    rw [Submodule.Quotient.mk_eq_zero] at h0
    change V.1.valuation (1 : F) < 1 at h0
    rw [map_one] at h0
    exact lt_irrefl _ h0
  rw [PadicSections.B.HPlace.deg, finrank_eq_one_iff_of_nonzero' _ nz]
  intro w
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨c, hc⟩ := PlaceChartPoint.resid C V (z : F) ((V.1.valuation_le_one_iff _).2 z.2)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  change V.1.valuation ((c • (1 : F)) - (z : F)) < 1
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap]
  exact hc

end K
end PadicSections

end
