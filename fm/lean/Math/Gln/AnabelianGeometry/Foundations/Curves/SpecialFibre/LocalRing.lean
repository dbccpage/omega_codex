import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.ClearingDenominators
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
open ZeroSetFiniteness ValuationChartEvaluation
theorem exists_chart_fraction_of_regular (hM1 : M1) {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F) (w : M.SpecialFibrePlace) (x : F) : (∀ Q, M.PlaceReducesTo₂ Q w → x ∈ Q.1) → (∀ w', M.SameChartValues w w' → x ∈ M.V w'.1) →
    ∃ s ∈ IntegralOverChart b (M.ch w), s * x ∈ IntegralOverChart b (M.ch w) ∧ Val w.2 (M.red w.1 s) 1 := by
  intro H1 H2
  by_cases hx : x = 0
  · refine ⟨1, IntegralClosureSubalgebra.mem_integralOverChart_of_mem_closure (Subring.one_mem _), by rw [hx, mul_zero]; exact IntegralClosureSubalgebra.mem_integralOverChart_of_mem_closure (Subring.zero_mem _), ?_⟩
    rw [IntegralClosureSubalgebra.red_one]; unfold Val PadicSections.V.IsValueAtPlace; simp
  obtain ⟨e, he0, hea⟩ := ex_e M hM1 w hx H1 H2
  obtain ⟨c, hc⟩ := b.ok.2.1 (specialFibrePointHom M hM1 w e)⁻¹
  refine ⟨(e * cst (M.ch w) c).1, (e * cst (M.ch w) c).2, ?_, ?_⟩
  · have : (e * cst (M.ch w) c).1 * x = algebraMap Ω F c.1 * (e.1 * x) := by
      show e.1 * algebraMap Ω F c.1 * x = _; ring
    rw [this]; exact IntegralClosureSubalgebra.mem_It_iff_mem_I.2 (mul_mem (IntegralClosureSubalgebra.mem_It_iff_mem_I.1 (IntegralClosureSubalgebra.mem_c _ c)) (IntegralClosureSubalgebra.mem_It_iff_mem_I.1 hea))
  · have h := val_red_specialFibrePointHom M hM1 w (e * cst (M.ch w) c)
    rwa [map_mul, specialFibrePointHom_const, hc, mul_inv_cancel₀ he0] at h
end PadicSections.G.LocalCurveModels
