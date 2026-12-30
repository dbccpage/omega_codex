import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibreConductor.Part02
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
theorem inv_max {κ L : Type} [Field κ] [Field L] [Algebra κ L] {W : HPlace κ L} {x : L} (hx : x ∉ W.1) :
    W.1.valuation x⁻¹ < 1 := by
  have h1 : 1 < W.1.valuation x := by
    by_contra h; exact hx ((W.1.valuation_le_one_iff x).1 (not_lt.1 h))
  rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
theorem chart_eq_parameter_or_inv (w : M.SpecialFibrePlace) : M.ch w = M.t ∨ M.ch w = M.t⁻¹ := by
  unfold GaussModel.ch; split_ifs <;> simp
theorem red_chart_mem_place (w : M.SpecialFibrePlace) : M.red w.1 (M.ch w) ∈ w.2.1 := by
  by_cases h : M.red w.1 M.t ∈ w.2.1
  · rw [ch_eq_t_of_red_mem M h]; exact h
  · rw [chart_eq_inv_of_red_not_mem M h, red_t_inv M]
    exact (w.2.1.valuation_le_one_iff _).1 (le_of_lt (inv_max h))
theorem chart_eq_of_samePoint {w w' : M.SpecialFibrePlace} (h : M.SameChartValues w w') : M.ch w = M.ch w' := by
  by_cases ht : M.red w.1 M.t ∈ w.2.1
  · have hc := ch_eq_t_of_red_mem M ht
    obtain ⟨c, _, hc'⟩ := h M.t (by rw [hc]; exact IntegralClosureSubalgebra.mem_u _)
    rw [hc, ch_eq_t_of_red_mem M (mem_of_val' hc')]
  · have hc := chart_eq_inv_of_red_not_mem M ht
    obtain ⟨c, h1, h2⟩ := h M.t⁻¹ (by rw [hc]; exact IntegralClosureSubalgebra.mem_u _)
    rw [red_t_inv M] at h1 h2
    have h0 : Val w.2 (M.red w.1 M.t)⁻¹ 0 := val_zero_of_lt (inv_max ht)
    have hc0 : c = 0 := val_uniq h1 h0
    subst hc0
    have ht' : M.red w'.1 M.t ∉ w'.2.1 := by
      intro hm
      have hi : (M.red w'.1 M.t)⁻¹ ∈ w'.2.1 := mem_of_val' h2
      have hne : M.red w'.1 M.t ≠ 0 := by
        intro h0'; have := red_tt M w'.1; rw [h0', zero_mul] at this; exact zero_ne_one this
      have hv := vunit (mul_inv_cancel₀ hne) hm hi
      have hv' := vunit (inv_mul_cancel₀ hne) hi hm
      unfold Val PadicSections.V.IsValueAtPlace at h2
      rw [map_zero, sub_zero] at h2
      exact (ne_of_lt h2) hv'
    rw [hc, chart_eq_inv_of_red_not_mem M ht']
theorem samePoint_refl (hM1 : M1) (w : M.SpecialFibrePlace) : M.SameChartValues w w := by
  intro a ha
  have := residueField_isAlgClosed_of_constants b
  have hm : M.red w.1 a ∈ w.2.1 := reg M (chart_eq_parameter_or_inv M w) (itV M hM1 (chart_eq_parameter_or_inv M w) ha w.1) ha w.2 (red_chart_mem_place M w)
  obtain ⟨c, hc⟩ := val_ex (M.rd w.1).1 w.2 hm
  exact ⟨c, hc, hc⟩
theorem samePoint_symm {w w' : M.SpecialFibrePlace} (h : M.SameChartValues w w') : M.SameChartValues w' w := by
  intro a ha
  rw [← chart_eq_of_samePoint M h] at ha
  obtain ⟨c, h1, h2⟩ := h a ha
  exact ⟨c, h2, h1⟩
theorem samePoint_trans {w w' w'' : M.SpecialFibrePlace} (h : M.SameChartValues w w') (h' : M.SameChartValues w' w'') : M.SameChartValues w w'' := by
  intro a ha
  obtain ⟨c, h1, h2⟩ := h a ha
  rw [chart_eq_of_samePoint M h] at ha
  obtain ⟨c', h3, h4⟩ := h' a ha
  rw [val_uniq h2 h3] at h1
  exact ⟨c', h1, h4⟩
theorem Sm_equivalence (hM1 : M1) : Equivalence M.SameChartValues := ⟨samePoint_refl M hM1, samePoint_symm M, samePoint_trans M⟩
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
