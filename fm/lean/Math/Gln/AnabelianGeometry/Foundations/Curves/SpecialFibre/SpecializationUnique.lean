import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibre.LyingOver
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open PadicSections.G.ArtinSchreierPicard (Val)
namespace ValuationChartEvaluation
open ZeroSetFiniteness
section M
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)
def specialFibrePointHom (hM1 : M1) (w : M.SpecialFibrePlace) : IntegralClosureSubalgebra.I b (M.ch w) →+* κ :=
  haveI := residueField_isAlgClosed_of_constants b
  resHom w.2 (rh M hM1 (chart_eq_parameter_or_inv M w) w.1)
    (fun x => val_ex (M.rd w.1).1 w.2 (rh_mem_of_red_mem M hM1 (chart_eq_parameter_or_inv M w) w (red_chart_mem_place M w) x))
theorem val_red_specialFibrePointHom (hM1 : M1) (w : M.SpecialFibrePlace) (x : IntegralClosureSubalgebra.I b (M.ch w)) : Val w.2 (M.red w.1 x.1) (specialFibrePointHom M hM1 w x) := by
  have := residueField_isAlgClosed_of_constants b
  exact resHom_spec w.2 (rh M hM1 (chart_eq_parameter_or_inv M w) w.1)
    (fun x => val_ex (M.rd w.1).1 w.2 (rh_mem_of_red_mem M hM1 (chart_eq_parameter_or_inv M w) w (red_chart_mem_place M w) x)) x
theorem specialFibrePointHom_const (hM1 : M1) (w : M.SpecialFibrePlace) (c : b.O) : specialFibrePointHom M hM1 w (cst (M.ch w) c) = b.r c := by
  have h1 := val_red_specialFibrePointHom M hM1 w (cst (M.ch w) c)
  have h2 : Val w.2 (M.red w.1 (cst (M.ch w) c).1) (b.r c) := by
    show Val w.2 (M.red w.1 (algebraMap Ω F c.1)) (b.r c)
    rw [red_alg M w.1 c]; exact val_alg _
  exact val_uniq h1 h2
theorem exists_place_over_special_point (hM1 : M1) (w : M.SpecialFibrePlace) : ∃ Q, M.PlaceReducesTo₂ Q w := by
  obtain ⟨Q, hQ, hρ⟩ := lo M (chart_eq_parameter_or_inv M w) (specialFibrePointHom M hM1 w) (specialFibrePointHom_const M hM1 w)
  refine ⟨Q, fun a ha => ⟨rho M Q hQ ⟨a, ha⟩, rho_spec M Q hQ ⟨a, ha⟩, ?_⟩⟩
  rw [hρ]; exact val_red_specialFibrePointHom M hM1 w ⟨a, ha⟩
theorem false_of_Ov_of_red_mem_of_red_not_mem {Q : HPlace Ω F} {w w' : M.SpecialFibrePlace} (h : M.PlaceReducesTo₂ Q w) (h' : M.PlaceReducesTo₂ Q w')
    (ht : M.red w.1 M.t ∈ w.2.1) (ht' : M.red w'.1 M.t ∉ w'.2.1) : False := by
  obtain ⟨c1, hq1, -⟩ := h M.t (by rw [ch_eq_t_of_red_mem M ht]; exact IntegralClosureSubalgebra.mem_u _)
  obtain ⟨c2, hq2, hw2⟩ := h' M.t⁻¹ (by rw [chart_eq_inv_of_red_not_mem M ht']; exact IntegralClosureSubalgebra.mem_u _)
  rw [red_t_inv M] at hw2
  have hr2 : b.r c2 = 0 := val_uniq hw2 (val_zero_of_lt (inv_max ht'))
  have hm := val_mul hq1 hq2 (mem_of_val' hq2)
  rw [mul_inv_cancel₀ (IntegralClosureSubalgebra.t_ne M), ← map_one (algebraMap Ω F)] at hm
  have h1 : (c1 * c2 : b.O) = 1 := Subtype.ext (val_const_eq hm).symm
  have h2 := congrArg b.r h1
  rw [map_mul, hr2, mul_zero, map_one] at h2
  exact zero_ne_one h2
theorem ch_eq_of_Ov {Q : HPlace Ω F} {w w' : M.SpecialFibrePlace} (h : M.PlaceReducesTo₂ Q w) (h' : M.PlaceReducesTo₂ Q w') : M.ch w = M.ch w' := by
  by_cases ht : M.red w.1 M.t ∈ w.2.1 <;> by_cases ht' : M.red w'.1 M.t ∈ w'.2.1
  · rw [ch_eq_t_of_red_mem M ht, ch_eq_t_of_red_mem M ht']
  · exact (false_of_Ov_of_red_mem_of_red_not_mem M h h' ht ht').elim
  · exact (false_of_Ov_of_red_mem_of_red_not_mem M h' h ht' ht).elim
  · rw [chart_eq_inv_of_red_not_mem M ht, chart_eq_inv_of_red_not_mem M ht']
theorem place_over_iff_samePoint {Q : HPlace Ω F} {w : M.SpecialFibrePlace} (h : M.PlaceReducesTo₂ Q w) (w' : M.SpecialFibrePlace) : M.PlaceReducesTo₂ Q w' ↔ M.SameChartValues w w' := by
  constructor
  · intro h' a ha
    obtain ⟨c1, hq1, hw1⟩ := h a ha
    obtain ⟨c2, hq2, hw2⟩ := h' a (by rw [← ch_eq_of_Ov M h h']; exact ha)
    have : c1 = c2 := Subtype.ext (val_uniq hq1 hq2)
    subst this
    exact ⟨b.r c1, hw1, hw2⟩
  · intro hs a ha
    rw [← chart_eq_of_samePoint M hs] at ha
    obtain ⟨c, hq, hw⟩ := h a ha
    obtain ⟨c3, h3, h3'⟩ := hs a ha
    rw [val_uniq h3 hw] at h3'
    exact ⟨c, hq, h3'⟩
end M
end ValuationChartEvaluation
end PadicSections.G.LocalCurveModels
