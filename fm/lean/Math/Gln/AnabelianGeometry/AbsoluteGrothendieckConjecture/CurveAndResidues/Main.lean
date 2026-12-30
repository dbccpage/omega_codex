import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.VisiblePoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.DifferentialForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.ResiduesTraceForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Example

open MvPolynomial

noncomputable section

theorem pointFieldTranscendenceDegreeOne_holds : pointFieldTranscendenceDegreeOne := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH y
  exact curveAndResidues_lemma6 hK hKH h y

theorem varsAlgIndependentOverPointField_holds : varsAlgIndependentOverPointField := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH y
  exact ⟨curveAndResidues_lemma1 hKH h y, curveAndResidues_lemma2 hKH h y⟩

theorem hyperplaneSectionPoints_holds : hyperplaneSectionPoints₂ := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h Ω _ _ Q hQ hθ y hY
  obtain ⟨h0, hk⟩ := eval2_eq_zero_iff_eval2_div_eq_zero hK h Q hQ hθ y hY
  have hq0 : (fun j => Q j / Q 0) 0 = 1 := div_self h0
  have hθq : ∑ j, algebraMap HH Ω (extensionVar K d HH j) * (fun j => Q j / Q 0) j = 0 := by
    simp only [mul_div_assoc', ← Finset.sum_div, hθ, zero_div]
  obtain ⟨σ, hσι, hσu⟩ := exists_ringHom_map_point_to_hyperplane_point hK h y _ hq0 hθq hk
  obtain ⟨y', hy'⟩ := conjugate_eq_visible_point hK h y _ hq0 hθq σ hσι hσu
  refine ⟨y', Q 0, fun j => ?_⟩
  rw [← hy' j]
  field_simp

theorem weightFormPullback_holds : weightFormPullback := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h y
  exact exists_multiplier_form_eq_mul_deriv hK h y

theorem residueTraceFormula_holds : residueTraceFormula := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h a n μ hμ w
  exact trace_sum_eq_polynomial_eval_X hK h a n μ hμ w

theorem visiblePointExample_thm : visiblePointExample := by
  intro K _ _ _ _ hK HH _ _ _ _
  exact exists_visible_point_example hK HH

end
