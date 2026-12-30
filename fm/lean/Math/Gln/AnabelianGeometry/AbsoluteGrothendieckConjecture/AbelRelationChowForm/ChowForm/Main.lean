import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.ChowForm.FormAtPoint

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open MvPolynomial AbsoluteGrothendieck.L0
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem chowFormExistence_of_specialisation : PointsSpecialisationsForms.CurveSpecialisationProperties p → PointsSpecialisationsForms.LinearProductSpecializes p → PointsSpecialisationsForms.ChowFormExistence p := by
  intro hSP hPLC CC _ _ _ n δ θ Y V hCrv hV
  obtain ⟨Ch, c, hc, hCh, -, ⟨c0, hc0, hsw⟩, hI⟩ := exists_symmetric_isChowForm hSP θ Y V hCrv hV
  obtain ⟨hθ, hYi, -, -⟩ := hCrv
  exact ⟨trdeg_eq_one_and_specialisation_of_fibre hSP θ hθ Y hYi V hV Ch c hc hCh, Ch, hI, ⟨c0, hc0, hsw⟩,
    fun δ' Ch' h' => isChowForm_unique θ hθ V (fun y hy => ((hV y).mp hy).1) Ch Ch' hI h',
    fun Ω _ _ _ t => chowForm_at_point_eq_linProd hSP hPLC θ hθ Y hYi V hV Ch c hc hCh c0 hc0 hsw Ω t⟩

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
