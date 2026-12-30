import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.ClassCoboundary
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Dx
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Dt AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Hv Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem beta_period_eq_coboundary_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x : z.G.CC} {σ : z.G.De} (h : Eqv z.β x (σ.1 x)) :
    z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Dx

end
