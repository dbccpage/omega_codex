import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.TowerOfLevels.Definitions.TowerStatements

section
namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Dx
open AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Dt AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Hv Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem beta_period_coboundary {X : Ctx p} {M : Mod X} (z : Pt M) {x : z.G.CC} {σ : z.G.De} (h : Eqv z.β x (σ.1 x)) :
    z.β (z.P x σ) = σ.1 x - x := by
  obtain ⟨a, ha⟩ := h
  exact Classical.epsilon_spec (p := fun a => z.β a = σ.1 x - x) ⟨a, by rw [ha]; ring⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.PointsSpecialisationsForms.Dx
end
