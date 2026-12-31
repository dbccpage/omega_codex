import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
def ClosedSurfaceCurveCriterion : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) →
  ((∃ p, p.Prime ∧ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π) ↔ {p | ∃ _ : Fact (Nat.Prime p), LayerCohomologyPowerIsMotivic p {{1}} j π}.Infinite)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
