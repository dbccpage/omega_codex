import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.ThirdPart.Part03.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
open ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions.T1
def A0 : Prop := ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ g (a b : Fin g → P), 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π ↔ CorrespondenceCutsOutCohomology p j π)
def CorrespondenceExamples : Prop := ∀ (p : ℕ) [Fact p.Prime], ∀ r ≥ 2, ¬ ForallGaloisGroupExtensions fun K _ P _ _ _ _ _ _ _ _ j π => NumberField K → ∀ a b : Fin r → P, AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → ¬ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p Set.univ {{1}} j π
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
