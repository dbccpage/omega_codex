import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeometricOrbitsStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Defs

namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
def MarkedPointsCurveCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → MarkedSurfaceGroups.ForallProfiniteExtension K fun Ω Q _ _ _ _ _ _ _ _ _ _ j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q) (u : Fin (n + 1) → Multiplicative ℤ_[p] →* Q),
  MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) →
  (∀ c, Continuous (u c) ∧ u c (.ofAdd 1) = x c ∧ ∀ e, ∃ q, e * j (x c) * e⁻¹ = j (q * u c (.ofAdd (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ)) * q⁻¹)) →
  (∃ l : ProPLevel p (⋃₀ MarkedSurfaceGroups.In x), IR.HasInfiniteOuterImageOnLevel j π l) → (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (MarkedSurfaceGroups.In x) j π ↔ MarkedSurfaceGroups.NoFiniteOrbitOffMarks x j)
end ProPGrothendieck.SO.M
