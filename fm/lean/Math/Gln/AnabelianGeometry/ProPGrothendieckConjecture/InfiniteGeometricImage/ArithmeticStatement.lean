import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.NoFiniteOrbitStatement

namespace ProPGrothendieck.SO.M
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
def ArithmeticImageStatement : Prop := ForallCharZeroBaseFields fun p _ K _ => ∀ P : Set ℕ, p ∈ P → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q _ _ _ _ _ _ _ _ _ _ j π => ∀ 𝓘, IR.IsHyperbolicCurveGroup p P 𝓘 → (∀ e, ∀ x ∈ ⋃₀ 𝓘, e * j x * e⁻¹ ∈ j '' ⋃₀ 𝓘) →
  ((∀ U : OpenSubgroup Q, ∃ l : ProPLevel p (⋃₀ 𝓘), l.O.toOpenSubgroup ≤ U ∧ IR.HasInfiniteOuterImageOnLevel j π l ∧ NoFiniteCyclicOrbitOnLevel j l) ↔ SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p P 𝓘 j π ∧ ∃ l : ProPLevel p (⋃₀ 𝓘), IR.HasInfiniteOuterImageOnLevel j π l)
end ProPGrothendieck.SO.M
