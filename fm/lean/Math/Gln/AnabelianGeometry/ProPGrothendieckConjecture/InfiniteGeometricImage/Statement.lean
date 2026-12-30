import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statement

namespace ProPGrothendieck.SO
def CurveIffNoFiniteOrbit : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → VirtuallySolubleAction.ForAllSurfaceGroupActions₂ p K fun _ _ f _ c i => i → (c ↔ f)
def FunctionFieldQuotientCounterexample : Prop := ∀ (p : ℕ) [Fact p.Prime] (r d : ℕ), p ≠ 2 → 2 ≤ r → 1 ≤ d → ¬ VirtuallySolubleAction.ForAllSurfaceGroupActions₂ p ℚ_[p] fun g t f _ _ i => g = r → t = d → i → ¬ f
end ProPGrothendieck.SO
