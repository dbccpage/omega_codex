import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases

namespace ProPGrothendieck.SO.S
def CompactAutomorphismMultiplier : Prop := ForallSurfaceGroups fun p _ Y => (∀ u : ℤ_[p]ˣ, IsOfFinOrder u → u ^ (p - 1) = 1) ∧ ∃ (C : Type) (_ : Group C) (_ : TopologicalSpace C) (_ : MeasureValuedCocycles.Pf C) (L : C →* MulAut Y.Q) (J : Y.Q →* C) (η : C →* ℤ_[p]ˣ) (U : OpenSubgroup C),
  Function.Injective L ∧ (∀ c : MulAut Y.Q, Continuous c → ∃ u, L u = c) ∧ (∀ q, L (J q) = MulAut.conj q) ∧ Continuous J ∧ Continuous η ∧ (∀ u v, IR.SingleIrreducibleLayer.MapActsOnSecondHomologyBy p Y.a Y.b (L u) v ↔ η u = v) ∧
    (∀ (E : Type) [TopologicalSpace E] (k : E → C), (∀ x, Continuous fun e => L (k e) x) → Continuous k) ∧ Function.Injective J ∧ ∀ q, ∀ u ∈ U, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (L (J q * u))
end ProPGrothendieck.SO.S
