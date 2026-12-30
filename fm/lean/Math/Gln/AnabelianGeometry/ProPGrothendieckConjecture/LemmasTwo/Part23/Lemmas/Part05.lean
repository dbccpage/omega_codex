import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
open Filter Topology ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
def closedLevelWithoutFiniteOrbit : Prop := ForallMarkedExtensions fun p _ _ _ K Ω P E _ _ _ _ _ _ _ _ X => (∃ σ, ¬ IsOfFinOrder (cy p K Ω σ)) → (∀ z : P, (∀ᶠ e in 𝓝 1, ∃ q : P, e * X.j z * e⁻¹ ∈ (Cyc (q * z * q⁻¹)).map X.j.toMonoidHom) → z ∈ ⋃₀ CuspGroups₄ X.S) →
  ∀ ι, ∀ z ∉ ⋃₀ CuspGroups₄ X.S, ClassPreservedAt X ι z → ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (T : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q) (O : Subgroup P) (r : O →* Y.Q) (y : O), T.a = Y.a ∧ T.b = Y.b ∧ IsOpen (O : Set P) ∧ Continuous r ∧ Function.Surjective r ∧
  (∀ᶠ e in 𝓝 1, ∃ σ, T.HasCuspExponent σ (cy p K Ω (X.π e)) ∧ ∀ u : O, ∃ v : O, X.j v = e * X.j u * e⁻¹ ∧ r v = σ (r u)) ∧ FillsCusps₂ r (⋃₀ CuspGroups₄ X.S) (⋃₀ CuspGroups₄ T) ∧ ClassPreservedAt X ι y.1 ∧ r y ≠ 1 ∧
  ∀ x : Y.Q, (∀ᶠ e in 𝓝 (1 : E), ∀ u v : O, X.j v = e * X.j u * e⁻¹ → r u = x → ∃ q : Y.Q, r v ∈ Cyc (q * x * q⁻¹)) → x = 1
end ProPGrothendieck.MotivicMarkedExtensions.IrreducibleMotivesCurve
