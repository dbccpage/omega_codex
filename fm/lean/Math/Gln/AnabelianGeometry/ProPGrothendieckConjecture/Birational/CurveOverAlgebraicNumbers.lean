import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.CoveringOfThricePuncturedLine

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
structure CurveDefinedOverAlgebraicNumbers extends Fd where
  C : Set (ValuationSubring F)
  fin : C.Finite
  one : Algebra.trdeg L F = 1
  ncl : ¬ IsAlgClosed L
  hyp : ∀ p : ℕ, p.Prime → ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p}
  nf : ∃ (u : Ω) (A : Finset Ω), HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C u ∧ HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C (1 - u) ∧ F ⊔ algebraicClosure L Ω = adjoin L A ⊔ algebraicClosure L Ω ∧
    (∀ a ∈ A, IsAlgebraic (Algebra.adjoin ℤ {u}) a) ∧ ∀ V, IsPlaceTrivialOnConstants L V → V.comap (algebraMap F Ω) ∈ C → ∃ c, IsAlgebraic ℤ c ∧ V.valuation (u - c) ≠ 1
def CurveDefinedOverAlgebraicNumbers.T (X : CurveDefinedOverAlgebraicNumbers) : IntermediateField X.F X.Ω := fixedField ((NuS X.F X.C Set.univ).map (Ge X.F).subtype)
abbrev CurveDefinedOverAlgebraicNumbers.P (X : CurveDefinedOverAlgebraicNumbers) := X.T ≃ₐ[X.F] X.T
def CurveDefinedOverAlgebraicNumbers.FixesConstants₃ (X : CurveDefinedOverAlgebraicNumbers) (g : X.T → X.T) : Prop := ∀ z : X.T, IsAlgebraic X.L (z : X.Ω) → g z = z
def IsomorphismsOverPadicTowers : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : CurveDefinedOverAlgebraicNumbers) (α : X.P ≃ₜ* Y.P), p ≠ 2 → IsGaloisOrFiniteTower ℚ_[p] n X.L → IsGaloisOrFiniteTower ℚ_[p] n Y.L →
  (∀ g, Y.FixesConstants₃ (α g) ↔ X.FixesConstants₃ g) ∨ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 X.L ∧ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 Y.L → ∃! θ : X.T ≃+* Y.T, ∀ g x, θ (g x) = α g (θ x)
def ThricePuncturedLineOverPadicTowers : Prop := ∀ (p n : ℕ) [Fact p.Prime] (L : Type) [Field L], IsGaloisOrFiniteTower ℚ_[p] n L → ¬ IsAlgClosed L → ∃ X : CurveDefinedOverAlgebraicNumbers, Nonempty (X.L ≃+* L) ∧ ∃ t, ∃ h : X.F = adjoin X.L {t}, HyperbolicCurves.IsThreePointSet t (h ▸ X.C)
end ProPGrothendieck.Birational₂
