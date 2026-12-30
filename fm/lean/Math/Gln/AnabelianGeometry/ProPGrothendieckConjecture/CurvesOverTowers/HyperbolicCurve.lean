import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.CurveOverAlgebraicNumbers

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open IntermediateField ProPGrothendieck.Birational₂
structure HyperbolicCurve extends Fd where
  C : Set (ValuationSubring F)
  fin : C.Finite
  one : Algebra.trdeg L F = 1
  hyp : ∀ p : ℕ, p.Prime → ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p}
def HyperbolicCurve.T (X : HyperbolicCurve) : IntermediateField X.F X.Ω := fixedField ((NuS X.F X.C Set.univ).map (Ge X.F).subtype)
abbrev HyperbolicCurve.P (X : HyperbolicCurve) := X.T ≃ₐ[X.F] X.T
def HyperbolicCurve.FixesConstants₄ (X : HyperbolicCurve) (g : X.T → X.T) : Prop := ∀ z : X.T, IsAlgebraic X.L (z : X.Ω) → g z = z
def HyperbolicCurve.IsAffineCurve (X : HyperbolicCurve) : Prop := ∃ V : ValuationSubring X.Ω, IsPlaceTrivialOnConstants X.L V ∧ V.comap (algebraMap X.F X.Ω) ∈ X.C
def HasTameConstantExtension (p : ℕ) (F : Type) [Field F] : Prop := ∃ m : ℕ, ¬ p ∣ m ∧ ¬ (Polynomial.X ^ m - Polynomial.C (p : F)).Splits
def AffineCurveIsomorphismTheorem : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : HyperbolicCurve) (α : X.P ≃ₜ* Y.P), p ≠ 2 → IsGaloisOrFiniteTower ℚ_[p] n X.L → IsGaloisOrFiniteTower ℚ_[p] n Y.L → X.IsAffineCurve → HasTameConstantExtension p X.F →
  (∀ g, Y.FixesConstants₄ (α g) ↔ X.FixesConstants₄ g) ∨ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 X.L ∧ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 Y.L ∧ ¬ IsAlgClosed Y.L → ∃! θ : X.T ≃+* Y.T, ∀ g x, θ (g x) = α g (θ x)
def HyperellipticAffineCurveMembers : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → (∃ (L : Type) (_ : Field L), IsGaloisOrFiniteTower ℚ_[p] 1 L ∧ ¬ IsGaloisOrFiniteTower ℚ_[p] 0 L ∧ HasTameConstantExtension p L) ∧ HasTameConstantExtension p ℚ_[p] ∧ ∀ (n : ℕ) (L : Type) [Field L] [CharZero L] (f : Polynomial L), IsGaloisOrFiniteTower ℚ_[p] n L → HasTameConstantExtension p L → f.Separable → 3 ≤ f.natDegree →
  ∃ (X : HyperbolicCurve) (e : L ≃+* X.L) (x y : X.Ω), X.IsAffineCurve ∧ HasTameConstantExtension p X.F ∧ X.F = adjoin X.L {x, y} ∧ y ^ 2 = Polynomial.aeval x (f.map (e : L →+* X.L)) ∧ ∀ V, IsPlaceTrivialOnConstants X.L V → (V.comap (algebraMap X.F X.Ω) ∈ X.C ↔ x ∉ V)
end ProPGrothendieck.CurvesOverTowers
