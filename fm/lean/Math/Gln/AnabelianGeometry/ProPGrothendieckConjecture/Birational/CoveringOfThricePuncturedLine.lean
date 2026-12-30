import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.FieldTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerDefs

noncomputable section
namespace ProPGrothendieck.Birational₂
structure Bd extends Fd where
  C : Set (ValuationSubring F)
  fin : C.Finite
  one : Algebra.trdeg L F = 1
  alg : Algebra.IsAlgebraic ℚ L
  ncl : ¬ IsAlgClosed L
  hyp : ∀ p : ℕ, p.Prime → ∃ x y : Ge F, x * y * x⁻¹ * y⁻¹ ∉ NuS F C {p}
  tri : ∃ u, HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C u ∧ HyperbolicCurves.IsNonconstantCoveringUnit Set.univ F C (1 - u)
def Bd.T (X : Bd) : IntermediateField X.F X.Ω := IntermediateField.fixedField ((NuS X.F X.C Set.univ).map (Ge X.F).subtype)
abbrev Bd.P (X : Bd) := X.T ≃ₐ[X.F] X.T
def FixesAlgebraicNumbers {T : Type} [Field T] (g : T → T) : Prop := ∀ z, IsAlgebraic ℤ z → g z = z
def Bd.HasOddPrimeBaseCondition (X : Bd) : Prop := ∃ (p n : ℕ) (_ : Fact p.Prime), p ≠ 2 ∧ HyperbolicCurves.IsGaloisTowerOverSubPadic p n X.L
section
variable {X Y : Bd} (α : X.P ≃ₜ* Y.P)
def IsInducedByUniqueTowerIso : Prop := ∃! θ : X.T ≃+* Y.T, ∀ g x, θ (g x) = α g (θ x)
def Kw : Prop := ∀ g, FixesAlgebraicNumbers (α g) ↔ FixesAlgebraicNumbers g
end
def GrothendieckOverSubPadicTowers : Prop := ∀ (X Y : Bd) (α : X.P ≃ₜ* Y.P), X.HasOddPrimeBaseCondition → Y.HasOddPrimeBaseCondition → Kw α → IsInducedByUniqueTowerIso α
def GrothendieckOverRationalTowers : Prop := ∀ (n : ℕ) (X Y : Bd) (α : X.P ≃ₜ* Y.P), IsGaloisOrFiniteTower ℚ n X.L → IsGaloisOrFiniteTower ℚ n Y.L → IsInducedByUniqueTowerIso α
def ThricePuncturedLineOverAlgebraicFields : Prop := ∀ (L : Type) [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L], ¬ IsAlgClosed L → ∃ X : Bd, Nonempty (X.L ≃+* L) ∧ ∃ t, ∃ h : X.F = IntermediateField.adjoin X.L {t}, HyperbolicCurves.IsThreePointSet t (h ▸ X.C)
end ProPGrothendieck.Birational₂
