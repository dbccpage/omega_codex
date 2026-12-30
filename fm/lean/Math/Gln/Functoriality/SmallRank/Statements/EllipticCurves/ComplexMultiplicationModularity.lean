import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
open NumberField
open scoped Classical
noncomputable section
namespace EllipticTateModule
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
abbrev Pts : Type := (W.baseChange (AlgebraicClosure K)).toAffine.Point
def IsRational (f : Pts W → Pts W) : Prop := ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) (AlgebraicClosure K),
  {P : Pts W | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧ q₂.eval ![x, y] ≠ 0 ∧
    ∃ h', f P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite
def HasComplexMultiplication₂ : Prop := ∃ f : Pts W →+ Pts W, IsRational W f ∧ ∀ n : ℤ, ∃ P, f P ≠ n • P
def IsModular : Prop := ∃ S : RamanujanSelberg.RealIsobaricSum K, S.rank = 2 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, -1 / 2}) ∧
  ∀ v, TotallyRealModularity.Good W v → ∃ α β : ℂ, S.HasIsobaricSatakeParameters v {α, β} ∧ α * β = 1 ∧ (√(TotallyRealModularity.q v) : ℝ) * (α + β) = TotallyRealModularity.a W v
def CMEllipticCurveModularHasseWeil : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic],
  HasComplexMultiplication₂ W → IsModular W ∧ TotallyRealModularity.HasseWeil W
end EllipticTateModule
