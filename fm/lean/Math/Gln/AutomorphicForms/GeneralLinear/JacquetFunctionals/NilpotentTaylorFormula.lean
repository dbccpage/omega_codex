import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BorelEquivariantFunctionals

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.JacquetFunctionals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def SquareZeroTaylorFormula : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (L : List CharacterEntry) (R : ℝ) (N : ℕ), ∃ A : ℝ, ∀ M, IsNearExponentList n L R M → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B (X : Matrix (Fin n) (Fin n) 𝕜) (t : ℝ),
  X * X = 0 → (∀ a b, ‖X a b‖ ≤ 1) → |t| ≤ 1 → PBk (N + 2) f B → (ex ((t : 𝕜) • X)).val = 1 + (t : 𝕜) • X ∧
    PBk N (fun x => f (x * ex ((t : 𝕜) • X)) - f x - t * li X f x) (A * t ^ 2 * B)

end GeneralLinearForms.JacquetFunctionals
