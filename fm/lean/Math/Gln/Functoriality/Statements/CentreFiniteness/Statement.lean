import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
open NumberField Matrix
open scoped ContDiff Classical
noncomputable section
namespace AutomorphicRepresentation
open RamanujanSelberg
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def D (X : Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) (φ : AdelicFunction F n) (g : G F n) : ℂ :=
  deriv (fun t : ℝ => φ (g * jArch (Matrix.isUnit_exp (t • X)).unit)) 0
def op (z : List (Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) →₀ ℂ) (φ : AdelicFunction F n) : AdelicFunction F n :=
  z.sum fun w c => c • w.foldr D φ
def IsSmoothAtInfinity (φ : AdelicFunction F n) : Prop := ∀ g, ∃ Φ : (Fin n → Fin n → InfiniteAdeleSpace F) → ℂ,
  ContDiffOn ℝ ∞ Φ {x | IsUnit (Matrix.of x).det} ∧ ∀ h, φ (g * jArch h) = Φ h.val
def Central (z : List (Matrix (Fin n) (Fin n) (InfiniteAdeleSpace F)) →₀ ℂ) : Prop :=
  ∀ h (ψ : AdelicFunction F n), IsSmoothAtInfinity ψ → op z (rt (jArch h) ψ) = rt (jArch h) (op z ψ)
def CentreCheck : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : AdelicFunction F n), SmFin φ →
  ((∃ U : Submodule ℂ (AdelicFunction F n), FiniteDimensional ℂ U ∧ φ ∈ U ∧
      AtInf fun _ _ j => ∀ u, ∀ ψ ∈ U, capelli j u ψ ∈ U) ↔
    FiniteDimensional ℂ (Submodule.span ℂ {ψ | ∃ z, Central z ∧ ψ = op z φ}))
end AutomorphicRepresentation
