import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ProductParameters
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.Background.QuadraticSymbol
import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.AutomorphicModels
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.IdentityCharacterSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalIntertwining
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LocalZetaFunction

section
variable {R : Type} [CommRing R] {n : ℕ}
def mkG (M : Matrix (Fin n) (Fin n) R) : GL (Fin n) R := if h : IsUnit M then h.unit else 1
def sI (i : ℕ) : GL (Fin n) R := mkG (of fun a b : Fin n => if (a.val = i ∧ b.val = i + 1) ∨ (a.val = i + 1 ∧ b.val = i) ∨ (a = b ∧ a.val ≠ i ∧ a.val ≠ i + 1) then 1 else 0)
def uI (i : ℕ) (y : R) : GL (Fin n) R := mkG (of fun a b : Fin n => if a = b then 1 else if a.val = i ∧ b.val = i + 1 then y else 0)
def lI (i : ℕ) (y : R) : GL (Fin n) R := mkG (of fun a b : Fin n => if a = b then 1 else if a.val = i + 1 ∧ b.val = i then y else 0)
end

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}
def PrincipalSeriesWhittakerFunction (c : k) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : ℂ := Classical.epsilon fun ℓ => IsLam v c (fun x => F (x * g)) ℓ
def IsInducedOfLevel (L : List ℂ) (t : v.adicCompletion k) (F : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := Ind (IwahoriForms.chU v L) F ∧ HasLevelAlong v (MonoidHom.id _) t F
def IsLaurentInducedFamily (t : v.adicCompletion k) (f : (Fin n → ℂ) → GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := (∀ β ∈ Tor n, IsInducedOfLevel v (List.ofFn β) t (f β)) ∧ ∀ g, LPf fun β => f β g
def IsNormalisedIntertwiningValue (μ : Measure (v.adicCompletion k)) (i : ℕ) (χ : ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) (j₀ : ℤ) (ℓ : ℂ) : Prop :=
  ∀ j ≥ j₀, (1 - χ) * ∫ y in {y : v.adicCompletion k | ‖y‖ ≤ (q v : ℝ) ^ j}, F (sI i * uI i y * g) ∂μ + χ ^ (j + 1) * (1 - 1 / (q v : ℂ)) * F g = ℓ
def NormalisedIntertwiningOperator (μ : Measure (v.adicCompletion k)) (i : ℕ) (χ : ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : ℂ := Classical.epsilon fun ℓ => ∃ j₀, IsNormalisedIntertwiningValue v μ i χ F g j₀ ℓ
def M1 (μ : Measure (v.adicCompletion k)) : Prop := μ {y | ‖y‖ ≤ 1} = 1
end

end GeneralLinearForms.LocalIntertwining
