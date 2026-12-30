import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement

open NumberField Filter RamanujanSelberg MvPolynomial

noncomputable section
namespace GeneralLinearForms.Link
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements

def EachDegree (K : Type) [Field K] [NumberField K] (P : ℕ → (Pl K → Multiset ℂ) → Prop) : Prop := ∀ (d c : ℕ) (S : Set (MvPolynomial (Fin (d + c + 1)) (𝓞 K))),
  GaussianCohomology.Weil.SmoothEquations (map (algebraMap (𝓞 K) K) '' S) c →
    ∀ α : Pl K → ℕ → Multiset ℂ, (∀ᶠ v in cofinite, CountsAt K d S v (α v)) → ∀ j ≤ 2 * d, P j fun v => (α v j).map (· / (√(Ideal.absNorm v.asIdeal : ℝ) ^ j : ℝ))

def VarietiesAreAlgebraic : Prop := ∀ (K : Type) [Field K] [NumberField K], EachDegree K fun j a =>
  (∀ᶠ v in cofinite, ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℂ) = FiniteCoverTheory.Statement.polynomial a j v) ∧ ∃ b, FiniteCoverTheory.Statement.IsCompatible a b j

def IsOfWeight {K : Type} [Field K] [NumberField K] (j : ℕ) (a : Pl K → Multiset ℂ) : Prop :=
  ∃ Y : RealIsobaricSum K, Y.Unitary ∧ (∀ᶠ v in cofinite, Y.HasIsobaricSatakeParameters v (a v)) ∧ ∀ τ, ∃ l, Y.HasIsobaricInfinitesimalCharacter τ l ∧ OfWeight j l

def JoinVarietiesWeight : Prop := AdelicTransferComparison.Transfers → ∀ (Q : AutomorphicGLn.Statement.RationalCuspForms) (F : AutomorphicGLn.Statement.AllForms), AutomorphicGLn.Statement.AllSatisfyClassicalTheorems Q F → FormsAsCovers.Statement.Complete Q →
  ∀ (K : Type) [Field K] [NumberField K], EachDegree K IsOfWeight

def JoinVarietiesPotential : Prop := AdelicTransferComparison.Transfers → Descent.Potential → ∀ (K : Type) [Field K] [NumberField K], AllVarietiesAt K IsAutomorphic ∧ EachDegree K IsOfWeight

end GeneralLinearForms.Link
