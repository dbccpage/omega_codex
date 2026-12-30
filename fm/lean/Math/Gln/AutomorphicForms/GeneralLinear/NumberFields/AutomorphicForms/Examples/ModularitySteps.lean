import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ClassicalConverseTheorem.IntegerExponents
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.BaseData
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.ClassicalAdelicCorrespondence

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open FiniteCoverTheory.Statement (IsMaassEigenform IsHolomorphicEigenform)
open FiniteCoverTheory.Rational (OnGroup turn der)
open GaussianCohomology.Weil (SmoothEquations)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsSmoothOnRealGroup)
open scoped MatrixGroups Classical ContDiff

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms

def St_even : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E) (r : Gal(E/ℚ) →* GL (Fin 2) ℂ), FiniteCoverTheory.Statement.IsIrreducible r ∧ Nonempty (E →+* ℝ)
def Trivial (φ : G ℚ 2 → ℂ) (b : ℕ → ℂ) : Prop := RamanujanSelberg.IsCuspForm φ ∧ ∀ᶠ v in cofinite, Sat v φ (two (b (nm v)) 1)
def St_onto : Prop := MainTheorems₃.Result → ∃ B : ClassicalNewforms.Base, ∀ φ b, Trivial φ b → ∃ ρ : ClassicalNewforms.Rep B.Z 2, (∀ t, ρ (B.Z.real t) = 1) ∧
  (ModelCorollaries.Statement.IsIrreducible fun z => (ρ z).1) ∧ ∀ᶠ p : Nat.Primes in cofinite, (ρ (B.θ p)).1.charpoly.roots = two (b p) 1
def St_eqn : Prop := MainTheorems₃.Result → ∀ φ b (w : ℕ), Trivial φ b → Odd w → (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {(w : ℂ) / 2, -((w : ℂ) / 2)}) →
  ∃ N : ℕ, ∃ β ε, EpsilonFactors₂.HasRationalFunctionalEquation β ((ClassicalNewforms.ArchimedeanType.hol w).shifts 0 1) N ε ∧ ∀ᶠ p : Nat.Primes in cofinite, β p = two (b p) 1
def St_back : Prop := MainTheorems₃.Result → ∀ φ b (w : ℕ), Trivial φ b → Odd w → (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ φ {(w : ℂ) / 2, -((w : ℂ) / 2)}) →
  ∃ N, ∃ f : CuspForm (Gamma0 N) (w + 1), ∃ c ξ, ClassicalNewforms.Normal (.hol w) (1 : DirichletCharacter ℂ N) f c 0 ξ ∧ (∀ n, (qExpansion 1 f).coeff n = rt n ^ w * c n) ∧ ∀ᶠ p : ℕ in atTop, p.Prime → c p = b p
def ModularityExamplesConclusion : Prop := QuarterAndConditionalExamples

end GeneralLinearForms.Examples₂
