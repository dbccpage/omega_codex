import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Zeros
open Automorphic (IsChar)

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Arcs (Bdd Growth HasRoots)

def Grows : Prop := ∀ (Z : Flow) θ X (A : C(Z, ℂ) → LFunctionData), Analytic θ X A → ∀ n (φ : C(Z, ℂ)), 1 ≤ n → IsChar n φ →
  ∃ a : ℕ → Pl ℚ → ℂ, Bdd a ∧ (∀ᶠ v in cofinite, ∀ i < n, ‖a i v‖ = 1) ∧ (HasFrobeniusEigenvalues₂ θ φ fun v => (Multiset.range n).map (a · v)) ∧
    ∀ (M : ℕ) (ϑ : ℝ), 1 < ϑ → ∀ᶠ k in atTop, ∃ C, ∀ m (ψ : C(Z, ℂ)) (β : Sys ℚ), 1 ≤ m → m ≤ M → IsChar m ψ → (∀ v, 0 ∉ β v) →
      (∀ p (j : ℕ+), (X p).E j ψ = sm β p j) → ∫ g : Z.ker, (φ * ψ) g ∂Zeros.haar Z = 0 → Growth a n ϑ k C β
def St_growth : Prop := Size → St_cond → Grows
def ConverseTheoremOnGroup : Prop := ∀ (Z : Flow) θ X (A : C(Z, ℂ) → LFunctionData), Analytic θ X A → ∀ n (φ : C(Z, ℂ)), IsIrr n φ →
  (∀ f : Form ℚ, Eigen f → f.n ≤ n → ∃ ψ, IsIrr f.n ψ ∧ HasFrobeniusEigenvalues₂ θ ψ (FunctorialLifts₂.sat f)) → ∃ (f : Form ℚ) (S : _) (a : _), Par f S a ∧ HasFrobeniusEigenvalues₂ θ φ a

end GeneralLinearForms.B
