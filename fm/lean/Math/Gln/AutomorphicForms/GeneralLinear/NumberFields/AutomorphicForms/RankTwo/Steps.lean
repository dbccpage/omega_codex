import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.SlicesOverNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Statement

open NumberField Filter Complex RamanujanSelberg MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.B (LFunctionData Analytic)
open GeneralLinearForms.ProductsFromTransfers (tn)

section
variable {L : Lin} [World L] [Large L] {Θ : Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z} {K : Type} [Field K] [NumberField K] (Λ : Labels N K)
  [Fintype (Z ⧸ Λ.group)] (X : Nat.Primes → Slices Z) (A : C(Z, ℂ) → LFunctionData)

def Pair (n : ℕ) (φ : C(Λ.group, ℂ)) (γ : Sys K) : Prop := ∃ ρ : Param Λ.group n, (∀ u, φ u = (ρ u).val.trace) ∧
  ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = γ v
def up (φ : C(Λ.group, ℂ)) : C(Z, ℂ) := inducedContinuousMap Λ.isOpen φ

def Terms : Prop := ∀ n φ γ, Pair Λ n φ γ → (∀ᶠ p in cofinite, ∀ j : ℕ+, (X p).E j (up Λ φ) = sm γ p j) ∧
  ∀ S, IsUnimodularCuspidalOff S γ → ∀ p (j : ℕ+), (X p).E j (up Λ φ) = sm (lr γ) p j
def St_terms : Prop := NoTransfers.AutomorphyOverRat → NoTransfers.LocalFactorsProductInduction → Terms Λ X
def Factors : Prop := ∀ n φ γ, Pair Λ n φ γ → ∀ᶠ p in cofinite, ∀ m ψ τ S, Pair Λ m ψ τ → IsUnimodularCuspidalOff S τ →
  ∀ j : ℕ+, (X p).E j (up Λ (φ * ψ)) = sm (tn γ (lr τ)) p j
def St_factors : Prop := Terms Λ X → Factors Λ X
def St_cond : Prop := ∀ r (φ : C(Λ.group, ℂ)) (δ : ℝ), 1 ≤ r → IsChar r φ → 0 < δ → ∃ c > (0 : ℝ), ∀ m (ψ : C(Λ.group, ℂ)) (t : ℝ), 1 ≤ m → m ≤ r → IsChar m ψ →
  1 ≤ c * (A (up Λ ψ)).C t ∧ (A (up Λ (φ * ψ))).C t ≤ c * (A (up Λ ψ)).C t ^ (r * (1 + δ))
def St_growth : Prop := Terms Λ X → Factors Λ X → St_cond Λ A → ∀ r φ γ, 1 ≤ r → Pair Λ r φ γ →
  ∃ a : ℕ → Pl K → ℂ, Arcs.Bdd a ∧ (∀ᶠ v in cofinite, ∀ i < r, ‖a i v‖ = 1) ∧ ∀ θ > (1 : ℝ), ∀ᶠ k in atTop, ∃ C, ∀ m ψ τ S, m ≤ r → Pair Λ m ψ τ → IsUnimodularCuspidalOff S τ →
    ∫ g : Z.ker, up Λ (φ * ψ) g ∂Zeros.haar Z = 0 → Arcs.Growth a r θ k C (lr τ)
def St_pole : Prop := ∀ r m (ρ : Param Λ.group r) (φ ψ : C(Λ.group, ℂ)), Schur ρ → (∀ u, φ u = (ρ u).val.trace) → m ≤ r → IsChar m ψ →
  ∫ g : Z.ker, up Λ (φ * ψ) g ∂Zeros.haar Z ≠ 0 → ∃ t : ℝ, ∀ u : Λ.group, φ u = conj (ψ u) * exp (t * Z.pos u * I)
end

variable (K : Type) [Field K] [NumberField K]
def St_curve : Prop := ∀ (E : WeierstrassCurve K) [E.IsElliptic], (∀ (L : Lin) [World L] [Large L] (Θ : Theta L), Equipped L → LanglandsGroupTheory.Represents Θ (curveSys E)) ∧
  ∀ᶠ v in cofinite, EllipticCurves.IsGood E v ∧ (√(q v) : ℂ) * (curveSys E v).sum = EllipticCurves.trace E v
def St_artin : Prop := ∀ (L : Lin) [World L] [Large L] (Θ : Theta L), Equipped L → ∀ (d : ℕ) (r : GaloisGroup K →ₜ* GL (Fin d) ℂ), (Set.range r).Finite →
  ∃ α : Sys K, LanglandsGroupTheory.Represents Θ α ∧ ∀ᶠ v in cofinite, (α v).card = d ∧ HasPolynomial r v (pol (α v))

end GeneralLinearForms.RankTwo
