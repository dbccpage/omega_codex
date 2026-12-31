import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.ConverseSteps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros LanglandsGroupTheory
open Automorphic (IsChar ind)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.B
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local
open GeneralLinearForms.Arcs (Bdd Growth HasRoots)

def GrowsK : Prop := ∀ (Z : Flow) θ X (A : C(Z, ℂ) → LFunctionData), Analytic θ X A → ∀ n (φ : C(Z, ℂ)), 1 ≤ n → IsChar n φ → ∃ P₀ : Finset Nat.Primes,
  ∀ (K : Type) [Field K] [NumberField K] (P : Finset Nat.Primes) (a : ℕ → Pl K → ℂ), P₀ ⊆ P →
    (∀ (p : Nat.Primes) (v : Pl K), ((p : ℕ) : 𝓞 K) ∈ v.asIdeal → (∀ i, ‖a i v‖ = if p ∈ P then 0 else 1) ∧
      (p ∉ P → ∀ j : ℕ+, ∑ i ∈ Finset.range n, a i v ^ (j : ℕ) = φ (θ p ^ (primeDegreeK v * j)))) →
    ∀ (M : ℕ) (ϑ : ℝ), 1 < ϑ → ∀ᶠ k in atTop, ∃ C, ∀ m (ψ : C(Z, ℂ)) (β : Sys K), 1 ≤ m → m ≤ M → IsChar m ψ → (∀ v, 0 ∉ β v) →
      (∀ p (j : ℕ+), (X p).E j ψ = sm β p j) → ∫ g : Z.ker, (φ * ψ) g ∂Zeros.haar Z = 0 → Growth a n ϑ k C β
def St_growthK : Prop := Size → St_cond → GrowsK
def NoPoleLargerDimension : Prop := ∀ (L : Lin) [World L] (Θ : Theta L) (Z : Flow) (N : Cover Θ Z) (K : Type) [Field K] [NumberField K] (Λ : Labels N K)
  n m (φ : Z → ℂ) (ρ : Param Λ.group m), IsChar n φ → Schur ρ → n < m → ∫ g : Z.ker, φ g * ind (fun u => (ρ u).val.trace) g.1 ∂Zeros.haar Z = 0
def ConverseBoundOverNumberField : Prop := ∀ (K : Type) [Field K] [NumberField K], WeakInduction ℚ K →
  ∀ (L : Lin) [World L] [Large L] (Θ : Theta L) (Z : Flow) (N : Cover Θ Z), Equipped L → IsAbsolute N → ∀ (Λ : Labels N K) (γ : Sys ℚ) (n : ℕ) (S₀ : Finset (Pl K)),
    LanglandsGroupTheory.Represents Θ γ → 1 ≤ n → (∀ᶠ v in cofinite, (γ v).card = n) → ∃ S ⊇ S₀, ∃ a : ℕ → Pl K → ℂ, (∀ i v, ‖a i v‖ = if v ∈ S then 0 else 1) ∧
      (∀ v ∉ S, (Multiset.range n).map (a · v) = res K γ v) ∧ ∀ m > n, ∀ ϑ > (1 : ℝ), ∀ᶠ k in atTop, ∃ C, ∀ (f : Form K) β, f.n = m → Eigen f → HasRoots f β →
        (∃ ρ : Param Λ.group f.n, Schur ρ ∧ ∀ᶠ v in cofinite, ∀ u, Λ.IsFrob v u → (ρ u).val.charpoly.roots = FunctorialLifts₂.sat f v) → Growth (fun i v => conj (a i v)) n ϑ k C β

end GeneralLinearForms.B
