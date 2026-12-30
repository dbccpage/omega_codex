import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
def SemilocalMaximalCompact (S0 : Finset (Pl F)) (n : ℕ) : Set (SAdicSymplecticGroup F S0 n) := {g | ((g, 1) : GA F S0 n) ∈ AdelicMaximalCompactSp S0 n}
def IsWhittakerMap (E : URep (SAdicSymplecticGroup F S0 n)) (T : E.E → SAdicSymplecticGroup F S0 n → ℂ) : Prop :=
  (∀ (c : ℂ) u u', E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u → E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u' → T (c • u + u') = c • T u + T u') ∧
  ∀ u, E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u → Continuous (T u) ∧ (∃ C, ∀ g, ‖T u g‖ ≤ C) ∧
    (∀ x ∈ adelicUnipotentRadicalSp S0 (wtB n), ∀ g, T u (x.1 * g) = (ψ.N (x.1, 1))⁻¹ * T u g) ∧
    ∀ η : SAdicSymplecticGroup F S0 n → ℂ, Continuous η → HasCompactSupport η →
      E.IsKFiniteVector (SemilocalMaximalCompact S0 n) (∫ g, η g • E.ρ g u ∂haarAny _) →
      T (∫ g, η g • E.ρ g u ∂haarAny _) = fun y => ∫ g, η g * T u (y * g) ∂haarAny _
def WhittakerUniqueness (n : ℕ) : Prop := ∀ (E : URep (SAdicSymplecticGroup F S0 n)) (T T' : E.E → SAdicSymplecticGroup F S0 n → ℂ), IsWhittakerMap ψ E T → IsWhittakerMap ψ E T' →
  ∃ c c' : ℂ, (c ≠ 0 ∨ c' ≠ 0) ∧ ∀ u, E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u → c • T u = c' • T' u
def Emb (σ : Submodule ℂ (GA F S0 n → ℂ)) (E : URep (SAdicSymplecticGroup F S0 n)) (j : E.E →ₗ[ℂ] (GA F S0 n → ℂ)) : Prop :=
  ∀ u, E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u → j u ∈ σ ∧ IsSmoothKFiniteSp (j u) ∧ ∀ u', E.IsKFiniteVector (SemilocalMaximalCompact S0 n) u' → ∀ g h : SAdicSymplecticGroup F S0 n,
    ∫ x in m.D, j u (x * (g, 1)) * starRingEnd ℂ (j u' (x * (h, 1))) ∂m.μ = inner ℂ (E.ρ h u') (E.ρ g u)
def FlathFactorisation : Prop := ∃ E : URep (SAdicSymplecticGroup F S0 n), ∀ σ, InT ψ m σ0 σ → ∀ φ ∈ σ, IsSmoothKFiniteSp φ →
  ∃ (N : ℕ) (j : Fin N → E.E →ₗ[ℂ] (GA F S0 n → ℂ)) (u : Fin N → E.E),
    (∀ a, Emb m σ E (j a) ∧ E.IsKFiniteVector (SemilocalMaximalCompact S0 n) (u a)) ∧ φ = ∑ a, j a (u a)
def WhittakerFactorisation : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 →
  (∀ WR W, WhittakerOccursIn ψ m σ WR → IsPureWhittakerTensorSp 𝒲 W → ∃ φ ∈ σ, IsSmoothKFiniteSp φ ∧
    ∀ g h, Wφ ψ m φ (g, h) = WR g * ∏ᶠ v, W v (spMap (finiteAdeleEval v) h)) ∧
  ∀ φ ∈ σ, IsSmoothKFiniteSp φ → ∀ N : ℕ, ∃ B, ∀ g, ∃ γ, ‖φ g‖ * (1 + htA (ιG S0 γ * g)) ^ N ≤ B
def CommonWhittakerFunction : Prop := 1 ≤ n → InputsAB ψ m → PeterWeylDensity → WhittakerUniqueness ψ n → FlathFactorisation ψ m σ0 → WhittakerFactorisation ψ m σ0 → WhittakerUniquenessSemilocal ψ m σ0
end WhittakerFunctionals
