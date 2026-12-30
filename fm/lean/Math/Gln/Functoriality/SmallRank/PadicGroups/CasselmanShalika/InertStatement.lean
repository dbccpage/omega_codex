import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.IwahoriSubgroup
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] {n : ℕ}
def tU (μ : Fin n → ℤ) : OddUnitaryAtPlace n v := mG (tμ n v μ)
def δU (v : Pl F) (μ : Fin n → ℤ) : ℝ := ∏ i : Fin n, qv v ^ (-((n : ℤ) - i) * μ i)
def unramifiedPrincipalSeriesUnitary (z : Fin n → ℂˣ) : Set (OddUnitaryAtPlace n v → ℂ) := {f | FSmooth f ∧ ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ (μ : Fin n → ℤ),
  ∀ k ∈ OddUnitaryIntegralSubgroup n v, (mat k).IsDiag → ∀ g, f (tU μ * k * u * g) = (∏ i, (z i : ℂ) ^ μ i) * (δU v μ : ℂ) * f g}
def chU (ψ : AddChar (Fv F v) Circle) (x : OddUnitaryAtPlace n v) : ℂ := ((ψ (whittakerArgument x) : ℂ))⁻¹
variable (n v) in
def StCore : Prop := IsOddUnramifiedInvolution v → ∀ ψ : AddChar (Fv F v) Circle, Continuous ψ → Unram v ψ → (∀ x, ψ (star x) = ψ x) →
  ∀ 𝒲 : Submodule ℂ (OddUnitaryAtPlace n v → ℂ), IrrAdmFn 𝒲 → (∀ W ∈ 𝒲, ∀ x ∈ OddUnitaryBorelRadical n (Fv F v), ∀ g, W (x * g) = chU ψ x * W g) →
  (∀ lam : (OddUnitaryAtPlace n v → ℂ) →ₗ[ℂ] ℂ, (∀ x ∈ OddUnitaryBorelRadical n (Fv F v), ∀ W ∈ 𝒲, lam (rt x W) = chU ψ x * lam W) →
    ∃ c : ℂ, ∀ W ∈ 𝒲, lam W = c * W 1) →
  (∀ W ∈ 𝒲, (∀ k ∈ OddUnitaryIntegralSubgroup n v, rt k W = W) → W 1 = 0 → W = 0) →
  ∀ W ∈ 𝒲, W 1 = 1 → (∀ k ∈ OddUnitaryIntegralSubgroup n v, rt k W = W) →
  ∃ z : Fin n → ℂˣ, AutomorphicRepresentationsGL.Sp.SubFn (unramifiedPrincipalSeriesUnitary z) 𝒲 ∧ ∀ μ : Fin n → ℤ,
    W (tU μ) = if Antitone μ ∧ 0 ≤ lastZ μ then (δU v μ : ℂ) * symplecticCharacter μ (symplecticEigenvalues z) else 0
def StTr : Prop := (∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  (n : ℕ), 1 ≤ n → StCore v n) → TSphOne → ForAllCMPlaces fun _ _ _ _ n v ψ => Odd ψ → ∀ 𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ),
    IsUnitaryWhittakerModel ψ 𝒲 → ∀ W ∈ 𝒲, IsNormalizedSphericalOddUnitary W → ¬ Split v → ∃ z, AutomorphicRepresentationsGL.Sp.SubFn (unramifiedPrincipalSeriesInert v z) 𝒲 ∧ UnitaryCasselmanShalikaFormula (fun _ => uEig z) W
end UnitaryLift.UnitaryCasselmanShalika₂
