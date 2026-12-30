import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.Statements
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Hypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open AdelicSymplecticBasics (Pl Fv)
open SymplecticTransfer UnitaryLift
section loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def IsEntireDualZetaQuotient (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ℓ : LTv n v) (y : ZZ 𝔉) : Prop :=
  ∀ Λ, IsJacquetFunctionalOverPlaces 𝔉 ψ Λ → ∀ W ∈ 𝒲, ∀ f', UnitaryLift.FlatSec 𝔉 Λ true f' → ∃ (G : ℂ → ℂ) (X : ℝ), Differentiable ℂ G ∧
    ∀ s : ℂ, s.re < -X → G s = EvenUnitaryZetaIntegral W (f' fun j => y j + s) * UnitaryLift.iLd 𝔉 ℓ fun j => 1 / 2 - (y j + s)
variable {κ : ℝ} {ψ : UnramifiedTraceCharacter E} (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n)
def Lift2 : Prop := ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v : V E, Split v → ∀ 𝔉 : FamilyOverPlaces n v, IsUnramifiedFamily 𝔉 →
  ∀ y : ZZ 𝔉, (∀ j, (y j).re = 0) → IsEntireDualZetaQuotient (ψ.at v) 𝔉 (𝒲 v) (ℒ.at σ v) y
variable {m σ0}
def ShiftedLocalPackageProperty {φ : UnitaryLift.Datum σ0.S n 0} (pk : UnitaryLift.LocalPack m σ0 φ) (s0 : ℝ) : Prop :=
  (∃ χ : ∀ v, ZZ (φ.F v), ∀ v ∉ pk.T, UnitaryLift.Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧ IsSat (φ.F v) (χ v) ∧ (∀ j, ‖χ v j‖ = 1) ∧
    pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹) ∧
  ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v ∈ pk.T, ∀ W ∈ 𝒲 v.1, ∀ R : ℂ → ℂ,
    Differentiable ℂ R → ZId (φ.F v) (ℒ.at σ v.1) (φ.Z v) 0 (pk.c σ v) (pk.ℓA v) (pk.ℓB v) (d.fA v) (d.fB v) W R →
    analyticOrderAt (pk.p v) s0 ≤ analyticOrderAt R s0
end loc
def InfSplit (E : Type) [Field E] [NumberField E] [IsCMField E] : Prop := {v : V E | Split v}.Infinite
def TEnt : Prop := AllL fun _ _ _ _ _ _ m σ0 ℒ => Lift2 m σ0 ℒ
def TPackS : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (κ : ℝ) (ψ : UnramifiedTraceCharacter E)
  (m : BorelRadicalQuotientMeasure E n) (σ0 : Sigma0 ψ n κ) (ℒ : LT E n) (φ : UnitaryLift.Datum σ0.S n 0) (s0 : ℝ), 1 ≤ n → Unr E → InfSplit E →
  Lift m σ0 ℒ → Lift2 m σ0 ℒ → UnitaryLift.GammaFactorProportionality m σ0 ℒ → 0 < s0 → s0 < 1 / 2 → ∃ pk : UnitaryLift.LocalPack m σ0 φ, ShiftedLocalPackageProperty ℒ pk s0
def Lemma58S : Prop := ∀ (n d n0 : ℕ), 1 ≤ n → UnitaryLift.ForAllUnitaryLiftData n d n0 fun E _ _ _ _ _ m σ0 ℒ => InfSplit E → Lift2 m σ0 ℒ →
  ∀ (φ : UnitaryLift.Datum σ0.S n 0) g k (s0 : ℝ), IsNiceWithTwistFactor m σ0 ℒ φ g k → 0 < s0 → s0 < 1 / 2 →
    ∃ σ 𝒲 z L, InT m σ0 σ 𝒲 z ∧ EntireFunctionalEquation ℒ φ σ (fun s => g s * monomialTwistFactor σ0 k z) L ∧ L (1 / 2 + s0) ≠ 0
def NonVan0S : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k] (n : ℕ) (T : AutomorphicTensorProduct.Types k (2 * n + 1)), AutomorphicTensorProduct.IsUnramifiedCMField k →
  1 ≤ n → (2 * n + 1).Prime → ∃ κ0 : ℕ, ∀ l : AutomorphicTensorProduct.ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) → ∀ φ : AutomorphicTensorProduct.Datum T.S n 0, AutomorphicTensorProduct.Nice T l φ →
  ∀ s0 : ℝ, 0 < s0 → s0 < 1 / 2 → ∃ τ z, AutomorphicTensorProduct.TwZ T l τ z ∧ ∀ g L, φ.IsFunctionalEquationContinuation τ g L → L (1 / 2 + s0) ≠ 0
open AutomorphicTensorProduct AutomorphicRepresentationsGL in
def NonVanS : Prop := ForallUnramifiedCM fun k _ _ => ∀ (n : ℕ) (T : Types k (2 * n + 1)) (Y : Isob k), 1 ≤ n → (2 * n + 1).Prime → AutomorphicTensorProduct.Unit Y →
  rank Y ≤ n → (∀ v ∉ T.S, SphI Y v ∧ ∀ α ∈ satI Y v, ‖α‖ = 1) → ∃ κ0 : ℕ, ∀ l : ArithProgressionWeights k, (∀ φ, κ0 ≤ l.st φ) →
  ∀ s0 : ℝ, 0 ≤ s0 → s0 < 1 / 2 → ∃ χ τ, Fin0 χ ∧ Tw T l τ ∧ ∀ ρ ∈ Y, ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors τ (ρ.f.tw χ) P Pd ε →
    Differentiable ℂ f → RankinSelbergTheory.HasEulerProductFarRight P 1 f → f (1 / 2 + s0) ≠ 0
end UnitaryWhittaker
