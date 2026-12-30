import Gln.Functoriality.SmallRank.AutomorphicForms.TemperedForms.Statement
open NumberField IsDedekindDomain
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
def TwistFamilyNonemptyNoEisenstein : Prop := ∀ (n d n0 : ℕ), 1 ≤ n → ∃ κ1 : ℝ, ∀ κ ≥ κ1,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n), InputsAB ψ m → InputsExt F S0 n → InputsLoc5 ψ m σ0 ℒ M →
  LBasic ψ m σ0 ℒ → IsGenericAtExceptionalPlaces ψ m σ0 → ∃ σ, InT ψ m σ0 σ
end TemperedForms
