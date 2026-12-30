import Gln.Functoriality.SmallRank.AutomorphicForms.FourierExpansion.SatakeBound
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathGeneralLinear.Main
open NumberField
namespace LocalHarmonicAnalysis
open SymplecticTransfer AdelicSymplecticBasics
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
theorem inFourier' (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) : InFourier ψ l := inFourier hn ψ l (inBddL hn l)
theorem halfBd (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) : HalfBd ψ l := fun ρ hρ 𝒰 h =>
  have : NeZero n := ⟨by omega⟩
  halfBdC hn ψ l ρ hρ 𝒰 h fun _ hφ s => RestrictedProductFlath.flath_whittaker_factorization_levi hρ h hφ s
theorem inFlathL' (hn : 1 ≤ n) (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) : FlathUniquenessGL ψ l :=
  inFlathL hn ψ l (fun ρ hρ φ hφ => (inFourier' hn ψ l ρ hρ φ hφ).1) (halfBd hn ψ l)
end LocalHarmonicAnalysis
