import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinStatements
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.PrimitiveLocalStatements
open NumberField IsDedekindDomain
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
def TheoremA4 : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n) (φ : Datum F S0 n b0) (C : SemilocalMetaplecticCovers ψ n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ),
  InputsAB ψ m → InputsExt F S0 n → InputsLoc5 ψ m σ0 ℒ M → LBasic ψ m σ0 ℒ →
  InputsEis ψ m σ0 ℒ M C l ε → IsGenericAtExceptionalPlaces ψ m σ0 → Nice ψ m σ0 ℒ φ → ExistsMapsToInduced ψ φ
theorem theoremA4_of (hA : TheoremA3) (xs : SectionObligation) (xmt : MatrixObligation) (xb : T5Base) (xe1 : T5ExpGL) (xe2 : T5ExpG) (xir : IrreducibilityObligation) (xr1 : T5Rank1) (xfa : T5Fact) (xwh : WhittakerOfRankOneFactorization) (xiv : IntertwinerInversionObligation) (xgk : GindikinKarpelevichOfRankOne) : TheoremA4 := by
  intro n d n0 b0 hn hb
  obtain ⟨κ0, h⟩ := hA n d n0 b0 hn hb
  exact ⟨κ0, fun κ hκ F _ _ _ S0 hd h0 ψ m σ0 ℒ M φ C l ε a e i b I hg hN =>
    h κ hκ F S0 hd h0 ψ m σ0 ℒ M φ C l ε
      ⟨a, e, inputsLoc_of xs xmt xb xe1 xe2 xir xr1 xfa xwh xiv xgk ψ m σ0 ℒ M hn a.heis i, b⟩ I hg hN⟩
end SymplecticTransfer
