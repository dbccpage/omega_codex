import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.IntegralSumExchange
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.ReducedHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace TemperedForms
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
def TransferTemperedAtFinitePlaces (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) : Prop :=
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, JacquetExponentBoundSp (𝒲 v) 0
def SubquotientOfUnitaryInduction (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) : Prop :=
  ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v, SubInd v.1 (𝒲 v) 0
def IsTemperedDatum (φ : Datum F S0 n b0) : Prop := ∀ v i, (φ.z v i).re = 0
def InfGood (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) : Prop :=
  {v | (φ.fam v).Good (ψ.loc v) ∧ ∃ χ, (φ.fam v).IsSat χ ∧
    ∀ i j, i ≤ j → (φ.fam v).y χ (φ.z v) i * (φ.fam v).y χ (φ.z v) j ≠ 1}.Infinite
def SymSquareNonvanishingAtOne (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) : Prop := ∀ (T : Finset (Pf F S0))
  (χ : ∀ v, (φ.fam v).Z), (∀ v ∉ T, (φ.fam v).Good (ψ.loc v) ∧ (φ.fam v).IsSat (χ v)) →
  ∃ G : ℂ → ℂ, MeromorphicAt G 1 ∧ meromorphicOrderAt G 1 ≤ 0 ∧ ∀ s : ℂ, 1 < s.re → G s =
    ∏' v : {v // v ∉ T}, (iSym ((φ.fam v.1).y (χ v.1) (φ.z v.1)) ((qv v.1.1 : ℂ) ^ (-s)))⁻¹
def IsPartialRankinSelbergLFunction (ℒ : LT S0 n) (𝒲 : WMs S0 n) (φ : Datum F S0 n b0) (E : ℂ → ℂ) : Prop := Differentiable ℂ E ∧
  ∀ s : ℂ, b0 + 2 ≤ s.re → E s = ∏' v, (iL ℒ (𝒲 v) (φ.fam v) fun i => s + φ.z v i)⁻¹
def NonVan (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n)
    (φ : Datum F S0 n b0) (s0 : ℝ) : Prop :=
  ∃ σ 𝒲 E, InT ψ m σ0 σ ∧ IsComp ψ m σ 𝒲 ∧ IsPartialRankinSelbergLFunction ℒ 𝒲 φ E ∧ E (1 / 2 + s0) ≠ 0
def TwistFamilyNonempty : Prop := ∀ (n d n0 : ℕ), 1 ≤ n → ∃ κ1 : ℝ, ∀ κ ≥ κ1,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n), TransferHypotheses₂ ψ m σ0 ℒ M → IsGenericAtExceptionalPlaces ψ m σ0 → ∃ σ, InT ψ m σ0 σ
def TemperedFamilyLargeKappa : Prop := ∀ (n d n0 : ℕ), 1 ≤ n → ∃ κ1 : ℝ, ∀ κ ≥ κ1,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n) (φ : Datum F S0 n (1 / 2)) (s0 : ℝ),
  TransferHypotheses₂ ψ m σ0 ℒ M → GammaRatioProportional ψ m σ0 ℒ M → IsGenericAtExceptionalPlaces ψ m σ0 → TransferTemperedAtFinitePlaces ψ m σ0 → IsTemperedDatum φ → Nice ψ m σ0 ℒ φ →
  0 ≤ s0 → s0 < 1 / 2 → (s0 = 0 → InfGood ψ φ ∧ SymSquareNonvanishingAtOne ψ φ) → NonVan ψ m σ0 ℒ φ s0
def InSym (ψ : GlobalAddCharacter F S0) (φ : Datum F S0 n b0) : Prop := ∀ (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i))
  (z : Fin β.r → ℂ), (∀ i, (z i).re = 0) → HasLocalMapToInduced ψ φ β ρ z → SymSquareNonvanishingAtOne ψ φ
def TemperedFamilyLargeKappaIsobaric : Prop := ∀ (n d n0 : ℕ), 1 ≤ n → ∃ κ1 : ℝ, ∀ κ ≥ κ1,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n) (φ : Datum F S0 n (1 / 2)) (C : SemilocalMetaplecticCovers ψ n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
  (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i)) (z : Fin β.r → ℂ) (s0 : ℝ),
  InputsAB ψ m → InputsExt F S0 n → InputsLoc5 ψ m σ0 ℒ M → LBasic ψ m σ0 ℒ →
  InputsEis ψ m σ0 ℒ M C l ε → InSym ψ φ → IsGenericAtExceptionalPlaces ψ m σ0 → SubquotientOfUnitaryInduction ψ m σ0 →
  (∀ i, (z i).re = 0) → HasLocalMapToInduced ψ φ β ρ z → IsTemperedDatum φ → Nice ψ m σ0 ℒ φ →
  0 ≤ s0 → s0 < 1 / 2 → (s0 = 0 → InfGood ψ φ) → NonVan ψ m σ0 ℒ φ s0
def TrivDatum : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F))
  (n : ℕ), ∃ φ : Datum F S0 n (1 / 2), IsTemperedDatum φ
end TemperedForms
