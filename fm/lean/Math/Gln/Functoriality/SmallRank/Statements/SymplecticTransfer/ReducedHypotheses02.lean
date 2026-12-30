import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.BernsteinCentre
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.Admissibility
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.VolumeAndSpectrum
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.WhittakerUniqueness
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.HarishChandraXiBounds
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FiniteDimensionality
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer AdelicSymplecticBasics
def SphericalWhittakerProperties (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ (v : Pl F) (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ), Continuous ψ → ψ ≠ 1 →
    𝔣.Unr → (Antitone fun i => (z i).re) →
      ∃ W ∈ 𝔣.FamilyWhittakerModel ψ z, W ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) ∧ (Unram v ψ → W 1 = 1) ∧
        (∀ W' ∈ 𝔣.FamilyWhittakerModel ψ z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W' = W') → ∃ c : ℂ, W' = c • W) ∧
        Submodule.span ℂ (Set.range fun g => rt g W) = 𝔣.FamilyWhittakerModel ψ z
def GenericAtAllFinitePlaces (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ (v : Pl F) (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v), Continuous ψ → ψ ≠ 1 → GenericWithUniqueness 𝔣 ψ
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
  (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
structure SymplecticTransferHypotheses : Prop where
  xi : InXi' n
  kFiniteness : InKFin n
  hccusp : HarishChandraDiscreteSeriesCusp n
  vol : InVol m
  bdd : InCuspBdd m
  spec : InSpec m
  flath : FlathFactorizationSp ψ m
  e2 : E2Siegel F S0
  e4 : E4Spec F S0 n
  e5 : FlathLocalFactorGL F S0 n
  e6 : E6Satake F n
  e7 : SphericalWhittakerProperties F n
  ck : GenericExponentBound ψ m σ0
  auxiliaryFact : CasselmanShalikaSp ψ m σ0 ℒ
  whD : GenericAtAllFinitePlaces F n
  loc : ∀ v : Pf F S0, CasselmanCriterionGL v.1 ∧ CasselmanCriterionLevi v.1 n ∧ InIrrAdm v.1 ∧ BernsteinCentreOfBlock n v.1 ∧
    InSupp n (ψ.loc v) ∧ ∀ 𝔣 : Fam n v.1, CasselmanShalikaGL 𝔣 (ψ.loc v) ∧ SunFourierJacobiUniqueness (M v) 𝔣
  lbasic : LBasic ψ m σ0 ℒ
  eps : IsEps C M ε
  gam : InGamMul ψ m σ0 ℒ
  specL : InSpecL' l
  four : InFourier ψ l
  flath_levi : FlathUniquenessGL ψ l
  bddL : InBddL l
  whU : WhittakerUniqueness ψ n
  flath_semilocal : FlathFactorisation ψ m σ0
  whR : WhittakerFactorisation ψ m σ0
  rs : RankinSelbergFunctionalEquation ψ m σ0 ℒ l
  admL : EisensteinContinuation.D.InAdmL l
def SymplecticTransferReduced : Prop := ∀ (n d n0 : ℕ) (b0 : ℝ), 1 ≤ n → 0 ≤ b0 → ∃ κ0 : ℝ, ∀ κ ≥ κ0,
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
  Module.finrank ℚ F = d → S0.card = n0 → ∀ (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ)
  (ℒ : LT S0 n) (M : Mps ψ n) (φ : Datum F S0 n b0) (C : SemilocalMetaplecticCovers ψ n) (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ),
  SymplecticTransferHypotheses ψ m σ0 ℒ M C l ε → IsGenericAtExceptionalPlaces ψ m σ0 → Nice ψ m σ0 ℒ φ → ExistsMapsToInduced ψ φ
end WhittakerFunctionals
