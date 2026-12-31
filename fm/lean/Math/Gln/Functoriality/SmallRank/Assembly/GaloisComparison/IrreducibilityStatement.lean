import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.CharacterTwistStatement

namespace GaloisComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.AutomorphicData SymmetricPowerDeduction.Loc NumberField

def IsPhi {W : SymmetricPowerDeduction.AutomorphicData} {K : TotallyRealSubfield} (m : ℕ) (τ : W.Cusp K) (v₀ : TotallyRealFieldFinitePlace K) : Prop :=
  ∃ (_ : CharZero (v₀.adicCompletion K.K)) (𝒲 : Type) (_ : Group 𝒲)
    (D : LiftingRingComputation.Dyadic (v₀.adicCompletion K.K) (AlgebraicClosure (v₀.adicCompletion K.K)) 𝒲 m),
    ∀ θ : (D.K.fixingSubgroup.comap D.ι) →* ℂˣ,
      (∀ h : D.K.fixingSubgroup.comap D.ι,
        (D.ι h D.α = D.α ∧ θ h = 1) ∨ (D.ι h D.α = -D.α ∧ θ h = -1)) →
      ∃ U : Fin (sup (W.par τ (.inl v₀))).card → Subrepresentation (LiftingRingComputation.inducedTwistDet _ θ),
        (∀ b, U b ≠ ⊥) ∧ iSupIndep (fun b => (U b).toSubmodule) ∧ ⨆ b, (U b).toSubmodule = ⊤

def TransferAutomorphicProperties (W : SymmetricPowerDeduction.AutomorphicData) : Prop := ∀ (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K),
  (2 * n + 1).Prime → Dv v₀ 2 → (∀ v, Spread 1 (lam v)) → ∀ τ ∈ W.T K n lam v₀,
    W.rank τ = 2 * n + 1 ∧ SD τ ∧ HasTrivialCentralCharacter τ ∧ IsPhi (2 * n + 1) τ v₀ ∧ ∀ v, reP (W.par τ) v =
      (.inl (decide (Odd n), 0), 0) ::ₘ
        Finset.univ.val.map fun i => (.inr (⟨2 * (lam v i - 1) + 2, by omega⟩, 0), 0)

def TransferIrreducibilityReduction : Prop := ∀ W : SymmetricPowerDeduction.AutomorphicData, LocalFacts W → AutFacts W → TransferAutomorphicProperties W → TwistFamilyLocalParameters W

def PolarCheck : Prop := ∀ (m : ℕ) (ι : PrimeWithPadicComplexIso) (K : TotallyRealSubfield) (r : MatrixGaloisRep ι K) (ρ : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol ι.l))
  (E₀ : CharactersWithLocalConditions.Fld), Odd m → TwIso r ρ → r.Orth → AutomorphyLiftingStatement.IsHom (CharactersWithLocalConditions.Gal K.K) ρ → AutomorphyLiftingStatement.Polar K.K E₀ ρ

def ConclusionOfAutomorphicHypotheses : Prop := ∀ W : SymmetricPowerDeduction.AutomorphicData, NumberTheoryFacts → LocalFacts W → AutFacts W → GalFacts W →
  Serre W → ConverseTheoremPrimeRank W → TransferAutomorphicProperties W → PartialRankinSelbergProperty W →
  (∀ m : ℕ, m.Prime → m ≠ 2 → ∃ (W9 : AutomorphyLiftingStatement.World m) (J : ℕ) (Q : ℕ → ℕ),
    Nonempty (SelfDualFormsDictionary W9 W) ∧ GaloisComparisonHypotheses W9 J Q) →
  Hyp W ∧ C1 W ∧ WeakTensorProductTransfer W ∧ C2 W ∧ TemperedAECriterion W ∧ ArchimedeanTemperedOfTemperedAE W ∧ RamanujanRankLeFive₂ W ∧ SymmetricPowerIsobaricLift W ∧ RamanujanSelbergRankTwo W

end GaloisComparison
