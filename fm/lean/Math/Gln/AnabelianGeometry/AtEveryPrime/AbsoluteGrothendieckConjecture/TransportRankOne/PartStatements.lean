import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

namespace AbsoluteGrothendieck.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def DataAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) : Prop :=
  Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
    Bare p M.d M.e M.R act c up U M.T

def delAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : Fin M.R → M.B := fun r => M.ab (M.b r)

def TransportedActionAtEveryPrime : Prop := ∀ (X X1 : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (M1 : ModAtEveryPrime X1) (y : SymAtEveryPrime M M1) act c up U act1 c1 up1 U1,
    DataAtEveryPrime p M act c up U → DataAtEveryPrime p M1 act1 c1 up1 U1 →
    (∀ v ∈ M.V, dZ p (delAtEveryPrime p M) (M.D v) = th p (M.ab v) - 1) ∧
    (∀ Ψ Ψ' : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h),
      (∀ v ∈ M.V, Ψ.mulVec (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) = Ψ'.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) →
      Ψ = Ψ') ∧
    ∃ (Φ : Matrix (Fin M1.R) (Fin M.R) (padicIntMvPowerSeries p M1.h)) (Φ' : Matrix (Fin M.R) (Fin M1.R) (padicIntMvPowerSeries p M1.h))
      (U' : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
      (T' : Matrix (Fin M.R) (Fin M.R) (padicComplexPowerSeries p M.h)) (H : Subgroup (padicInertiaSubgroup p)),
      Φ * Φ' = 1 ∧ Φ' * Φ = 1 ∧
      (∀ v ∈ M.V, M1.D (y.φ v) = Φ.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) ∧
      (∀ r, ∑ r1, Φ r1 r * (th p (delAtEveryPrime p M1 r1) - 1) = psh p (latticeMapMatrix₂ p y.q) (th p (delAtEveryPrime p M r) - 1)) ∧
      Bare p M.d M.e M.R act c up U' T' ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (delAtEveryPrime p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (delAtEveryPrime p M) m)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (delAtEveryPrime p M) m = 0 → auxiliaryActionDatum p act U' σ m = th p (M.ab (y.u σ)) • auxiliaryActionDatum p act U σ m) ∧
      ∀ t1 u1, isLogHodgeTateDecomposition p M1.d M1.e c1 up1 t1 u1 →
        (Φ.map (iA p)).map (senDerivation₂ p M1.d M1.e c1 t1) + M1.T * Φ.map (iA p) =
          Φ.map (iA p) * T'.map (twistedSubstitutionCp p y.σ (latticeMapMatrix₂ p y.q))

def HeisenbergInvariantCharacterCommutatorAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ (k : ℕ) (i0 l0 : Fin M.h),
    l0 < i0 → ∃ (k' : ℕ) (M' : ModAtEveryPrime X) (ψ : AddChar M'.B ℂ_[p]) (v : Fin M.h → X.F), k ≤ k' ∧ M'.IsFull ∧
      M.IsModPowerKernel k' M'.V ∧ (∀ a, ψ a ^ p ^ k = 1) ∧ (∀ i, v i ∈ M.V ∧ M.ab (v i) = - Pi.single i 1) ∧
      (∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) ∧
      (∀ i, ψ (M'.ab (v i ^ p ^ k')) = 1) ∧
      ∀ i l, l < i → ψ (M'.ab (v i * v l * (v i)⁻¹ * (v l)⁻¹)) = if i = i0 ∧ l = l0 then eps p k else 1

def EigenvalueShiftOperatorsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), M.IsFull → z.Level → ∀ (k : ℕ) (i0 l0 : Fin M.h),
    l0 < i0 → ∃ (k' h' R : ℕ) (β0 : (Fin h' → ℤ_[p]) → z.G.CC) (T : Matrix (Fin R) (Fin R) (PowerSeries z.G.CC))
      (δ : Fin R → PowerSeries z.G.CC) (C C' : Fin M.h → Matrix (Fin R) (Fin R) (PowerSeries z.G.CC)),
      k ≤ k' ∧ EigenvalueShiftOperators p z.G z.β β0 (p ^ k') T δ C C'
        (fun i l => if i = i0 ∧ l = l0 then z.G.io (eps p k) else 1) ∧
      ∀ x, z.Cl x → Module.finrank z.G.CC (EigensectionsInKernelDelta p β0 T δ x) = z.m x

def PowerSeriesDivisionStepAtEveryPrime : Prop := 2 ≤ p → ∀ h : ℕ,
    (∀ f : padicComplexPowerSeries p h, Bd p f → ConvergesOnOpenPolydisc₂ p f ∧ (∀ i, Bd p (invariantDerivationPadicComplex p i f)) ∧ (∀ g, Bd p g → Bd p (f + g) ∧ Bd p (f * g)) ∧
      (∀ g, HasGrowthOrderLeOne p g → HasGrowthOrderLeOne p (f * g)) ∧ ((∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ f = 0) → f = 0)) ∧
    (∀ f g : padicComplexPowerSeries p h, HasGrowthOrderLeOne p f → HasGrowthOrderLeOne p g → HasGrowthOrderLeOne p (f + g)) ∧ (∀ i : Fin h, HasGrowthOrderLeOne p (logOneAddX₂ p i)) ∧
    (∀ f : padicComplexPowerSeries p h, HasGrowthOrderLeOne p f → (∀ ζ, IsPrimePowerTorsionPoint p ζ → evZ p ζ f = 0) →
      ∃ b : Fin h → padicComplexPowerSeries p h, (∀ i, Bd p (b i)) ∧ f = ∑ i, logOneAddX₂ p i * b i) ∧
    ∀ b : Fin h → padicComplexPowerSeries p h, (∀ i, Bd p (b i)) → ∑ i, logOneAddX₂ p i * b i = 0 → b = 0

def SenMatrixOnTorsionFibreAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ ζ : Fin (d + 1 + e) → ℂ_[p], IsPrimePowerTorsionPoint p ζ →
    (∃ (H : Subgroup (padicInertiaSubgroup p)) (v : Module.Basis (Fin R) ℂ_[p] (Fin R → ℂ_[p])) (w : Fin R → ℕ),
      IsOpen (H : Set (padicInertiaSubgroup p)) ∧ ∀ l, w l ≤ 1 ∧ (T.map (evZ p ζ)).mulVec (v l) = (w l : ℂ_[p]) • v l ∧
        ∀ σ ∈ H, fib p U ζ σ (v l) = chi p (σ : padicAbsGaloisGroup p) ^ w l • v l) ∧
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (m : ℕ) (E : Matrix (Fin R) (Fin m) ℂ_[p])
      (cc : padicInertiaSubgroup p → Matrix (Fin m) (Fin m) ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
      Function.Injective E.mulVec → T.map (evZ p ζ) * E = 0 →
      (∀ σ ∈ H, ∀ j, fib p U ζ σ (fun r => E r j) = fun r => (E * cc σ) r j) →
      (∀ v : Fin R → ℂ_[p], (∀ σ ∈ H, ∃ a, chi p (σ : padicAbsGaloisGroup p) • fib p U ζ σ v - v = E.mulVec a) →
        ∃ a, v = E.mulVec a) ∧
      ∀ Ω : Matrix (Fin m) (Fin m) ℂ_[p],
        (∀ σ ∈ H, chi p (σ : padicAbsGaloisGroup p) ^ 2 • (cc σ * Ω.map fun a => σ • a) = Ω * cc σ) → Ω = 0

def UnramifiedNormWeightZeroAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (y : X.F),
    ((∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∃ hy : y ∈ W, ∀ φ ∈ HomsOfWeight₂ p X.ρ W 1, φ ⟨y, hy⟩ = 0) →
      y ∈ M.V ∧ M.ab y = 0 ∧ dZ p (delAtEveryPrime p M) (M.D y) = 0 ∧ HasWeightZeroValues p M.T (M.D y)) ∧
    (y ∈ M.V → M.ab y = 0 → M.D y = 0 → ∀ (k : ℕ) (W : Subgroup X.F), M.IsModPowerKernel k W → ∀ l, IsHom p W l → l y = 0)

def TransportFlatnessAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, Bare p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    ∀ m0, m0 ≠ 0 → dZ p δ m0 = 0 → HasWeightZeroValues p T m0 → ∀ t u, isLogHodgeTateDecomposition p d e c up t u →
    ∃ (m : ℕ) (E : Matrix (Fin R) (Fin m) (padicIntMvPowerSeries p (d + 1 + e))) (La : Matrix (Fin m) (Fin R) _) (g : _) (a : _)
      (a' : _) (C : _), (∀ j, dZ p δ (fun r => E r j) = 0) ∧ Flat p c T t u E La g a a' C

def TransportAuxiliaryImplicationAtEveryPrime : Prop := TorsionTranslationRingHom p → PowerSeriesDivisionStepAtEveryPrime p

def TorsionFibreReductionAtEveryPrime : Prop := GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime → TorsionTranslationRingHom p → SenMatrixOnTorsionFibreAtEveryPrime p

def TransportGenerationReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → TorsionTranslationRingHom p → GenericOrGeneratorStatement p

def UnramifiedNormReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → TorsionTranslationRingHom p → SenMatrixOnTorsionFibreAtEveryPrime p → UnramifiedNormWeightZeroAtEveryPrime p

def TransportFlatnessReductionAtEveryPrime : Prop := TorsionTranslationRingHom p → PowerSeriesDivisionStepAtEveryPrime p → SenMatrixOnTorsionFibreAtEveryPrime p → TransportFlatnessAtEveryPrime p

def S0_Of_atEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPointAtEveryPrime p → EtaExistsUnique p → GaussFieldAbelConverse.EtaFormProperties → TorsionTranslationRingHom p →
  TransportedActionAtEveryPrime p → PowerSeriesDivisionStepAtEveryPrime p → GenericOrGeneratorStatement p → UnramifiedNormWeightZeroAtEveryPrime p → TransportFlatnessAtEveryPrime p → DerivationStep p → NoUniversalUnramifiedNormAtEveryPrime p

def TransportedActionReductionAtEveryPrime : Prop := galoisDataGivesSenOperatorAtEveryPrime → SenCommutesTwistedEquivariantMapAtEveryPrime p → TransportedActionAtEveryPrime p

def TR_Of_atEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → SenOperatorChangeOfSectionAtEveryPrime p → ClassesOfPointAtEveryPrime p → EtaExistsUnique p → EtaEmbeddingNaturality p →
  TransportedActionAtEveryPrime p → TransportPreservesMultiplicityAtEveryPrime p

def Pair_Of_atEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EmbeddingStatement p → ClassesOfPointAtEveryPrime p → StepPropertiesAtEveryPrime p → GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime → TransportPreservesMultiplicityAtEveryPrime p → TransportsAndPairsExistAtEveryPrime p

def Cof_Of_atEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p → CofinalityStatementAtEveryPrime p

def HeisenbergInvariantCharacterReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → NoUniversalUnramifiedNormAtEveryPrime p → HeisenbergInvariantCharacterCommutatorAtEveryPrime p

def HeisenbergOperatorsReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → RestrictionToSigmaRingHom p → ClassesOfPointAtEveryPrime p → ClassesEqOnTorsionTranslatesAtEveryPrime p → TwistedActionsDiscIdentityAtEveryPrime p → KernelClassesInvariantAtEveryPrime p →
  TransportsAndPairsExistAtEveryPrime p → TransportedActionAtEveryPrime p → TorsionTranslationRingHom p → HeisenbergInvariantCharacterCommutatorAtEveryPrime p → EigenvalueShiftOperatorsExistAtEveryPrime p

def CupProductCoboundaryReductionAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → FunAuxiliaryStatement p → EtaBoundByIndex p → GaussFieldAbelConverse.ExtensionStatement → CupProductMultipleIsCoboundary p

def R1_Of_atEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EtaExistsUnique p → ClassesOfPointAtEveryPrime p → GaussFieldAbelConverse.ExtensionStatement → GaussFieldAbelConverse.KummerStatement → GaussFieldAbelConverse.EtaFormProperties →
  EigenvalueShiftOperatorsExistAtEveryPrime p → CupProductMultipleIsCoboundary p → LevelEtaRankOneAtEveryPrime p

end

end AbsoluteGrothendieck.TransportRankOne
