import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.ModuleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def MatrixCoordinatesExistAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))),
    IsFreeSenModule p d e R act c up U T → ∀ (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (u : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    isLogHodgeTateDecomposition p d e c up t u → ∀ (n : ℕ) (ζ : Fin (d + 1 + e) → ℂ_[p]), (∀ i : Fin (d + 1 + e), ζ i ^ p ^ n = 1) →
    ∀ k : ℕ, ∃ (m : ℕ) (π : padicIntMvPowerSeries p (d + 1 + e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (H : Subgroup (padicInertiaSubgroup p))
      (B : padicInertiaSubgroup p → Matrix (Fin R × Fin m) (Fin R × Fin m) ℤ_[p]) (Θ : Fin R × Fin m → Fin R × Fin m → ℂ_[p])
      (J : (Fin R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p (d + 1 + e))), Mat p act c U T t n ζ k π H B Θ J

def SenExponentialVectorsSpanAtEveryPrime : Prop := 2 ≤ p → ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (L : ℕ), IsOpen (H : Set (padicInertiaSubgroup p)) → isContinuousPadicRep p H B →
    isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ → HasIntegralWeights p Θ L →
    ∃ (H' : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (x : Fin N → I → ℂ_[p]) (w : Fin N → ℤ), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
      Submodule.span ℂ_[p] (Set.range x) = ⊤ ∧ ∀ a : Fin N,
        ((TT p Θ - (w a : Module.End ℂ_[p] (I → ℂ_[p]))) ^ L) (x a) = 0 ∧
        ∀ σ ∈ H', (fun i : I => ∑ j : I, padicIntToComplexPadic p (B σ i j) * σ • x a j) =
          ∑ i ∈ Finset.range L, (chi p (σ : padicAbsGaloisGroup p) ^ w a *
            AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) ^ i / (i.factorial : ℂ_[p])) •
              ((TT p Θ - (w a : Module.End ℂ_[p] (I → ℂ_[p]))) ^ i) (x a)

structure OneCuspModulePairAtEveryPrime {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) where
  V : Subgroup c.F
  d : ℕ
  e : ℕ
  R : ℕ
  b : Fin R → V
  act : OpenInertiaAction p (d + 1 + e)
  ab : c.F → Fin (d + 1 + e) → ℤ_[p]
  cc : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
  up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])
  D : c.F → Fin R → padicIntMvPowerSeries p (d + 1 + e)
  U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))
  T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))
  opn : IsOpen (V : Set c.F)
  cap : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ V
  free : IsFreeProPBasis p V R b
  pair : Pair p c.ρ V act ab
  abEqZeroOfMemRadical : ∀ y ∈ ClosedSurfaceGroupGalois.Up.L0.Rad c.x, ab y = 0
  isFoxDerivationMatrix₃ : IsFoxDerivationMatrix (R := R) (m := 0) p c.ρ V V act ab b Fin.elim0 D U
  bare : IsFreeSenModule p d e R act cc up U T

def FreeJetWeightsIntegralAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B), InnerNilpotentPart.OneAtEveryPrime c → ∀ (M : OneCuspModulePairAtEveryPrime p c)
    (t : Fin (M.d + 1) → padicComplexPowerSeries p (M.d + 1 + M.e)) (n : ℕ) (ζ : Fin (M.d + 1 + M.e) → ℂ_[p]) (k m : ℕ)
    (π : padicIntMvPowerSeries p (M.d + 1 + M.e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (H : Subgroup (padicInertiaSubgroup p))
    (A : padicInertiaSubgroup p → Matrix (Fin M.R × Fin m) (Fin M.R × Fin m) ℤ_[p]) (Θ : Fin M.R × Fin m → Fin M.R × Fin m → ℂ_[p])
    (J : (Fin M.R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e))),
    Mat p M.act M.cc M.U M.T t n ζ k π H A Θ J → ∃ L : ℕ, HasIntegralWeights p Θ L

def JetNilpotentPartFormulaAtEveryPrime : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p) (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivativeAtEveryPrime p c T →
    NilpotentPartOnAllJets p c.ρ T → ∀ M : OneCuspModulePairAtEveryPrime p c, ∃ lam : Fin (M.d + 1 + M.e) → ℂ_[p], Lam p M.cc M.up lam ∧
    ∀ (t : Fin (M.d + 1) → padicComplexPowerSeries p (M.d + 1 + M.e)) (u : Fin M.e → padicComplexPowerSeries p (M.d + 1 + M.e)),
    isLogHodgeTateDecomposition p M.d M.e M.cc M.up t u → ∀ (n : ℕ) (ζ : Fin (M.d + 1 + M.e) → ℂ_[p]),
    (∀ i : Fin (M.d + 1 + M.e), ζ i ^ p ^ n = 1) → ∃ y : Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e), ∀ (k m : ℕ)
    (π : padicIntMvPowerSeries p (M.d + 1 + M.e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (H : Subgroup (padicInertiaSubgroup p))
    (A : padicInertiaSubgroup p → Matrix (Fin M.R × Fin m) (Fin M.R × Fin m) ℤ_[p]) (Θ : Fin M.R × Fin m → Fin M.R × Fin m → ℂ_[p])
    (J : (Fin M.R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e))),
    Mat p M.act M.cc M.U M.T t n ζ k π H A Θ J → ∀ (w : ℤ) (L : ℕ) (x : Fin M.R × Fin m → ℂ_[p]),
    ((TT p Θ - (w : Module.End ℂ_[p] (Fin M.R × Fin m → ℂ_[p]))) ^ L) x = 0 →
    VanishesToOrderModuloSpan p (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F)) ζ k
      (J ((TT p Θ - (w : Module.End ℂ_[p] (Fin M.R × Fin m → ℂ_[p]))) x) -
        Nil p (fun r : Fin M.R => M.ab (M.b r)) ζ (OpenSubgroupModule.lg p lam) y (J x)) ∧
    (w < 0 ∨ (k = 0 ∧ 1 < w) → VanishesToOrderModuloSpan p (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad c.x : Set c.F)) ζ k (J x))

def FunctionsToModulesAssemblyAtEveryPrime : Prop := MatrixCoordinatesExistAtEveryPrime p → SenExponentialVectorsSpanAtEveryPrime p → FreeJetWeightsIntegralAtEveryPrime p → JetNilpotentPartFormulaAtEveryPrime p → AllJetsFromDepthThreeAtEveryPrime p → InnerNilpotentPart.DepthThreeInnerOfUniformAtEveryPrime p →
    ClosedSurfaceClasses.L0.ClosedGroupStatementAtEveryPrime p

end

end AbsoluteGrothendieck.DepthThreeToAllJets
