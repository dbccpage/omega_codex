import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SenOperator.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.JetStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
open AbsoluteGrothendieck.L0 (toV beta dZ chi ThetaConnection onS onZ dd)
open AbsoluteGrothendieck.T0 (LogarithmicVectorField WtF)

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def SenEigenvalueOnJetsAtOneAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, IsFreeSenModule p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : ℤ) (k : ℕ), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ r I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (semilinearVectorAction₂ p act U σ v r) =
      chi p (σ : padicAbsGaloisGroup p) ^ w * MvPowerSeries.coeff I (v r)) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ r I, multiIndexTotalDegree I ≤ k →
      MvPowerSeries.coeff I (senDerivation₂ p d e c t (v r) + T.mulVec v r) = (w : ℂ_[p]) * MvPowerSeries.coeff I (v r)

def SenEigenvalueOfCoboundaryTwistAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, IsFreeSenModule p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (m : Fin R → padicIntMvPowerSeries p (d + 1 + e)) (k : ℕ)
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, auxiliaryActionDatum p act U σ m = (MvPowerSeries.C (inertiaCyclotomicCharVal p σ ^ k) * th p (y σ)) • m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC) (i : Fin R),
      ThetaConnection (T.map (onS io (beta p io t c))) (fun r => onZ io (beta p io t c) (m r)) i =
        ((k : PowerSeries CC) + PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X) *
          onZ io (beta p io t c) (m i)

def SenSectionChangeOnKernelAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T U' T', IsFreeSenModule p d e R act c up U T →
    IsFreeSenModule p d e R act c up U' T' → ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    (∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ (CC : Type) [NontriviallyNormedField CC] [CharZero CC] (io : ℂ_[p] →+* CC) (t : Fin (d + 1) → CC),
      (∃ r, beta p io t c (δ r) ≠ 0) → ∀ w : Fin R → PowerSeries CC, dd (beta p io t c) δ w = 0 → ∀ i,
      ThetaConnection (T'.map (onS io (beta p io t c))) w i = ThetaConnection (T.map (onS io (beta p io t c))) w i +
        PowerSeries.C (∑ j, t j * io (a j)) * PowerSeries.X * w i

def SenSectionChangeOnKoszulVectorsAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T U' T', IsFreeSenModule p d e R act c up U T →
    IsFreeSenModule p d e R act c up U' T' → ∀ (H : Subgroup (padicInertiaSubgroup p)) (δ : Fin R → Fin (d + 1 + e) → ℤ_[p])
      (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ m, dZ p δ (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p δ m)) →
    (∀ σ ∈ H, ∀ m, dZ p δ m = 0 → auxiliaryActionDatum p act U' σ m = th p (y σ) • auxiliaryActionDatum p act U σ m) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∃ a0 : Fin e → ℂ_[p], ∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e),
      ∑ r, v r * (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (δ r)) - 1) = 0 → δ ≠ 0 → ∀ i,
      T'.mulVec v i = T.mulVec v i +
        (∑ j, MvPowerSeries.C (a j) * t j + ∑ l, MvPowerSeries.C (a0 l) * u l) * v i

def EquivariantMapCommutesSenOperatorAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, IsFreeSenModule p d e R act c up U T →
    ∀ (H : Subgroup (padicInertiaSubgroup p)) (φ : Fin R → padicIntMvPowerSeries p (d + 1 + e)), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ r, ∑ l, U σ l r * φ l = openActionSubst p act σ (φ r)) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ r, senDerivation₂ p d e c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (φ r)) =
      ∑ l, T l r * MvPowerSeries.map (GaussFieldAbelConverse.zc p) (φ l)

def SenOperatorOnJetEigenvectorsAtEveryPrime : Prop := 2 ≤ p → ∀ (d e : ℕ) act c up, openActionHodgeTateData p d e act c up → ∀ (H : Subgroup (padicInertiaSubgroup p))
    (y : padicInertiaSubgroup p → Fin (d + 1 + e) → ℤ_[p]) (a : Fin (d + 1) → ℂ_[p]), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, ∀ j, c j (toV p (y σ)) = chi p (σ : padicAbsGaloisGroup p) * (σ : padicAbsGaloisGroup p) • a j - a j) →
    ∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∃ a0 : Fin e → ℂ_[p], ∀ (R : ℕ) U T, IsFreeSenModule p d e R act c up U T →
      ∀ (H' : Subgroup (padicInertiaSubgroup p)) (v : Fin R → padicComplexPowerSeries p (d + 1 + e)) (w : ℤ) (k : ℕ),
      IsOpen (H' : Set (padicInertiaSubgroup p)) →
      (∀ σ ∈ H', ∀ r I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (semilinearVectorAction₂ p act U σ v r) =
        chi p (σ : padicAbsGaloisGroup p) ^ w * MvPowerSeries.coeff I (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (y σ)) * v r)) →
      ∀ r I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I (senDerivation₂ p d e c t (v r) + T.mulVec v r) =
        MvPowerSeries.coeff I ((MvPowerSeries.C (w : ℂ_[p]) + ∑ j, MvPowerSeries.C (a j) * t j +
          ∑ l, MvPowerSeries.C (a0 l) * u l) * v r)

abbrev JetsOfFunctionsAtEveryPrime : Prop := AbsoluteGrothendieck.W71.EulerEigenvalueOnFunctionJetsAtEveryPrime p

def SenMatrixOnSmallerGroupAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T, IsFreeSenModule p d e R act c up U T →
    ∀ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) →
    ∃ (act' : OpenInertiaAction p (d + 1 + e)) (N : Matrix (Fin (d + 1 + e)) (Fin (d + 1 + e)) ℂ_[p]),
      act'.G ≤ act.G ∧ act'.G ≤ H ∧ (∀ σ ∈ act'.G, act' σ = act σ) ∧
      (∀ t u, isLogHodgeTateDecomposition p d e c up t u → ∀ F, LogarithmicVectorField p N F = senDerivation₂ p d e c t F) ∧ N * N = N ∧
      OpenSubgroupModule.SenAtEveryPrime p act' N U T ∧ (∀ j, WtF p act' 1 fun i => c j (Pi.single i 1)) ∧
      (∀ l, WtF p act' 0 fun i => up l (Pi.single i 1)) ∧
      (∀ j, N.mulVec (fun i => c j (Pi.single i 1)) = fun i => c j (Pi.single i 1)) ∧
      ∀ l, N.mulVec (fun i => up l (Pi.single i 1)) = 0

def SenMatrixExists₃AtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up, openActionHodgeTateData p d e act c up →
    ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))),
    GalQ p act H0 U True → ∃ T, IsFreeSenModule p d e R act c up U T

def SenMatrixDependsOnGermAtEveryPrime : Prop := 2 ≤ p → ∀ (d e R : ℕ) act c up U T U' T', IsFreeSenModule p d e R act c up U T →
    IsFreeSenModule p d e R act c up U' T' → ∀ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) →
    (∀ σ ∈ H, U σ = U' σ) → T = T'

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.UnconditionalSenOperator
