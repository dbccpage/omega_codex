import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Matrix
open AbsoluteGrothendieck.L0 (shift chi)
open AbsoluteGrothendieck.ClosedSurfaceClasses (vectorAtPoint VanishesToOrderModuloSpan dz Nil Thc Lam JetsSpannedByCorrectedEigenvectors IsFreeSenModule)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {d e R : ℕ} (act : OpenInertiaAction p (d + 1 + e)) (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
  (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e)))
  (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))) (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e))
def Mat (n : ℕ) (ζ : Fin (d + 1 + e) → ℂ_[p]) (k : ℕ) {m : ℕ} (π : padicIntMvPowerSeries p (d + 1 + e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p]))
    (H : Subgroup (padicInertiaSubgroup p)) (B : padicInertiaSubgroup p → Matrix (Fin R × Fin m) (Fin R × Fin m) ℤ_[p])
    (Θ : Fin R × Fin m → Fin R × Fin m → ℂ_[p])
    (J : (Fin R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p (d + 1 + e))) : Prop :=
  Coord p (d + 1 + e) n (k + 1) π ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
  (∀ σ ∈ H, AbsoluteGrothendieck.SenOperatorRankOne.Stmt.isOneModPow p n (inertiaCyclotomicCharVal p σ) ∧
    ∀ i j : Fin (d + 1 + e), (p : ℤ_[p]) ^ n ∣ openActionMatrixEntry p act σ i j - if i = j then 1 else 0) ∧
  isContinuousPadicRep p H B ∧ (∀ σ ∈ H, ∀ x : Fin R → padicIntMvPowerSeries p (d + 1 + e), pc p π (auxiliaryActionDatum p act U σ x) = B σ *ᵥ pc p π x) ∧
  isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ ∧
  (∀ x : Fin R → padicIntMvPowerSeries p (d + 1 + e), VanishesToOrderModuloSpan p ∅ ζ k (vectorAtPoint p ζ x - J (complexPadicCoordinates p π x))) ∧
  (∀ v : Fin R → padicComplexPowerSeries p (d + 1 + e), ∃ x : Fin R × Fin m → ℂ_[p], VanishesToOrderModuloSpan p ∅ ζ k (v - J x)) ∧
  ∀ x : Fin R × Fin m → ℂ_[p], VanishesToOrderModuloSpan p ∅ ζ k (J (TT p Θ x) - Thc p c t (T.map (shift p ζ)) 0 (J x))
end

def MatrixStep : Prop := p ≠ 2 → ∀ (d e R : ℕ) (act : OpenInertiaAction p (d + 1 + e))
    (c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])) (up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p (d + 1 + e))),
    IsFreeSenModule p d e R act c up U T → ∀ (t : Fin (d + 1) → padicComplexPowerSeries p (d + 1 + e)) (u : Fin e → padicComplexPowerSeries p (d + 1 + e)),
    isLogHodgeTateDecomposition p d e c up t u → ∀ (n : ℕ) (ζ : Fin (d + 1 + e) → ℂ_[p]), (∀ i : Fin (d + 1 + e), ζ i ^ p ^ n = 1) →
    ∀ k : ℕ, ∃ (m : ℕ) (π : padicIntMvPowerSeries p (d + 1 + e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (H : Subgroup (padicInertiaSubgroup p))
      (B : padicInertiaSubgroup p → Matrix (Fin R × Fin m) (Fin R × Fin m) ℤ_[p]) (Θ : Fin R × Fin m → Fin R × Fin m → ℂ_[p])
      (J : (Fin R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R → padicComplexPowerSeries p (d + 1 + e))), Mat p act c U T t n ζ k π H B Θ J
def HasIntegralWeights {I : Type} [Fintype I] (Θ : I → I → ℂ_[p]) (L : ℕ) : Prop :=
  Submodule.span ℂ_[p] {x : I → ℂ_[p] | ∃ w : ℤ, ((TT p Θ - (w : Module.End ℂ_[p] (I → ℂ_[p]))) ^ L) x = 0} = ⊤
def SenExponentialVectorsSpan : Prop := p ≠ 2 → ∀ (I : Type) [Fintype I] [DecidableEq I] (H : Subgroup (padicInertiaSubgroup p))
    (B : padicInertiaSubgroup p → Matrix I I ℤ_[p]) (Θ : I → I → ℂ_[p]) (L : ℕ), IsOpen (H : Set (padicInertiaSubgroup p)) → isContinuousPadicRep p H B →
    isSenDerivMatrix p H (repMatrixComplexPadic p B) Θ → HasIntegralWeights p Θ L →
    ∃ (H' : Subgroup (padicInertiaSubgroup p)) (N : ℕ) (x : Fin N → I → ℂ_[p]) (w : Fin N → ℤ), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H ∧
      Submodule.span ℂ_[p] (Set.range x) = ⊤ ∧ ∀ a : Fin N,
        ((TT p Θ - (w a : Module.End ℂ_[p] (I → ℂ_[p]))) ^ L) (x a) = 0 ∧
        ∀ σ ∈ H', (fun i : I => ∑ j : I, padicIntToComplexPadic p (B σ i j) * σ • x a j) =
          ∑ i ∈ Finset.range L, (chi p (σ : padicAbsGaloisGroup p) ^ w a *
            AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.padicLogLimit p (chi p (σ : padicAbsGaloisGroup p)) ^ i / (i.factorial : ℂ_[p])) •
              ((TT p Θ - (w a : Module.End ℂ_[p] (I → ℂ_[p]))) ^ i) (x a)

structure OneCuspModulePair {B : ClosedSurfaceGroupGalois.L0.Base p} (c : ClosedSurfaceGroupGalois.L0.Cap p B) where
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

def FreeJetWeightsIntegral : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B), InnerNilpotentPart.One c → ∀ (M : OneCuspModulePair p c)
    (t : Fin (M.d + 1) → padicComplexPowerSeries p (M.d + 1 + M.e)) (n : ℕ) (ζ : Fin (M.d + 1 + M.e) → ℂ_[p]) (k m : ℕ)
    (π : padicIntMvPowerSeries p (M.d + 1 + M.e) →ₗ[ℤ_[p]] (Fin m → ℤ_[p])) (H : Subgroup (padicInertiaSubgroup p))
    (A : padicInertiaSubgroup p → Matrix (Fin M.R × Fin m) (Fin M.R × Fin m) ℤ_[p]) (Θ : Fin M.R × Fin m → Fin M.R × Fin m → ℂ_[p])
    (J : (Fin M.R × Fin m → ℂ_[p]) →ₗ[ℂ_[p]] (Fin M.R → padicComplexPowerSeries p (M.d + 1 + M.e))),
    Mat p M.act M.cc M.U M.T t n ζ k π H A Θ J → ∃ L : ℕ, HasIntegralWeights p Θ L
def JetNilpotentPartFormula : Prop := ∀ (B : ClosedSurfaceGroupGalois.L0.Base p) (c : ClosedSurfaceGroupGalois.L0.Cap p B) (T : Module.End ℂ_[p] (c.F → ℂ_[p])), IsOneCuspSenDerivative p c T →
    NilpotentPartOnAllJets p c.ρ T → ∀ M : OneCuspModulePair p c, ∃ lam : Fin (M.d + 1 + M.e) → ℂ_[p], Lam p M.cc M.up lam ∧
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
def FunctionsToModulesAssembly : Prop := MatrixStep p → SenExponentialVectorsSpan p → FreeJetWeightsIntegral p → JetNilpotentPartFormula p → AllJetsFromDepthThree p → InnerNilpotentPart.DepthThreeInnerOfUniform p →
    ClosedSurfaceClasses.L0.ClosedGroupStatement p

end
end AbsoluteGrothendieck.DepthThreeToAllJets
