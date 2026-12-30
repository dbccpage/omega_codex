import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.ExistenceStatement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenBaseChangeStatements

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def DataAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p]))
    (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
    (U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) : Prop :=
  Pair p X.ρ M.V act M.ab ∧ IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U ∧
    ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.R act c up U M.T (fun r => M.ab (M.b r)) (M.D '' (Rad X.x : Set X.F)) M.lam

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
      ClosedSurfaceClasses.IsFreeSenModule p M.d M.e M.R act c up U' T' ∧ IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (delAtEveryPrime p M) (auxiliaryActionDatum p act U σ m) = openActionSubst p act σ (dZ p (delAtEveryPrime p M) m)) ∧
      (∀ σ ∈ H, ∀ m, dZ p (delAtEveryPrime p M) m = 0 → auxiliaryActionDatum p act U' σ m = th p (M.ab (y.u σ)) • auxiliaryActionDatum p act U σ m) ∧
      ∀ t1 u1, isLogHodgeTateDecomposition p M1.d M1.e c1 up1 t1 u1 →
        (Φ.map (iA p)).map (senDerivation₂ p M1.d M1.e c1 t1) + M1.T * Φ.map (iA p) =
          Φ.map (iA p) * T'.map (twistedSubstitutionCp p y.σ (latticeMapMatrix₂ p y.q))

def TransportedActionReductionAtEveryPrime : Prop := galoisDataGivesSenOperatorAtEveryPrime → SenCommutesTwistedEquivariantMapAtEveryPrime p → TransportedActionAtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure InCAtEveryPrime : Prop where
  ex : MarkedGroupDataExist₂AtEveryPrime p
  hy : EtaExistsUnique p
  hyn : EtaEmbeddingNaturality p
  fld : EtaBoundByIndex p
  fn : FunAuxiliaryStatement p
  ind : IndependenceStatement p
  ons : RestrictionToSigmaRingHom p
  cl1 : ClassesOfPointAtEveryPrime p

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.PointsSpecialisationsForms

end
