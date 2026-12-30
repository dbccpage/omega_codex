import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.JetStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime

noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure CapAtEveryPrime (B : BaseAtEveryPrime p) where
  F : Type
  [iG : Group F]
  [iT : TopologicalSpace F]
  [iTG : IsTopologicalGroup F]
  [iC : CompactSpace F]
  [iH : T2Space F]
  [iD : TotallyDisconnectedSpace F]
  ρ : B.H0 →* MulAut F
  g : ℕ
  n : ℕ
  α : Fin g → F
  β : Fin g → F
  x : Fin n → F
  hyp : Up.L0.IsMarkedGroupWithoutWeightsAtEveryPrime p B.H0 F ρ α β x
  pr : F →* B.F
  pr_cont : Continuous pr
  pr_surjective₅ : Function.Surjective pr
  pr_ker : ∀ y : F, pr y = 1 ↔ y ∈ Up.L0.Rad x
  pr_eq : ∀ (τ : B.H0) (y : F), pr (ρ τ y) = B.ρ τ (pr y)
attribute [instance] CapAtEveryPrime.iG CapAtEveryPrime.iT CapAtEveryPrime.iTG CapAtEveryPrime.iC CapAtEveryPrime.iH CapAtEveryPrime.iD

def CapEx_Cut_atEveryPrime : Prop := ∀ B : BaseAtEveryPrime p, ∃ c : CapAtEveryPrime p B, c.n = 1 ∧ ∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)

def CycleJetsHodgeTateAtEveryPrime : Prop := ∀ (B : BaseAtEveryPrime p) (c : CapAtEveryPrime p B), c.n = 1 → (∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)) →
    AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ → ∀ V : Subgroup c.F, V.Normal →
    IsOpen (V : Set c.F) → Up.L0.Rad c.x ≤ V → ∀ (R h : ℕ) (b : Fin R → V) (act : OpenInertiaAction p h)
      (ab : c.F → Fin h → ℤ_[p]) (D : c.F → Fin R → padicIntMvPowerSeries p h)
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), IsFreeProPBasis p V R b → Pair p c.ρ V act ab →
    (∀ y ∈ Up.L0.Rad c.x, ab y = 0) → IsFoxDerivationMatrix (R := R) (m := 0) p c.ρ V V act ab b Fin.elim0 D U →
    ∀ j : ℕ, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      ∀ (r : Fin R) (I : Fin h →₀ ℕ), multiIndexTotalDegree I < j →
        (fun m : {m : Fin R → padicIntMvPowerSeries p h // dZ p (fun r => ab (b r)) m = 0} =>
          GaussFieldAbelConverse.zc p (MvPowerSeries.coeff I (m.1 r))) ∈ WeightFunctionSpan p (acZ p act U fun r => ab (b r)) H Set.univ

def ModuleJetsOfCycleJetsAtEveryPrime : Prop := CycleJetsHodgeTateAtEveryPrime p → ∀ (B : BaseAtEveryPrime p) (c : CapAtEveryPrime p B), c.n = 1 →
    (∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)) → AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ → JetsHodgeTate p c.ρ (Up.L0.Rad c.x)

def GoodOfJetsHodgeTateAtEveryPrime : Prop := ∀ (B : BaseAtEveryPrime p) (c : CapAtEveryPrime p B), JetsHodgeTate p c.ρ (Up.L0.Rad c.x) → Up.L0.Good p c.ρ (Up.L0.Rad c.x)

def Sub_Cut_atEveryPrime : Prop := ∀ (B : BaseAtEveryPrime p) (V : Subgroup B.F), IsOpen (V : Set B.F) →
    ∃ (B1 : BaseAtEveryPrime p) (j : B1.F →* B.F), Continuous j ∧ Function.Injective j ∧ j.range = V ∧ B1.H0 ≤ B.H0 ∧
      (∀ (τ1 : B1.H0) (τ : B.H0), (τ1 : padicInertiaSubgroup p) = τ → ∀ v, j (B1.ρ τ1 v) = B.ρ τ (j v)) ∧
      (AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ → AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B1.ρ)

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
