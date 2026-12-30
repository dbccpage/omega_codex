import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

structure Cap (B : Base p) where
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
  hyp : Up.L0.IsMarkedGroupWithoutWeights p B.H0 F ρ α β x
  pr : F →* B.F
  pr_cont : Continuous pr
  pr_surjective₅ : Function.Surjective pr
  pr_ker : ∀ y : F, pr y = 1 ↔ y ∈ Up.L0.Rad x
  pr_eq : ∀ (τ : B.H0) (y : F), pr (ρ τ y) = B.ρ τ (pr y)

attribute [instance] Cap.iG Cap.iT Cap.iTG Cap.iC Cap.iH Cap.iD

def CapEx_Cut : Prop := ∀ B : Base p, ∃ c : Cap p B, c.n = 1 ∧ ∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)

open Classical in
def acZ {h R : ℕ} (act : OpenInertiaAction p h) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (δ : Fin R → Fin h → ℤ_[p]) (σ : padicInertiaSubgroup p) (m : {m : Fin R → padicIntMvPowerSeries p h // dZ p δ m = 0}) :
    {m : Fin R → padicIntMvPowerSeries p h // dZ p δ m = 0} :=
  if hm : dZ p δ (auxiliaryActionDatum p act U σ m.1) = 0 then ⟨auxiliaryActionDatum p act U σ m.1, hm⟩ else m

def CycleJetsHodgeTate : Prop := ∀ (B : Base p) (c : Cap p B), c.n = 1 → (∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)) →
    AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ → ∀ V : Subgroup c.F, V.Normal →
    IsOpen (V : Set c.F) → Up.L0.Rad c.x ≤ V → ∀ (R h : ℕ) (b : Fin R → V) (act : OpenInertiaAction p h)
      (ab : c.F → Fin h → ℤ_[p]) (D : c.F → Fin R → padicIntMvPowerSeries p h)
      (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)), IsFreeProPBasis p V R b → Pair p c.ρ V act ab →
    (∀ y ∈ Up.L0.Rad c.x, ab y = 0) → IsFoxDerivationMatrix (R := R) (m := 0) p c.ρ V V act ab b Fin.elim0 D U →
    ∀ j : ℕ, ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ act.G ∧
      ∀ (r : Fin R) (I : Fin h →₀ ℕ), multiIndexTotalDegree I < j →
        (fun m : {m : Fin R → padicIntMvPowerSeries p h // dZ p (fun r => ab (b r)) m = 0} =>
          GaussFieldAbelConverse.zc p (MvPowerSeries.coeff I (m.1 r))) ∈ WeightFunctionSpan p (acZ p act U fun r => ab (b r)) H Set.univ

def IsQuotientJetFunctional {F : Type} [Group F] [TopologicalSpace F] (N V : Subgroup F) (j : ℕ) (f : F → ℂ_[p]) : Prop :=
  IsJetFunctional p V j f ∧ ∀ r ∈ N, ∀ w ∈ V, ∀ y, f (w * r * y) - f (w * r) = f (w * y) - f w

def JetsHodgeTate {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] (ρ : H0 →* MulAut F)
    (N : Subgroup F) : Prop := ∀ V : Subgroup F, V.Normal → IsOpen (V : Set F) → N ≤ V → ∀ j : ℕ,
  ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ ∀ f, IsQuotientJetFunctional p N V j f →
    f ∈ Submodule.span ℂ_[p] {f' | IsQuotientJetFunctional p N V j f' ∧ ∃ k : ℤ, 0 ≤ k ∧ k ≤ j ∧ HasCyclotomicWeightOn p ρ H k f'}

def ModuleJetsOfCycleJets : Prop := CycleJetsHodgeTate p → ∀ (B : Base p) (c : Cap p B), c.n = 1 →
    (∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i)) → AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ → JetsHodgeTate p c.ρ (Up.L0.Rad c.x)

def GoodOfJetsHodgeTate : Prop := ∀ (B : Base p) (c : Cap p B), JetsHodgeTate p c.ρ (Up.L0.Rad c.x) → Up.L0.Good p c.ρ (Up.L0.Rad c.x)

def Sub_Cut : Prop := ∀ (B : Base p) (V : Subgroup B.F), IsOpen (V : Set B.F) →
    ∃ (B1 : Base p) (j : B1.F →* B.F), Continuous j ∧ Function.Injective j ∧ j.range = V ∧ B1.H0 ≤ B.H0 ∧
      (∀ (τ1 : B1.H0) (τ : B.H0), (τ1 : padicInertiaSubgroup p) = τ → ∀ v, j (B1.ρ τ1 v) = B.ρ τ (j v)) ∧
      (AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ → AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B1.ρ)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
