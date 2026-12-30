import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Clusters.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def KernelSpannedByCuspValues₂AtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (L : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) ℂ_[p]) : Prop :=
  ∀ (CC : Type) [Field CC] (io : ℂ_[p] →+* CC) (v : Fin M.FreeModuleRank → CC), (L.map io).mulVec v = 0 ↔
    v ∈ Submodule.span CC ((fun (y : X.P.F) (r : Fin M.FreeModuleRank) =>
      io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M.D y r)))) '' (Up.L0.Rad X.P.x : Set X.P.F))

def ExistsCuspKernelMatrix₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ L, KernelSpannedByCuspValues₂AtEveryPrime p M L ∧
    ∀ (z : PtAtEveryPrime M) (x : z.G.CC), z.ConstantCoeffKernelModCusps x = ClosedEigensectionsKilledAtZero p z.β z.T M.δ (L.map z.G.io) x

def KernelBoundedByPowerSpaceAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ L, KernelSpannedByCuspValues₂AtEveryPrime p M' L → ∀ y : z.G.CC,
    Module.finrank z.G.CC (ClosedEigensectionsKilledAtZero p (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ
      (L.map z.G.io) y) ≤ Module.finrank z.G.CC (z.TorsionCuspidalSections k y)

open Classical in
def CuspClassesNearAlongStepAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    ∃ (n : ℕ) (x0 : Fin n → z.G.CC), (∀ f, z.up.RepresentsMarkedClass (x0 f)) ∧
      (∀ κ, Module.finrank z.G.CC (z.CuspSectionSpace κ) =
        (Finset.univ.filter fun f => Eqv (fun a => z.β (s.π a)) (x0 f) κ).card) ∧
      ∀ μ : ℝ, 0 < μ → ∀ᶠ N in atTop, ∃ x1 : Fin n → z'.G.CC, (∀ f, ‖x1 f - s.φ (x0 f)‖ ≤ μ) ∧
        (∀ f, (s.pt N).up.RepresentsMarkedClass (x1 f)) ∧ ∀ x', Module.finrank (s.pt N).G.CC ((s.pt N).CuspSectionSpace x') =
          (Finset.univ.filter fun f => Eqv (s.pt N).β (x1 f) x').card

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
