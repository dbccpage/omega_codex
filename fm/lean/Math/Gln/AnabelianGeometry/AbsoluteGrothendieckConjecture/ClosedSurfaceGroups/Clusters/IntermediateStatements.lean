import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.L0 hiding Good Ctx Arith IsMod Mod Pt Step Sym Tr GenusZeroDataExist ClassesOfPoint Lift ClassDuality DualityThetaCompatibility GenusZeroSectionGivesBlock KernelClassesInvariant
  StepsExist StepProperties Deep MultiplicityDrops FamilyContainsLevel TransportPreservesMultiplicity TransportsAndPairsExist NoUniversalUnramifiedNorm CofinalityStatement LevelEtaRankOne IsChow AbelRelationGenusZero ChowFormGenusZero OldEtaComponentsGrowthBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def ClosedEigensectionsKilledAtZero {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ} (β : (Fin h → ℤ_[p]) → CC)
    (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (δ : Fin R → Fin h → ℤ_[p]) (L : Matrix (Fin R) (Fin R) CC)
    (x : CC) : Submodule CC (Fin R → PowerSeries CC) :=
  Submodule.span CC {w | w ∈ KK β T δ x ∧ L.mulVec (W72.ev0 w) = 0}

def KernelSpannedByCuspValues₂ {X : Ctx p} (M : Mod X) (L : Matrix (Fin M.FreeModuleRank) (Fin M.FreeModuleRank) ℂ_[p]) : Prop :=
  ∀ (CC : Type) [Field CC] (io : ℂ_[p] →+* CC) (v : Fin M.FreeModuleRank → CC), (L.map io).mulVec v = 0 ↔
    v ∈ Submodule.span CC ((fun (y : X.P.F) (r : Fin M.FreeModuleRank) =>
      io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M.D y r)))) '' (Up.L0.Rad X.P.x : Set X.P.F))

def ExistsCuspKernelMatrix₂ : Prop := ∀ (X : Ctx p) (M : Mod X), ∃ L, KernelSpannedByCuspValues₂ p M L ∧
    ∀ (z : Pt M) (x : z.G.CC), z.ConstantCoeffKernelModCusps x = ClosedEigensectionsKilledAtZero p z.β z.T M.δ (L.map z.G.io) x

def KernelBoundedByPowerSpace : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ L, KernelSpannedByCuspValues₂ p M' L → ∀ y : z.G.CC,
    Module.finrank z.G.CC (ClosedEigensectionsKilledAtZero p (fun a => z.β (π a)) (M'.T.map (onS z.G.io fun a => z.β (π a))) M'.δ
      (L.map z.G.io) y) ≤ Module.finrank z.G.CC (z.TorsionCuspidalSections k y)

open Classical in
def CuspClassesNearAlongStep : Prop := ∀ (X : Ctx p) (M M' : Mod X) (z : Pt M) (z' : Pt M') (s : Step z z'),
    ∃ (n : ℕ) (x0 : Fin n → z.G.CC), (∀ f, z.up.RepresentsMarkedClass (x0 f)) ∧
      (∀ κ, Module.finrank z.G.CC (z.CuspSectionSpace κ) =
        (Finset.univ.filter fun f => Eqv (fun a => z.β (s.π a)) (x0 f) κ).card) ∧
      ∀ μ : ℝ, 0 < μ → ∀ᶠ N in atTop, ∃ x1 : Fin n → z'.G.CC, (∀ f, ‖x1 f - s.φ (x0 f)‖ ≤ μ) ∧
        (∀ f, (s.pt N).up.RepresentsMarkedClass (x1 f)) ∧ ∀ x', Module.finrank (s.pt N).G.CC ((s.pt N).CuspSectionSpace x') =
          (Finset.univ.filter fun f => Eqv (s.pt N).β (x1 f) x').card

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
