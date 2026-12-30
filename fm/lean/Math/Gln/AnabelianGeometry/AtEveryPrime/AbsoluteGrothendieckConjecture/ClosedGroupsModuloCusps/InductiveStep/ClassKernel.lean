import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.ClassKernel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.InductiveStep.FoxDerivatives
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.MarkedGroupStatements


namespace AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Module AbsoluteGrothendieck.ClosedSurfaceClasses.CuspClasses₃ AbsoluteGrothendieck.W71 AbsoluteGrothendieck.W71.Ch
open AbsoluteGrothendieck.L0 (EigBasis Eqv Hol KK Split Tors dd es form onS onZ val FunAuxiliaryStatement)
open AbsoluteGrothendieck.W72 (Cong Lin IsNearModLattice Tate ev0)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (ClosedEigensectionsKilledAtZero)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections (y_rad powerSeriesSaturation)

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X}

theorem isModPowerKernel_up₂_atEveryPrime {k : ℕ} (h : M.IsModPowerKernel k M'.V) : M.up.IsModPowerKernel k M'.up.V := by
  intro v
  rw [M'.hV, h, ← M.hV]
  exact and_congr_right fun hv => by rw [M.hab v hv]

theorem up_ab_eq_pi_up_ab_atEveryPrime {k : ℕ} (h : M.IsModPowerKernel k M'.V) {π : M'.B →ₗ[ℤ_[p]] M.B} (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v))
    (v : X.P.F) (hv : v ∈ M'.up.V) : M.up.ab v = π (M'.up.ab v) := by
  rw [M.hab v ((isModPowerKernel_up₂_atEveryPrime h v).1 hv).1, M'.hab v hv]
  exact hπ _ ((M'.hV v).1 hv)

def freeModuleStepAtEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : Up.L0.StepAtEveryPrime z.up z'.up where
  k := s.k
  hV := isModPowerKernel_up₂_atEveryPrime s.hV
  π := s.π
  hπ := up_ab_eq_pi_up_ab_atEveryPrime s.hV s.hπ
  ι := s.ι
  hc := s.hc
  φ := s.φ
  φ_norm := s.φ_norm
  mapCompEmbedding := s.mapCompEmbedding
  φ_θ := s.φ_θ

theorem freeModuleStep_pt_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (N : ℕ) : (freeModuleStepAtEveryPrime s).pt N = (s.pt N).up := rfl

theorem cuspClasses_up_atEveryPrime {z : PtAtEveryPrime M} {x : z.G.CC} (h : z.Cl x) : z.up.RepresentsMarkedClass₂ x :=
  lt_of_lt_of_le h (Nat.sub_le _ _)
variable (p)

def kernelSpannedByCuspValuesAtEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (L : Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) ℂ_[p]) : Prop :=
  ∀ (CC : Type) [Field CC] (io : ℂ_[p] →+* CC) (v : Fin M.FreeModuleRank₂ → CC), (L.map io).mulVec v = 0 ↔
    v ∈ Submodule.span CC ((fun (y : X.P.F) (r : Fin M.FreeModuleRank₂) =>
      io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M.D y r)))) '' (Up.L0.Rad X.P.x : Set X.P.F))

def existsCuspKernelMatrixAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X), ∃ L, kernelSpannedByCuspValuesAtEveryPrime p M L ∧
    ∀ (z : PtAtEveryPrime M) (x : z.G.CC), z.CuspValuedAtZeroSections x = ClosedEigensectionsKilledAtZero p z.β z.T M.δ (L.map z.G.io) x

def kernelAtBasePointBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B),
    M.IsModPowerKernel k M'.V → (∀ v ∈ M'.V, M.ab v = π (M'.ab v)) → ∀ L, kernelSpannedByCuspValuesAtEveryPrime p M' L → ∀ y : z.G.CC,
    Module.finrank z.G.CC (ClosedEigensectionsKilledAtZero p (fun a => z.β (π a)) (M'.up.LineGradedSenMatrix z.G fun a => z.β (π a)) M'.δ
      (L.map z.G.io) y) ≤ Module.finrank z.G.CC (z.CuspValuedAtTorsionSections k y)

open Classical in
def cuspClassesNearAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M M' : ModAtEveryPrime X) (z : PtAtEveryPrime M) (z' : PtAtEveryPrime M') (s : StepAtEveryPrime z z'),
    ∃ (n : ℕ) (x0 : Fin n → z.G.CC), (∀ f, z.up.RepresentsMarkedClass₂ (x0 f)) ∧
      (∀ κ, Module.finrank z.G.CC (z.CuspSections₂ κ) =
        (Finset.univ.filter fun f => Eqv (fun a => z.β (s.π a)) (x0 f) κ).card) ∧
      ∀ μ : ℝ, 0 < μ → ∀ᶠ N in atTop, ∃ x1 : Fin n → z'.G.CC, (∀ f, ‖x1 f - s.φ (x0 f)‖ ≤ μ) ∧
        (∀ f, (s.pt N).up.RepresentsMarkedClass₂ (x1 f)) ∧ ∀ x', Module.finrank (s.pt N).G.CC ((s.pt N).CuspSections₂ x') =
          (Finset.univ.filter fun f => Eqv (s.pt N).β (x1 f) x').card

theorem existsCuspKernelMatrix_of_classesOfPoint_atEveryPrime (hF : FunAuxiliaryStatement p) (hC : Up.L0.ClassesOfPointAtEveryPrime p) : existsCuspKernelMatrixAtEveryPrime p := by
  intro X M
  obtain ⟨L, hL⟩ := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.ClosedGroupSteps.sc_ker ((fun (y : X.P.F) (r : Fin M.FreeModuleRank₂) =>
    GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff (M.D y r))) '' (Up.L0.Rad X.P.x : Set X.P.F))
  have hK : kernelSpannedByCuspValuesAtEveryPrime p M L := fun CC _ io v => by rw [hL, Set.image_image]
  refine ⟨L, hK, fun z x => ?_⟩
  have hlin := (hC X.P M.up z.up).2.2.1
  have hv : ∀ g, val z.β 1 (onZ z.G.io z.β g) = z.G.io (GaussFieldAbelConverse.zc p (MvPowerSeries.constantCoeff g)) := fun g => by
    rw [← AbsoluteGrothendieck.W71.Ch.onZ_const (io := z.G.io) (β := z.β) g]
    exact (hF z.G.CC z.G.io M.h z.β z.G.io_norm hlin).2.2.2.2.1 _ (hol_beta_onZ_atEveryPrime p hF z.up hlin g)
  unfold PtAtEveryPrime.CuspValuedAtZeroSections ClosedEigensectionsKilledAtZero
  congr 1
  ext w
  refine and_congr_right fun _ => ?_
  rw [hK z.G.CC z.G.io]
  unfold PtAtEveryPrime.Cv
  simp only [hv]
  rfl

end

end AbsoluteGrothendieck.ClosedSurfaceClasses.EigensectionInduction
