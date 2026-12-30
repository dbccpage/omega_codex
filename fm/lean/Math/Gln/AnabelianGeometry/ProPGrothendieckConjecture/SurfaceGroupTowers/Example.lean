import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.UnramifiedQuotientTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime]
theorem mem_of (hS : ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (g : ℕ) (a b : Fin g → (⊤ : Subgroup Q)), SurfaceTowerSolutionStable p Q a b) (hI : PadicInertiaDescription p) : surfaceGroupTowerExample p := by
  classical
  intro hp g hg
  obtain ⟨M, _, _, _, _, _, rfl⟩ := FunctionFieldAdelesRiemannRoch.instEx (k := Qb p) g
  obtain ⟨-, ⟨Q, _, _, _, _, _, _, π, hπ⟩, -⟩ := CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅
  obtain ⟨hP, a, b, hab⟩ := ClosedSurfaceTowers.Cv.proP_and_exists_surfSys hp π hπ hg
  obtain ⟨T, hT⟩ := mem_tw (k := Qb p) π hπ.1 hπ.2.1 fun V O δ h =>
    (hπ.2.2 δ).2 fun N _ _ _ hN => hN V O δ (Finset.notMem_empty V) h
  have hs : T.Sol _ ⊤ := ⟨T, AlgHom.id _ _, hT, fun _ _ => rfl, eq_top_iff.2 fun z _ => ⟨z, rfl⟩⟩
  obtain ⟨h1, B0, h2⟩ := hS Q _ a b ⟨hp, hP, hab⟩ T ⊤ hs
  refine ⟨Q, _, _, inferInstance, inferInstance, inferInstance, inferInstance, a, b, T, ⟨hp, hP, hab⟩, hT, hs, h1, fun B => ?_⟩
  obtain ⟨c, hc⟩ := h1 (B ∪ B0) ∅
  obtain ⟨σ, hσ, h3, h4⟩ := hI.2 c
  obtain ⟨τ, -, κ, h5, -⟩ := hc σ h3
  refine ⟨σ, σ, τ, κ, hσ, fun _ => rfl, ⟨h5.1, h5.2.1, fun z hz => h5.2.2 z (Finset.mem_union_left _ hz)⟩, fun h => h4 ?_⟩
  exact Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hab
    (h2 σ τ κ ⟨h5.1, h5.2.1, fun z hz => h5.2.2 z (Finset.mem_union_right _ hz)⟩).2 h)
end ProPGrothendieck
