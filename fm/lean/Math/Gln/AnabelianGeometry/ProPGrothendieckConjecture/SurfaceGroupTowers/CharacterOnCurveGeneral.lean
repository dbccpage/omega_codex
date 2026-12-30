import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.IntermediateStatements

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (Q : Type)
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

theorem fullTowerH2Character_of_fullTowerOfCompleteCurve (hH : ClosedSurfaceTowers.H2_Cut p) (hO : openSubgroupsFiniteConstants p) (hI : liftsDifferByInner p (Qb p) Q a b) (hR : towerRepresentationExists p (Qb p) Q)
    (hC : fullTowerOfCompleteCurve p Q a b) : fullTowerH2Character p Q a b := by
  classical
  intro hS T hF
  obtain ⟨R⟩ := (hR T).1
  obtain ⟨B0, -, hB⟩ := hI T
  obtain ⟨G, ρ1, α, ε, hG, hW, hτ⟩ := hC hS T R B0 hF
  obtain ⟨c, hc⟩ := hO.2 G hG
  have h2 := hH hS.1 G Q ρ1 g a b hS.2.2 ⟨R.M, _, _, R.iD, _, R.iS, _, _, _, _, _, hW⟩
  refine ⟨B0 ∪ c.image (algebraMap (Qb p) T.KK), fun σ τ κ h => ?_⟩
  have hσ : σ ∈ G := hc σ fun x hx => (algebraMap (Qb p) T.KK).injective (by
    rw [← h.1]
    exact h.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  obtain ⟨τ', h'⟩ := hτ ⟨σ, hσ⟩
  exact ((hB σ τ' τ _ κ h' ⟨h.1, h.2.1, fun z hz => h.2.2 z (Finset.mem_union_left _ hz)⟩).2 _).1 (h2 ⟨σ, hσ⟩)
end ProPGrothendieck
