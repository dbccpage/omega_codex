import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.GraphContraction.OneBivalentVertex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.GraphContraction.Marking
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.EdgeGroupsMaximal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.TreeActionPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.Rigidity

namespace AbsoluteGrothendieck.ClosedGroupLevels.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Gd
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g n : ℕ} {x : Fin n → F}

theorem exists_contraction_of_bivalent_vertices (hg : 3 ≤ 2 * g + n) (k : ℕ) : ∀ G : CuspidalGraphOfGroups F k n, IsStructureWithBivalentVertices p G x → G.Conn p → NodalSurfaceGroup.JumpMapSurjective p G →
    ∑ v : Fin (G.r + 1), (2 * G.gv v + G.nv v) + 2 = 2 * g + n + 2 * (G.r + 1) →
    ∃ (k' : ℕ) (G' : CuspidalGraphOfGroups F k' n) (φ : Fin (G'.r + 1) → Fin (G.r + 1)), IsGraphContraction p G G' φ ∧ G'.Str p x ∧ G'.Conn p ∧
      NodalSurfaceGroup.JumpMapSurjective p G' ∧ G'.Cnt g := by
  induction k using Nat.strong_induction_on with | _ k ih => ?_
  intro G hS hC hU hN
  by_cases h : ∃ w, Mid G w
  · obtain ⟨w, hw⟩ := h
    obtain ⟨k1, G1, φ, hk, h1, h2, h3, h7, h4⟩ := exists_contraction_of_one_bivalent_vertex hg hS hC hU hN hw
    obtain ⟨k2, G2, ψ, h5, h6⟩ := ih k1 (by omega) G1 h2 h3 h7 h4
    exact ⟨k2, G2, φ ∘ ψ, isGraphContraction_trans p h1 h5, h6⟩
  refine ⟨k, G, id, isGraphContraction_refl p G, ⟨fun v => ⟨(hS.1 v).1, (hS.1 v).2.resolve_right fun h' => h ⟨v, h'⟩⟩, hS.2⟩,
    hC, hU, ?_⟩
  rw [Finset.sum_add_distrib, sum_nv_eq_two_mul_add, ← Finset.mul_sum] at hN
  unfold CuspidalGraphOfGroups.Cnt
  omega

variable (p) in
theorem good_graph_of_bivalent_contraction : Good_Cut p := by
  intro hp F _ _ _ _ _ _ g n α β x k G hP hM hS hC hU hN
  obtain ⟨rfl, hM⟩ := hM
  obtain rfl : x = NodalSurfaceGroup.nl F := funext fun j => j.elim0
  obtain ⟨k', G1, φ, ⟨h1, h2, h3, h4, h5⟩, hS1, hC1, hU1, hN1⟩ := exists_contraction_of_bivalent_vertices (g := g) (by have := hM.1; omega) k G hS hC hU hN
  obtain ⟨y', hy, hc, hS2, hR, hK⟩ := exists_marking_with_same_flag_groups G1 hP hM hS1 hC1 (NodalSurfaceGroup.NodalGraphOfGroups.pres_main p F k' G1 hP hS1 hC1 hU1)
  have hCl := edge_classes_of_presentation hp hP hS2 hC1 hR
  refine ⟨k', { G1 with y := y', hy := hy }, φ, ⟨hS2, hCl, hC1, hN1, hR, hK⟩,
    NodalSurfaceGroup.Fn.rig_main p hp F g _ _ k' _ hP hM hS2 hCl hC1 hR, h1, h2, fun w => (h3 w).trans
      ⟨fun ⟨v, a, _⟩ => ⟨v, a⟩, fun ⟨v, a⟩ => ⟨v, a, (hS1.1 v).2⟩⟩, fun b' => ?_, fun b => ?_⟩
  · obtain ⟨b, a1, a2⟩ := h4 b'
    exact ⟨b, a1, 1, one_mem _, by rw [one_mul, inv_one, mul_one]; exact (hc b').trans a2⟩
  · obtain ⟨b', a⟩ := h5 b
    exact ⟨b', conjCyc_trans ⟨1, by rw [one_mul, inv_one, mul_one]; exact (hc b').symm⟩ a⟩

end
end AbsoluteGrothendieck.ClosedGroupLevels.Gd
