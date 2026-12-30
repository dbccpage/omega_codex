import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.GraphContraction.TwoFixedVertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.LargerStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.VertexGroups

namespace AbsoluteGrothendieck.ClosedGroupLevels.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem edge_contraction_holds : FewerEdgesLargerVertexGroups₂ p := by
  intro hp F _ _ _ _ _ _ g n α β x k k' G G' hP hM hG hG' hcc v
  obtain ⟨rfl, hM⟩ := hM
  obtain rfl : x = NodalSurfaceGroup.nl F := funext fun j => j.elim0
  choose ε hε using hcc
  have hεi : Function.Injective ε := fun e e' h => by_contra fun hne =>
    hG'.2.1.2 e e' hne (conjCyc_trans (conjCyc_symm₂ (hε e)) (h ▸ hε e'))
  obtain ⟨⟨e0, -⟩ | j, -⟩ := NodalSurfaceGroup.Fn.fn_flag hG'.1 0
  swap
  · exact j.elim0
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, hst, -, -, hoe⟩ :=
    Pt.pt_tree hP hG.1 hG.2.2.1 hG.2.2.2.2.1 (ε e0)
  obtain ⟨V', _, _, _, _, _, _, o', t', w', hT', hst', hsurj', -⟩ :=
    Pt.pt_tree hP hG'.1 hG'.2.2.1 hG'.2.2.2.2.1 e0
  have hRed := fn_red G.c o t w G.D G.vo G.vt G.t hst (fun e => (hoe e).1) (fun e => (hoe e).2)
    (fun a z h => vertex_group_not_le_procyclic hp hP hG.1 a z h)
  have hN := Pt.rn_main p F k G.c V o t hP hT hRed
  obtain ⟨v', hv'⟩ := LevelTreeComparison.Gd.exists_vertex_fixed_by_stabilizer₂ p ε hεi hP hM hT (fun e => (hG.2.1.1 e).1) hN hT' hε (w' 0) (w v)
  obtain ⟨b, f, rfl⟩ := hsurj' v'
  refine ⟨b, f, fun d hd => mem_cj_iff_inv_mul_mul_mem.2 ?_⟩
  have h1 := hv' d (by rw [hst]; exact hd)
  rw [← hst', mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]

end
end AbsoluteGrothendieck.ClosedGroupLevels.Gd
