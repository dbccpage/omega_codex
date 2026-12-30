import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.EdgelessGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.TwoFixedVertices

namespace ProPGrothendieck.SO.FiniteOrbits₃
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt MulAction
theorem fixes_edge_of_fixes_two_vertices : ForallSurfaceGroupGraphs fun _ _ _ _ G => ∀ v w f, ∀ x ∈ G.D v, f * x * f⁻¹ ∈ G.D w → (v = w ∧ f ∈ G.D v) ∨ ∃ i g, g * x * g⁻¹ ∈ Cyc (G.c i) := by
  intro p _ Y k G k0 gd _ v w f x hx hf
  have hP : ProP p Y.Q := C.proP_surfaceGroup Y
  obtain ⟨V, _, _, _, _, _, _, o, t, u, hT, hst, -, hdis, -⟩ := pt_tree hP gd.1 gd.2.2.1 gd.2.2.2.2.1 ⟨0, k0⟩
  by_cases hne : u v = f⁻¹ • u w
  · obtain rfl := hdis w v f⁻¹ hne.symm
    exact .inl ⟨rfl, inv_mem_iff.1 (hst w ▸ (mem_stabilizer_iff.2 hne.symm : f⁻¹ ∈ stabilizer Y.Q (u w)))⟩
  have hcl : ∀ a : V, IsClosed (stabilizer Y.Q a : Set Y.Q) := fun a => isClosed_eq (continuous_id.smul continuous_const) continuous_const
  obtain ⟨⟨e, y⟩, -, h2⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty.tr_star_main p Y.Q k G.c V o t hP hT (stabilizer Y.Q (u v) ⊓ stabilizer Y.Q (f⁻¹ • u w)) _ _ ((hcl _).inter (hcl _)) hne fun g hg => ⟨hg.1, hg.2⟩
  induction y using QuotientGroup.induction_on with | _ s => ?_
  have a : x • u v = u v := mem_stabilizer_iff.1 ((hst v).ge hx)
  have b : (f * x * f⁻¹) • u w = u w := mem_stabilizer_iff.1 ((hst w).ge hf)
  exact .inr ⟨e, s⁻¹, pt_fix_edge (h2 x ⟨a, mem_stabilizer_iff.2 ((smul_eq_iff_eq_inv_smul f).1 (by rw [smul_smul, smul_smul]; exact b))⟩)⟩
theorem vertexGroupMalnormalOffEdges_holds : VertexGroupMalnormalOffEdges := fun p _ Y k G k0 gd rg v f x hx hf => (fixes_edge_of_fixes_two_vertices p Y k G k0 gd rg v v f x hx hf).imp_left And.right
theorem vertex_eq_or_conj_mem_cyc_edge : ForallSurfaceGroupGraphs fun _ _ _ _ G => ∀ v w f, ∀ x ∈ G.D v, f * x * f⁻¹ ∈ G.D w → v = w ∨ ∃ i g, g * x * g⁻¹ ∈ Cyc (G.c i) :=
  fun p _ Y k G k0 gd rg v w f x hx hf => (fixes_edge_of_fixes_two_vertices p Y k G k0 gd rg v w f x hx hf).imp_left And.left
end ProPGrothendieck.SO.FiniteOrbits₃
