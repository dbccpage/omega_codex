import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.FixingTwoVertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.LargerStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.VertexGroupConjugates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.CrossedMapNotCoboundary

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section

def doubleEdgeMap {k k' : ℕ} (n : ℕ) (ε : Fin k' → Fin k) : Fin (k' + k' + n) → Fin (k + k + n) :=
  finSumFinEquiv ∘ Sum.map (finSumFinEquiv ∘ Sum.map ε ε ∘ finSumFinEquiv.symm) id ∘ finSumFinEquiv.symm

theorem doubleEdgeMap_injective {k k' : ℕ} (n : ℕ) {ε : Fin k' → Fin k} (h : Function.Injective ε) :
    Function.Injective (doubleEdgeMap n ε) :=
  finSumFinEquiv.injective.comp ((Function.Injective.sumMap (finSumFinEquiv.injective.comp
    ((h.sumMap h).comp finSumFinEquiv.symm.injective)) Function.injective_id).comp finSumFinEquiv.symm.injective)

variable (p : ℕ) [Fact p.Prime]

theorem fewerEdgesLargerVertexGroups_holds : FewerEdgesLargerVertexGroups p := by
  intro hp F _ _ _ _ _ _ g n α β x k k' G G' hP hM hG hG' hcc v
  choose ε hε using hcc
  have hεi : Function.Injective ε := fun e e' h => by_contra fun hne =>
    hG'.2.1.2 e e' hne (conjCyc_trans (conjCyc_symm₂ (hε e)) (h ▸ hε e'))
  have hn : 1 ≤ n := hM.1
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  choose dj hdj using fun l => isConj_iff.1 (hG.2.2.2.2.2.2 l)
  choose dj' hdj' using fun l => isConj_iff.1 (hG'.2.2.2.2.2.2 l)
  obtain ⟨V, _, _, _, _, _, _, o, tt, w, hT, hst, -, hoe⟩ := exists_doubleGraph_tree (Pt.pt_main p) hD hG hn dj hdj
  obtain ⟨V', _, _, _, _, _, _, o', tt', w', hT', hst', hsurj', -⟩ := exists_doubleGraph_tree (Pt.pt_main p) hD hG' hn dj' hdj'
  have hRed := fn_red (doubleGraphTargetGenerator G i i') o tt w (doubleVertexGroup G i i') (doubleGraphEdgeOrigin G) (doubleGraphEdgeTarget G) (doubleGraphEdgeElement G i i' t dj) hst
    (fun e => (hoe e).1) (fun e => (hoe e).2) (double_vertex_group_not_le_procyclic hD hp hP hG.1)
  have hN := Pt.rn_main p D _ (doubleGraphTargetGenerator G i i') V o tt hD.1 hT hRed
  have hc2 : ∀ E, ConjCyc (doubleGraphTargetGenerator G i i' (doubleEdgeMap n ε E)) (doubleGraphTargetGenerator G' i i' E) := by
    intro E
    induction E using Fin.addCases with
    | left E1 =>
      induction E1 using Fin.addCases with
      | left e =>
        simp only [doubleEdgeMap, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
          Sum.map_inl, finSumFinEquiv_apply_left, doubleGraphTargetGenerator, Fin.append_left]
        exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ i hD.2.2.1 (hε e)
      | right e =>
        simp only [doubleEdgeMap, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
          Sum.map_inl, Sum.map_inr, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, doubleGraphTargetGenerator, Fin.append_left, Fin.append_right]
        exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ i' hD.2.2.2.1 (hε e)
    | right l =>
      simp only [doubleEdgeMap, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
        Sum.map_inr, id, finSumFinEquiv_apply_right, doubleGraphTargetGenerator, Fin.append_right]
      exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ i' hD.2.2.2.1 (conjCyc_trans (conjCyc_symm₂ (hG.1.2.2 l)) (hG'.1.2.2 l))
  obtain ⟨v', hv'⟩ := exists_vertex_fixed_by_stabilizer₂ p (doubleEdgeMap n ε) (doubleEdgeMap_injective n hεi) hD.1 hD.2.1 hT
    (maxCyc_doubleGraphTargetGenerator hD hp hP hM hG.1 hG.2.1) hN hT' hc2 (w' (Fin.castAdd _ 0)) (w (Fin.castAdd _ v))
  obtain ⟨b, f, rfl⟩ := hsurj' v'
  have key : ∀ d ∈ G.D v, f⁻¹ * i d * f ∈ doubleVertexGroup G' i i' b := by
    intro d hd
    have h1 := hv' (i d) (by rw [hst, doubleVertexGroup_castAdd]; exact ⟨d, hd, rfl⟩)
    rw [← hst', mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]
  induction b using Fin.addCases with
  | left b0 =>
    refine ⟨b0, r f, fun d hd => mem_cj_iff_inv_mul_mul_mem.2 ?_⟩
    have h2 := key d hd
    rw [doubleVertexGroup_castAdd] at h2
    obtain ⟨d', hd', he⟩ := h2
    have e : (r f)⁻¹ * d * r f = d' := by
      rw [← hD.2.2.2.2.2.1 d', he]
      simp only [map_mul, map_inv, hD.2.2.2.2.2.1]
    rw [e]
    exact hd'
  | right b0 =>
    refine ⟨b0, r f, fun d hd => mem_cj_iff_inv_mul_mul_mem.2 ?_⟩
    have h2 := key d hd
    rw [doubleVertexGroup_natAdd] at h2
    obtain ⟨d', hd', he⟩ := h2
    have e : (r f)⁻¹ * d * r f = d' := by
      rw [← hD.2.2.2.2.2.2.1 d', he]
      simp only [map_mul, map_inv, hD.2.2.2.2.2.1]
    rw [e]
    exact hd'

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd
