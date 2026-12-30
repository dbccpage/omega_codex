import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodeExhaustion.TreeStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.VertexGroupConjugates

namespace AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
noncomputable section

def doubledEdgeMap {k k' n : ℕ} (ε : Fin k → Fin k') : Fin (k + k + n) → Fin (k' + k' + n) :=
  finSumFinEquiv ∘ Sum.map (finSumFinEquiv ∘ Sum.map ε ε ∘ finSumFinEquiv.symm) id ∘ finSumFinEquiv.symm

theorem doubledEdgeMap_injective {k k' n : ℕ} {ε : Fin k → Fin k'} (h : Function.Injective ε) :
    Function.Injective (doubledEdgeMap (n := n) ε) :=
  finSumFinEquiv.injective.comp ((Function.Injective.sumMap (finSumFinEquiv.injective.comp
    ((Function.Injective.sumMap h h).comp finSumFinEquiv.symm.injective)) Function.injective_id).comp
      finSumFinEquiv.symm.injective)

variable {p : ℕ} [Fact p.Prime]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k k' n g : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F k' n} {α β : Fin g → F} {x : Fin n → F}

theorem conjCyclic_doubledEdgeMap {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
    {i i' : F →* D} (ε : Fin k → Fin k') (hi : Continuous i) (hi' : Continuous i')
    (hcc : ∀ e, ConjCyc (G'.c (ε e)) (G.c e))
    (hleg : ∀ l, ConjCyc (G'.y (Sum.inr l)) (G.y (Sum.inr l))) (E : Fin (k + k + n)) :
    ConjCyc (doubleGraphTargetGenerator G' i i' (doubledEdgeMap ε E)) (doubleGraphTargetGenerator G i i' E) := by
  induction E using Fin.addCases with
  | left E1 =>
    induction E1 using Fin.addCases with
    | left e =>
      simp only [doubledEdgeMap, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
        Sum.map_inl, finSumFinEquiv_apply_left, doubleGraphTargetGenerator, Fin.append_left]
      exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ i hi (hcc e)
    | right e =>
      simp only [doubledEdgeMap, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
        Sum.map_inl, Sum.map_inr, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, doubleGraphTargetGenerator, Fin.append_left, Fin.append_right]
      exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ i' hi' (hcc e)
  | right l =>
    simp only [doubledEdgeMap, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd,
      Sum.map_inr, id, finSumFinEquiv_apply_right, doubleGraphTargetGenerator, Fin.append_right]
    exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ i' hi' (hleg l)

theorem retraction_maps_doubled_vertexGroup {D : Type} [Group D] {i i' : F →* D} {r : D →* F} (hr : ∀ z, r (i z) = z)
    (hr' : ∀ z, r (i' z) = z) (b : Fin (G.r + 1 + (G.r + 1))) :
    ∃ b0 : Fin (G.r + 1), ∀ z ∈ doubleVertexGroup G i i' b, r z ∈ G.D b0 := by
  induction b using Fin.addCases with
  | left b0 =>
    refine ⟨b0, fun z hz => ?_⟩
    rw [doubleVertexGroup_castAdd] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    rwa [hr]
  | right b0 =>
    refine ⟨b0, fun z hz => ?_⟩
    rw [doubleVertexGroup_natAdd] at hz
    obtain ⟨d, hd, rfl⟩ := hz
    rwa [hr']

theorem exists_conj_vertexGroup_le (hPT : PT_Cut p) (hRN : RN_Cut p) (hp : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x)
    (hG : G.Good p x g) (hG' : G'.Good p x g) (ε : Fin k → Fin k') (hε : Function.Injective ε)
    (hcc : ∀ e, ConjCyc (G'.c (ε e)) (G.c e)) (v : Fin (G'.r + 1)) :
    ∃ (w : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D v, f⁻¹ * d * f ∈ G.D w := by
  have hn : 1 ≤ n := hM.1
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  choose dj hdj using fun l => isConj_iff.1 (hG.2.2.2.2.2.2 l)
  choose dj' hdj' using fun l => isConj_iff.1 (hG'.2.2.2.2.2.2 l)
  obtain ⟨V, _, _, _, _, _, _, o, tt, w, hT, hst, hsurj, -⟩ := exists_doubleGraph_tree hPT hD hG hn dj hdj
  obtain ⟨V', _, _, _, _, _, _, o', tt', w', hT', hst', -, hoe⟩ := exists_doubleGraph_tree hPT hD hG' hn dj' hdj'
  have hRed := fn_red (doubleGraphTargetGenerator G' i i') o' tt' w' (doubleVertexGroup G' i i') (doubleGraphEdgeOrigin G') (doubleGraphEdgeTarget G')
    (doubleGraphEdgeElement G' i i' t dj') hst' (fun e => (hoe e).1) (fun e => (hoe e).2) (double_vertex_group_not_le_procyclic hD hp hP hG'.1)
  have hN := hRN D _ (doubleGraphTargetGenerator G' i i') V' o' tt' hD.1 hT' hRed
  obtain ⟨v', hv'⟩ := exists_vertex_fixed_by_stabilizer p (doubleGraphTargetGenerator G' i i') V' o' tt' (doubleGraphTargetGenerator G i i') V o tt (doubledEdgeMap ε) (doubledEdgeMap_injective hε)
    hD.1 hD.2.1 hT' (maxCyc_doubleGraphTargetGenerator hD hp hP hM hG'.1 hG'.2.1) hN hT
    (conjCyclic_doubledEdgeMap ε hD.2.2.1 hD.2.2.2.1 hcc
      (fun l => conjCyc_trans (conjCyc_symm₂ (hG'.1.2.2 l)) (hG.1.2.2 l)))
    (w (Fin.castAdd _ 0)) (w' (Fin.castAdd _ v))
  obtain ⟨b, f, rfl⟩ := hsurj v'
  obtain ⟨b0, hb⟩ := retraction_maps_doubled_vertexGroup (G := G) hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.1 b
  refine ⟨b0, r f, fun d hd => ?_⟩
  have key : f⁻¹ * i d * f ∈ doubleVertexGroup G i i' b := by
    have h1 := hv' (i d) (by rw [hst', doubleVertexGroup_castAdd]; exact ⟨d, hd, rfl⟩)
    rw [← hst, mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]
  have h2 := hb _ key
  simpa only [map_mul, map_inv, hD.2.2.2.2.2.1] using h2
end
end AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
