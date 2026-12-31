import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleVertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleEdgeClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.StabiliserImages

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ell_main : Ell_Cut p := by
  intro hPT hRN hMV hp F _ _ _ _ _ _ g n α β x F' _ _ _ _ _ _ g' α' β' x' k k' G G' φ u ε hP hM hM' hG hG'
    hφ hmk hcc v
  have hP' := fn_prop p φ hφ hP
  have hn : 1 ≤ n := hM.1
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, -⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  obtain ⟨D', _, _, _, _, _, _, A', B', j, j', r', t', c0', hD', -⟩ := SurfaceGroupDouble.dbl_main p F' g' n α' β' x' hP' hM'
  obtain ⟨Φ, hΦc, hΦi, s, hΦi'⟩ := exists_mulEquiv_doubles_extending hD hD' φ hφ u hmk
  choose dj hdj using fun l => isConj_iff.1 (hG.2.2.2.2.2.2 l)
  choose dj' hdj' using fun l => isConj_iff.1 (hG'.2.2.2.2.2.2 l)
  obtain ⟨V, _, _, _, _, _, _, o, tt, w, hT, hst, -, hoe⟩ := exists_doubleGraph_tree hPT hD hG hn dj hdj
  obtain ⟨V', _, _, _, _, _, _, o', tt', w', hT', hst', hsurj', -⟩ := exists_doubleGraph_tree hPT hD' hG' hn dj' hdj'
  have hRed := fn_red (doubleGraphTargetGenerator G i i') o tt w (doubleVertexGroup G i i') (doubleGraphEdgeOrigin G) (doubleGraphEdgeTarget G) (doubleGraphEdgeElement G i i' t dj) hst
    (fun e => (hoe e).1) (fun e => (hoe e).2) (double_vertex_group_not_le_procyclic hD hp hP hG.1)
  have hN := hRN D _ (doubleGraphTargetGenerator G i i') V o tt hD.1 hT hRed
  obtain ⟨v', hv'⟩ := hMV D _ A B _ (doubleGraphTargetGenerator G i i') V o tt D' _ (doubleGraphTargetGenerator G' j j') V' o' tt' Φ (fn_eps ε) hD.1
    hD.2.1 hT (maxCyc_doubleGraphTargetGenerator hD hp hP hM hG.1 hG.2.1) hN hT' hΦc
    (conjCyc_doubleGraphTargetGenerator_map φ Φ ε s hΦi hΦi' hD'.2.2.1 hD'.2.2.2.1 hcc (fn_leg_cc φ u hmk dj hdj dj' hdj'))
    (w (Fin.castAdd _ v))
  obtain ⟨b, f, rfl⟩ := hsurj' v'
  have key : ∀ d ∈ G.D v, f⁻¹ * j (φ d) * f ∈ doubleVertexGroup G' j j' b := by
    intro d hd
    have h1 := hv' (i d) (by rw [hst, doubleVertexGroup_castAdd]; exact ⟨d, hd, rfl⟩)
    rw [hΦi] at h1
    rw [← hst', mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]
  induction b using Fin.addCases with
  | left b0 =>
    refine ⟨b0, r' f, fun d hd => ?_⟩
    have h2 := key d hd
    rw [doubleVertexGroup_castAdd] at h2
    obtain ⟨d', hd', he⟩ := h2
    have e : (r' f)⁻¹ * φ d * r' f = d' := by
      rw [← hD'.2.2.2.2.2.1 d', he]
      simp only [map_mul, map_inv, hD'.2.2.2.2.2.1]
    rw [e]
    exact hd'
  | right b0 =>
    refine ⟨b0, r' f, fun d hd => ?_⟩
    have h2 := key d hd
    rw [doubleVertexGroup_natAdd] at h2
    obtain ⟨d', hd', he⟩ := h2
    have e : (r' f)⁻¹ * φ d * r' f = d' := by
      rw [← hD'.2.2.2.2.2.2.1 d', he]
      simp only [map_mul, map_inv, hD'.2.2.2.2.2.1]
    rw [e]
    exact hd'
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
