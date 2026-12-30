import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodeExhaustion.FiniteOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodeExhaustion.TreeStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.VertexGroups

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn MulAction
open AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k k' g : ℕ} {G : CuspidalGraphOfGroups F k 0} {G' : CuspidalGraphOfGroups F k' 0}
  {α β : Fin g → (⊤ : Subgroup F)}

theorem nonempty_edges (hS : G.Str p (nl F)) : Nonempty (Fin k) := by
  obtain ⟨⟨e0, -⟩ | j, -⟩ := NodalSurfaceGroup.Fn.fn_flag hS 0
  · exact ⟨e0⟩
  · exact j.elim0

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_conj_vertexGroup_le₂ (hp : p ≠ 2) (hP : ProP p F) (hM : SurfSys p ⊤ g α β)
    (hG : G.Good p (nl F) g) (hG' : G'.Good p (nl F) g) (ε : Fin k → Fin k') (hε : Function.Injective ε)
    (hcc : ∀ e, ConjCyc (G'.c (ε e)) (G.c e)) (v : Fin (G'.r + 1)) :
    ∃ (w : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D v, f⁻¹ * d * f ∈ G.D w := by
  obtain ⟨e0⟩ := nonempty_edges hG.1
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, hst, hsurj, -⟩ :=
    Pt.pt_tree hP hG.1 hG.2.2.1 hG.2.2.2.2.1 e0
  obtain ⟨V', _, _, _, _, _, _, o', t', w', hT', hst', -, -, hoe⟩ :=
    Pt.pt_tree hP hG'.1 hG'.2.2.1 hG'.2.2.2.2.1 (ε e0)
  have hRed := fn_red G'.c o' t' w' G'.D G'.vo G'.vt G'.t hst' (fun e => (hoe e).1) (fun e => (hoe e).2)
    (fun a z h => vertex_group_not_le_procyclic hp hP hG'.1 a z h)
  have hN := Pt.rn_main p F k' G'.c V' o' t' hP hT' hRed
  obtain ⟨v', hv'⟩ := exists_vertex_fixed_by_stabilizer p G'.c V' o' t' G.c V o t ε hε hP hM hT' (fun e => (hG'.2.1.1 e).1) hN hT hcc
    (w 0) (w' v)
  obtain ⟨b, f, rfl⟩ := hsurj v'
  refine ⟨b, f, fun d hd => ?_⟩
  have h1 := hv' d (by rw [hst']; exact hd)
  rw [← hst, mem_stabilizer_iff, mul_smul, mul_smul, h1, inv_smul_smul]

theorem nd0_key (hP : ProP p F) (hG : G.Good p (nl F) g)
    {v : Fin (G.r + 1)} {z f : F} (hz : z ∈ G.D v) (hf : f⁻¹ * z * f ∈ G.D v) (hN : ¬ memConjFlagGroup G z) :
    f ∈ G.D v := by
  obtain ⟨e0⟩ := nonempty_edges hG.1
  obtain ⟨V, _, _, _, _, _, _, o, tt, w, hT, hst, -⟩ := Pt.pt_tree hP hG.1 hG.2.2.1 hG.2.2.2.2.1 e0
  have hmem : ∀ d ∈ G.D v, d • w v = w v := fun d hd => by
    rwa [← mem_stabilizer_iff, hst]
  by_cases h : w v = f • w v
  · have h1 : f ∈ stabilizer F (w v) := h.symm
    rwa [hst] at h1
  · have hle : ∀ a : V, z • a = a → Cyc z ≤ stabilizer F a := fun a ha =>
      Subgroup.topologicalClosure_minimal _ (by rwa [Subgroup.zpowers_le])
        (isClosed_eq (continuous_id.smul continuous_const) continuous_const)
    have h2 : z • f • w v = f • w v := by
      have h3 := hmem _ hf
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at h3
    obtain ⟨⟨E, q⟩, -, he⟩ := ProPTreeDecomposition.EffectiveTreeProperty.tr_star_main p F k G.c V o tt hP hT (Cyc z) _ _
      (Subgroup.isClosed_topologicalClosure _) h (fun a ha => ⟨hle _ (hmem z hz) ha, hle _ h2 ha⟩)
    exfalso
    induction q using QuotientGroup.induction_on with
    | H s =>
      have h4 : (⟨E, QuotientGroup.mk (z * s)⟩ : procyclicCosetSpace G.c) = ⟨E, QuotientGroup.mk s⟩ := he z (grp_self _)
      have h5 := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj h4).2).symm
      rw [← mul_assoc] at h5
      exact hN ⟨Sum.inl (E, true), s, (mem_cyc_conj_iff₂ _ _ _).2 h5⟩
end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
