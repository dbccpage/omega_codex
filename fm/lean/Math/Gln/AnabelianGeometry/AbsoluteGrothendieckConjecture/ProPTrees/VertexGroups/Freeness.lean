import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.MarkedVertexGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.StabiliserNotOpen
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.CharacterRankTwo
namespace AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ}
    {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
    [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V} {R : ℕ} {r : Fin R → V} {ωs : Fin k × Bool → Fin R} {xs : Fin k × Bool → F}

theorem isClosed_vertex_stabilizer₂ (v : V) : IsClosed ((stabilizer F v : Subgroup F) : Set F) := by
  have h : ((stabilizer F v : Subgroup F) : Set F) = (fun x : F => x • v) ⁻¹' {v} := by
    ext x; simp [mem_stabilizer_iff]
  rw [h]
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const)

theorem flag_edge_mem_vertex_stabilizer (hT : isProfiniteTreeModP p c V o t) (hR : Reps c o t r ωs xs) (f : Fin k × Bool) :
    (xs f)⁻¹ * c f.1 * xs f ∈ stabilizer F (r (ωs f)) := by
  have hc : c f.1 ∈ Cyc (c f.1) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h1 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount.smul_edge_endpoint_eq_of_mem_cyc p c o t hT f.1 f.2 (c f.1) hc
  rw [mem_stabilizer_iff, mul_smul, mul_smul, hR.2.2 f, h1, ← hR.2.2 f, inv_smul_smul]

theorem has_flag (hT : isProfiniteTreeModP p c V o t) (hR : Reps c o t r ωs xs) (ω : Fin R) :
    ∃ f, ωs f = ω := by
  obtain ⟨f, x, hx⟩ := exists_smul_edgeEnd_eq p c o t hT (r ω)
  refine ⟨f, hR.2.1 (ωs f) ω (x * xs f) ?_⟩
  rw [mul_smul, hR.2.2 f, hx]

theorem exists_equiv_fin_flags_at_vertex (hT : isProfiniteTreeModP p c V o t) (hR : Reps c o t r ωs xs) (ω : Fin R) :
    ∃ m : ℕ, Nonempty (Fin (m + 1) ≃ {f : Fin k × Bool // ωs f = ω}) := by
  obtain ⟨f, hf⟩ := has_flag p hT hR ω
  have hpos : 0 < Fintype.card {f : Fin k × Bool // ωs f = ω} := Fintype.card_pos_iff.2 ⟨⟨f, hf⟩⟩
  exact ⟨Fintype.card {f : Fin k × Bool // ωs f = ω} - 1,
    ⟨(Fintype.equivFinOfCardEq (by omega)).symm⟩⟩

theorem vertex_stabilizer_free_two_le_rank (hLVL : TreeForOpenNormalSubgroup p) (hFreeFundamentalGroup : FreenessStep p) (hFD : FD_Cut p) (H : orthogonalProcyclicHypotheses p g a b c)
    (hk : 0 < k) (hT : isProfiniteTreeModP p c V o t) (hRed : isReducedTree c V o t) (hN : NoPartIsCoboundary p c o t)
    (hR : Reps c o t r ωs xs) (ω : Fin R) :
    ∃ (R' : ℕ) (v : Fin R' → (⊤ : Subgroup (stabilizer F (r ω)))), FreeSys p ⊤ R' v ∧ 2 ≤ R' := by
  have hno := not_open p hLVL H.1 H.2.1 hT H.2.2.1 hRed hN hk (r ω)
  have hfd := hFD F g a b k c V o t H.1 H.2.1 hT (r ω)
  obtain ⟨R', v, hv⟩ := hFreeFundamentalGroup F g a b H.1 H.2.1 _ (isClosed_vertex_stabilizer₂ (r ω)) hno hfd
  refine ⟨R', v, hv, ?_⟩
  obtain ⟨f, rfl⟩ := has_flag p hT hR ω
  have h2 := two_le_finrank_characters_modP p _ (two_independent_characters_stabilizer_of_flag p H hT hRed hR f)
  rwa [AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.basis_free_finrank p (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.RelatorNormalForm.a3_free_of_sys p v hv)] at h2
end
end
end AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
