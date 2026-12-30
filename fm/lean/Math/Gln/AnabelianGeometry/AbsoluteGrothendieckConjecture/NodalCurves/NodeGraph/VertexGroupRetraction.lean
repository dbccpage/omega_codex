import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.DoubleSides
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.NodeSwap

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  [T2Space D] [TotallyDisconnectedSpace D] {V : Type} [TopologicalSpace V] [T2Space V] [MulAction D V]
  [ContinuousSMul D V] {n k : ℕ} {x : Fin n → F} {c : Fin k → F} {i i' : F →* D} (r0 : D →* F)
  (hr0 : Continuous r0) (hri : ∀ z, r0 (i z) = z) (hri' : ∀ z, r0 (i' z) = z)
  {o t : procyclicCosetSpace (Fam i i' x c) → V} {R : ℕ} {rr : Fin R → V}
  {ωs : Fin (n + (k + k)) × Bool → Fin R} {xs : Fin (n + (k + k)) × Bool → D}
include hr0 hri hri'

omit [TotallyDisconnectedSpace F] [TotallyDisconnectedSpace D] in
theorem vertex_marking_map_retraction (ω : Fin R) {g' n' : ℕ} {α β : Fin g' → stabilizer D (rr ω)}
    {y : Fin n' → stabilizer D (rr ω)} (hV : CuspsAreEdgeGroupsAtVertex p (Fam i i' x c) rr ωs xs ω α β y)
    (hside : stabilizerInConjImage i (rr ω) ∨ stabilizerInConjImage i' (rr ω)) :
    IsClosed (((stabilizer D (rr ω)).map r0 : Subgroup F) : Set F) ∧
      MarkSys p (fun j => r0.subgroupMap _ (α j)) (fun j => r0.subgroupMap _ (β j))
        (fun j => r0.subgroupMap _ (y j)) ∧
      ∃ φ : Fin n' ≃ {f // ωs f = ω}, ∀ e, ∃ u ∈ (stabilizer D (rr ω)).map r0,
        Cyc ((r0.subgroupMap _ (y e) : (stabilizer D (rr ω)).map r0) : F) =
          Cyc (u * ((r0 (xs (φ e)))⁻¹ * Fam (MonoidHom.id F) (MonoidHom.id F) x c (φ e).1.1 * r0 (xs (φ e))) * u⁻¹) := by
  have hb : Function.Bijective (r0.subgroupMap (stabilizer D (rr ω))) := by
    rcases hside with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact subgroupMap_bijective_of_le_conj_section i r0 hri _ s hs
    · exact subgroupMap_bijective_of_le_conj_section i' r0 hri' _ s hs
  obtain ⟨hc, hmk⟩ := markSys_subgroupMap p r0 hr0 _
    (isClosed_eq (continuous_id.smul continuous_const) continuous_const) hb hV.1
  obtain ⟨φ, hφ⟩ := hV.2
  refine ⟨hc, hmk, φ, fun e => ?_⟩
  obtain ⟨u, hu, he⟩ := hφ e
  refine ⟨r0 u, ⟨u, hu, rfl⟩, ?_⟩
  rw [← pre_fam_r0 i i' x c r0 hri hri']
  change Cyc (r0 (y e)) = _
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, grp_cyc_map r0 hr0,
    grp_cyc_map r0 hr0, he]

omit [TotallyDisconnectedSpace F] [TotallyDisconnectedSpace D] [CompactSpace F] [T2Space F] [CompactSpace D] in
theorem pre_push_mem (hT : isProfiniteTreeModP p (Fam i i' x c) V o t) (hRe : Reps (Fam i i' x c) o t rr ωs xs)
    (f : Fin (n + (k + k)) × Bool) :
    (r0 (xs f))⁻¹ * Fam (MonoidHom.id F) (MonoidHom.id F) x c f.1 * r0 (xs f) ∈
      (stabilizer D (rr (ωs f))).map r0 := by
  have h0 : Fam i i' x c f.1 • baseEdge (Fam i i' x c) f.1 = baseEdge (Fam i i' x c) f.1 :=
    (smul_edge_eq_iff_mem_cyc f.1 1 _).2 (by simpa using grp_self (Fam i i' x c f.1))
  have h1 : Fam i i' x c f.1 • baseEdgeEndpoint (Fam i i' x c) o t f = baseEdgeEndpoint (Fam i i' x c) o t f := by
    obtain ⟨s, _ | _⟩ := f
    · show _ • o _ = o _
      rw [← hT.2.2.1, h0]
    · show _ • t _ = t _
      rw [← hT.2.2.2.1, h0]
  refine ⟨(xs f)⁻¹ * Fam i i' x c f.1 * xs f, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_stabilizer_iff, ← smul_smul, ← smul_smul, hRe.2.2 f, h1, inv_smul_eq_iff, hRe.2.2 f]
  · simp only [map_mul, map_inv, pre_fam_r0 i i' x c r0 hri hri']
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
