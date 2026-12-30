import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.LevelRelation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.SaturatedFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.RankCount.SurfaceGroupObstruction
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)}
    {k : ℕ} {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}
    {R : ℕ} {r : Fin R → V} {ωs : Fin k × Bool → Fin R} {xs : Fin k × Bool → F}

theorem noUnitVectorIsJump_of_noPartIsCoboundary (hU : CrossingHomNeZero p) (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    (hT : isProfiniteTreeModP p c V o t) (hM : ∀ s, MaxCyc (c s)) (hN : NoPartIsCoboundary p c o t)
    (hprim : ∀ s, ∃ l ∈ locallyConstantHomsZMod p F, l (c s) ≠ 0) (hR : Reps c o t r ωs xs) :
    NoUnitVectorIsJump p c r ωs xs := by
  intro s0 hPh
  obtain ⟨f, hf⟩ := hT.2.2.2.2.2.2 (edgeOrbitIndicator p c s0)
  obtain ⟨z, v, hzv⟩ := hU F g a b k c V o t hP hS hT hM hN s0 (hprim s0) f hf
  exact hzv (AbsoluteGrothendieck.ProPTreeDecomposition.TreeRankCount.invariant_of_jump_eq_indicator_of_mem_range p hS hT (Fin R) r hR.1 hR.2.1 ωs xs hR.2.2 s0 hPh f hf z v)

theorem isClosed_vertex_stabilizer (v : V) : IsClosed ((stabilizer F v : Subgroup F) : Set F) := by
  have h : ((stabilizer F v : Subgroup F) : Set F) = (fun x : F => x • v) ⁻¹' {v} := by
    ext x; simp [mem_stabilizer_iff]
  rw [h]
  exact isClosed_singleton.preimage (continuous_id.smul continuous_const)

theorem flag_conj_mem_stabilizer (hT : isProfiniteTreeModP p c V o t) (hR : Reps c o t r ωs xs) (f : Fin k × Bool) :
    (xs f)⁻¹ * c f.1 * xs f ∈ stabilizer F (r (ωs f)) := by
  have hc : c f.1 ∈ Cyc (c f.1) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h1 := smul_edge_endpoint_eq_of_mem_cyc p c o t hT f.1 f.2 (c f.1) hc
  rw [mem_stabilizer_iff, mul_smul, mul_smul, hR.2.2 f, h1, ← hR.2.2 f, inv_smul_smul]
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
