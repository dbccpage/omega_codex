import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Count
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.ReducedTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.HomomorphismExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CentralExtension.Isotropy

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem hasTwoIndependentHoms_stabilizer_endpoints {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ}
    {c : Fin k → F} (H : orthogonalProcyclicHypotheses p g a b c) {V : Type} [TopologicalSpace V] [T2Space V]
    [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V} (ht : isProfiniteTreeModP p c V o t)
    (hr : isReducedTree c V o t) (i : Fin k) : hasTwoIndependentHomsZMod p (MulAction.stabilizer F (o (baseEdge c i))) ∧
      hasTwoIndependentHomsZMod p (MulAction.stabilizer F (t (baseEdge c i))) := by
  obtain ⟨-, -, heo, het, -⟩ := ht
  have key : ∀ (w : V), (∀ x ∈ Cyc (c i), x • w = w) →
      (∃ x ∉ Cyc (c i), x • w = w) → hasTwoIndependentHomsZMod p (MulAction.stabilizer F w) := by
    intro w hw ⟨x0, hx0, hx0w⟩
    by_contra hT
    have hcl : IsClosed (MulAction.stabilizer F w : Set F) := by
      have : (MulAction.stabilizer F w : Set F) = {z : F | z • w = w} := by
        ext z; simp [MulAction.mem_stabilizer_iff]
      rw [this]
      exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    obtain ⟨x, hx⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.ProcyclicCriterion.procyclicOfNoTwoHoms_holds p F H.1 _ hcl hT
    have h1 : Cyc (c i) ≤ Cyc x := fun z hz => hx (MulAction.mem_stabilizer_iff.2 (hw z hz))
    exact hx0 ((H.2.2.1 i).2 x h1 (hx (MulAction.mem_stabilizer_iff.2 hx0w)))
  refine ⟨key _ (fun x hx => ?_) (hr i).1, key _ (fun x hx => ?_) (hr i).2⟩
  · rw [← heo, smul_baseEdge_of_mem_cyc c i x hx]
  · rw [← het, smul_baseEdge_of_mem_cyc c i x hx]

theorem orthogonalProcyclicSharpCount_of_tree_ext_split_dim (htree : TreeReducedNoFixedVertex p) (hE : vertexPreimageHomsExtend p) (hSp : centralRetractionKillsForm p) (hD : vertexVanishingHomsDimLeGenus p) :
    OrthogonalProcyclicSharpCount p := by
  intro F _ _ _ _ _ _ g a b k c H
  have hS := H.2.1
  have hg2 : 2 ≤ g := hS.1
  rcases Nat.eq_zero_or_pos k with hk | hk
  · omega
  obtain ⟨V, _, _, _, _, _, _, o, t, hT, hr, hnf⟩ := htree F g a b k c H
  have := finiteDimensional_surfaceHoms p F g a b hS
  have hH := finrank_surfaceHoms_le_two_mul_genus p F g a b hS
  have := finite_vertex_orbits_of_tree p c o t hT
  have : FiniteDimensional (ZMod p) (homsVanishingOnStabilizers p F V) :=
    Module.Finite.of_injective (Submodule.inclusion (vanishingHoms_le_homs p F V))
      (Submodule.inclusion_injective _)
  have hB := succ_le_finrank_vanishingHoms_add_card_orbits p c o t hT ⟨0, hk⟩
  have hC := two_mul_card_orbits_add_finrank_le p c o t hE hSp H.1 hS ⟨0, hk⟩ hT hnf (hasTwoIndependentHoms_stabilizer_endpoints p H hT hr)
  have hH0 := hD F g a b hS k c V o t hT ⟨o (baseEdge c ⟨0, hk⟩)⟩
  omega

theorem orthogonalProcyclicSharpCount_holds : OrthogonalProcyclicSharpCount p := orthogonalProcyclicSharpCount_of_tree_ext_split_dim p (character_tree_reduced_no_fixed_vertex p) (vertexPreimageHomsExtend_holds p) (centralRetractionKillsForm_holds p) (vertexVanishingHomsDimLeGenus_holds p)
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
