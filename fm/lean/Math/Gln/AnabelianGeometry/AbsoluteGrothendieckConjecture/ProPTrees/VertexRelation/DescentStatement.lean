import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.SystemJumps
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def JumpRelationFromFiniteLevel : Prop := ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (k : ℕ) (c : Fin k → F) (V : Type)
    [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V]
    [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), ProP p F → isProfiniteTreeModP p c V o t →
    ∀ (W : Subgroup F) [W.Normal], IsOpen (W : Set F) →
    ∀ (k' : ℕ) (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c), (∀ (w : W) e, η (w • e) = (w : F) • η e) →
    ∀ U : Fin k' → ℤ_[p]ˣ,
      (∀ H, IsEquivariantVertexHomSystem p W H → ∑ j, (U j : ℤ_[p]) * systemJump p W c o t H (η (baseEdge y j)) = 0) →
      (∀ j j', (η (baseEdge y j)).1 = (η (baseEdge y j')).1 → U j = U j') →
    ∀ (R : ℕ) (r : Fin R → V) ωs xs, Reps c o t r ωs xs → ∃ ε : Fin k × Bool → ℤ_[p]ˣ,
      ∀ ω l, IsHom p (stabilizer F (r ω)) l →
        ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), (ε f : ℤ_[p]) * l ((xs f)⁻¹ * c f.1 * xs f) = 0
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
