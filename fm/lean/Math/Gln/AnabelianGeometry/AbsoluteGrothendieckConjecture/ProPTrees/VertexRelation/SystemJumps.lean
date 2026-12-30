import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.SystemExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexRelation.EdgeGroupInclusion
namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V]

def systemJump (W : Subgroup F) [W.Normal] {k : ℕ} (c : Fin k → F) (o t : procyclicCosetSpace c → V) (H : V → F → ℤ_[p])
    (e : procyclicCosetSpace c) : ℤ_[p] :=
  H (t e) (canonicalEdgeGenerator W c e) - H (o e) (canonicalEdgeGenerator W c e)

theorem isUnit_of_toZMod_ne_zero (x : ℤ_[p]) (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hx
  have h1 : x ∈ IsLocalRing.maximalIdeal ℤ_[p] := hx
  rw [← PadicInt.ker_toZMod] at h1
  exact h h1

theorem cyc_canonicalEdgeGenerator_le {W : Subgroup F} [W.Normal] (hWo : IsOpen (W : Set F)) {k : ℕ} {c : Fin k → F}
    {o t : procyclicCosetSpace c → V} (hT : isProfiniteTreeModP p c V o t) (e : procyclicCosetSpace c) (b : Bool) :
    Cyc (canonicalEdgeGenerator W c e) ≤ stabilizer F (cond b (t e) (o e)) ⊓ W := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 ⟨?_, canonicalEdgeGenerator_mem e⟩)
    ((isClosed_vertex_stabilizer _).inter (Subgroup.isClosed_of_isOpen W hWo))
  cases b
  · show canonicalEdgeGenerator W c e • o e = o e
    rw [← hT.2.2.1, canonicalEdgeGenerator_smul_self]
  · show canonicalEdgeGenerator W c e • t e = t e
    rw [← hT.2.2.2.1, canonicalEdgeGenerator_smul_self]

theorem jump_sys {W : Subgroup F} [W.Normal] (hWo : IsOpen (W : Set F)) {k k' : ℕ} {c : Fin k → F}
    {o t : procyclicCosetSpace c → V} (hT : isProfiniteTreeModP p c V o t) (y : Fin k' → W) (η : procyclicCosetSpace y ≃ₜ procyclicCosetSpace c)
    (hη : ∀ (w : W) e, η (w • e) = (w : F) • η e) (hTW : isProfiniteTreeModP p y V (o ∘ η) (t ∘ η))
    {R' : ℕ} {r' : Fin R' → V} {ωs' : Fin k' × Bool → Fin R'} {xs' : Fin k' × Bool → W}
    (hR' : Reps y (o ∘ η) (t ∘ η) r' ωs' xs') {H : V → F → ℤ_[p]} (hH : IsEquivariantVertexHomSystem p W H) (j : Fin k')
    (w : ℤ_[p]ˣ) (hw : ∀ (H' : Subgroup F) (l : F → ℤ_[p]), Cyc (canonicalEdgeGenerator W c (η (baseEdge y j))) ≤ H' →
      IsHom p H' l → l (y j) = w * l (canonicalEdgeGenerator W c (η (baseEdge y j)))) :
    vertexFamilyJump y ωs' xs' (fun ω (x : W) => H (r' ω) x) j = w * systemJump p W c o t H (η (baseEdge y j)) := by
  have key : ∀ b : Bool, H (r' (ωs' (j, b))) (((xs' (j, b))⁻¹ * y j * xs' (j, b) : W) : F) =
      w * H (cond b (t (η (baseEdge y j))) (o (η (baseEdge y j)))) (canonicalEdgeGenerator W c (η (baseEdge y j))) := by
    intro b
    have hv : ((xs' (j, b) : W) : F) • r' (ωs' (j, b)) = cond b (t (η (baseEdge y j))) (o (η (baseEdge y j))) := by
      have := hR'.2.2 (j, b)
      cases b <;> exact this
    have hfix : ((y j : W) : F) ∈ stabilizer F (((xs' (j, b) : W) : F) • r' (ωs' (j, b))) ⊓ W := by
      haveI := w_compact hWo
      haveI := w_csmul W V
      refine ⟨?_, (y j).2⟩
      have h1 := smul_edge_endpoint_eq_of_mem_cyc p y (o ∘ η) (t ∘ η) hTW j b (y j) (cyc_self _)
      have h2 := hR'.2.2 (j, b)
      show (y j) • (xs' (j, b)) • r' (ωs' (j, b)) = (xs' (j, b)) • r' (ωs' (j, b))
      rw [h2]
      exact h1
    have e1 := sys_eval p hH (r' (ωs' (j, b))) _ (xs' (j, b)).2 _ hfix
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← e1, hv]
    rw [hv] at hfix
    exact hw _ _ (cyc_canonicalEdgeGenerator_le p hWo hT _ b) (hH.1 _)
  simp only [vertexFamilyJump, systemJump]
  rw [key true, key false]
  simp only [cond_true, cond_false]
  ring
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexRelation
