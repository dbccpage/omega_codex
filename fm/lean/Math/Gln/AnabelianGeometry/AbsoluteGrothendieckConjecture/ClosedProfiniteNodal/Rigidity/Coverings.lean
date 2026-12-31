import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Rigidity.Coverings

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n k' n' : ℕ} {G : CuspidalGraphOfGroups F k n} {N : Subgroup F} {S : NodalGraphShape k' n'} {A : Grd N S}
  {pv : Fin (S.r + 1) → Fin (G.r + 1)} {fv : Fin (S.r + 1) → F} {pb : GraphFlag k' n' → GraphFlag k n} {fb : GraphFlag k' n' → F}

theorem covering_legs_eq_zero (hC : Cov G N S A pv fv pb fb) (hn : n = 0) : n' = 0 := by
  by_contra h
  obtain ⟨j, -⟩ := hC.2.2.2.2.2 ⟨0, Nat.pos_of_ne_zero h⟩
  have := j.pos
  omega

theorem covering_edges_pos (hC : Cov G N S A pv fv pb fb) (hk : 0 < k) : 0 < k' := by
  obtain ⟨b, ⟨hb, -⟩, -⟩ := hC.2.2.2.1 (Sum.inl (⟨0, hk⟩, true)) 1
  obtain ⟨e', -⟩ := covering_flag_over_edge hC hb
  exact e'.pos

theorem covering_invariant_function_const {p : ℕ} (hC : Cov G N S A pv fv pb fb) (hS : IsStableConnectedShape S) (b : Fin (G.r + 1) → F → ZMod p)
    (h1 : ∀ u ∈ N, ∀ (v : Fin (G.r + 1)) (f : F), b v (u * f) = b v f)
    (h2 : ∀ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G.D v, b v (f * d) = b v f)
    (h3 : ∀ (e : Fin k) (f : F), b (G.vo e) (f * G.t e) = b (G.vt e) f) (v : Fin (G.r + 1)) (f : F) :
    b v f = b (pv 0) (fv 0) := by
  obtain ⟨w, ⟨rfl, u, hu, d, hd, rfl⟩, -⟩ := hC.2.1 v f
  rw [h2 _ _ _ hd, h1 _ hu]
  have h4 : ∀ c : GraphFlag k' n', b (pv (S.vx c)) (fv (S.vx c)) = b (G.vx (pb c)) (fb c) := fun c => by
    rw [(hC.2.2.1 c).1, ← h2 _ _ _ (hC.2.2.1 c).2.1, mul_inv_cancel_left]
  refine hS.2.2 {w | b (pv w) (fv w) = b (pv 0) (fv 0)} rfl (fun e' => ?_) w
  obtain ⟨e, e1, e2, e3⟩ := hC.2.2.2.2.1 e'
  have : b (pv (S.vo e')) (fv (S.vo e')) = b (pv (S.vt e')) (fv (S.vt e')) := by
    rw [h4, h4, e1, e2, ← h1 _ (A.t e').2, e3]
    exact h3 e _
  simp only [Set.mem_ofPred_eq, this]

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
