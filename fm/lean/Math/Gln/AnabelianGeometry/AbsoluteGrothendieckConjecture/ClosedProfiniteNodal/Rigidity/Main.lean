import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Rigidity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Rigidity.CoveringVertices

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups yG)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem graphOfProfiniteGroups_rigid : Rig_Cut p := by
  intro h1 h2 h3 h4 hp F _ _ _ _ _ _ k n G x hn hk hS hP
  have hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v := by
    obtain ⟨S, A, rfl⟩ := NodalDataConverse.gr_onto G
    exact (h2 F k n S A x hn hk hS hP).2
  have hD : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F) := fun v => (hS.1 v).1
  have lev : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → ∃ (k' n' : ℕ) (S : NodalGraphShape k' n') (A : Grd N S)
      (pv : Fin (S.r + 1) → Fin (G.r + 1)) (fv : Fin (S.r + 1) → F) (pb : GraphFlag k' n' → GraphFlag k n) (fb : GraphFlag k' n' → F),
      Cov G N S A pv fv pb fb ∧ IsStableConnectedShape S ∧ hasRigidVertices A := fun N hN ho => by
    obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, hS', hP'⟩ := h3 F k n G x N hS hP hnv ho hN
    have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen ho).isCompact
    exact ⟨k', n', S, A, pv, fv, pb, fb, hC, (h2 N k' n' S A _ (covering_legs_eq_zero hC hn) (covering_edges_pos hC hk) hS' hP').1,
      covering_vertices_rigid_of_no_legs h2 h4 hp ho A (covering_legs_eq_zero hC hn) (covering_edges_pos hC hk) hS' hP'⟩
  refine ⟨⟨fun v w f h => and_mem_of_forall_memSubgroupProduct (hD w) fun N hN ho => ?_,
    fun e v f m hm h => or_mem_of_forall_memSubgroupProduct (hD v) (hD v) fun N hN ho => ?_, loop_element_not_mem_vertexGroup hP,
    fun j v f m hm h => and_mem_of_forall_memSubgroupProduct (hD v) fun N hN ho => ?_, flagGroups_malnormal_and_powInjective h1 hp hS⟩, fun b b1 b2 b3 v v' f f' => ?_, hnv⟩
  · obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, -, hL⟩ := lev N hN ho
    exact vertex_eq_of_covering_rigid hC hL h
  · obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, -, hL⟩ := lev N hN ho
    obtain ⟨b, ⟨hb, u1, hu1, z, hz, e1⟩, -⟩ := hC.2.2.2.1 (Sum.inl (e, true)) 1
    obtain ⟨w, ⟨rfl, u2, hu2, d, hd, rfl⟩, -⟩ := hC.2.1 v f
    obtain ⟨e', rfl, hb', ht⟩ := covering_flag_over_edge hC hb
    have hz' := hz
    rw [← hb] at hz'
    have k1 := conj_flag_pow_mem_covering_vertexGroup hC (u1 := ⟨u1, hu1⟩) (u2 := ⟨u2, hu2⟩) (m := m) hz' e1 hd (by rw [hb]; exact h)
    rcases hL.2.1 e' w _ m hm k1 with rfl | rfl
    · have := covering_flag_vertex_eq_and_mem hC hD hu1 hu2 hz' e1 hd
      rw [hb] at this
      exact Or.inl this
    · obtain ⟨c, hc, e2⟩ := covering_exists_flag_factor hC (Sum.inl (e', false)) hd u2
      have e3 : pv (S.vo e') = G.vo e := (hC.2.2.1 _).1.symm.trans (congrArg G.vx hb')
      have k2 : (G.t e)⁻¹ * z * G.t e ∈ G.D (pv (S.vo e')) := conj_mem_of_mem_procyclic (hD _) hz (by
        rw [eq_inv_of_mul_eq_one_right (hS.2.1 e), e3]
        convert inv_mem (G.hy (Sum.inl (e, false))) using 1
        · rfl
        · group)
      refine Or.inr ⟨e3, (G.t e)⁻¹ * (u2 * (A.t e' : F)⁻¹ * u1⁻¹) * (G.t e)⁻¹⁻¹,
        hN.conj_mem _ (mul_mem (mul_mem hu2 (inv_mem (A.t e').2)) (inv_mem hu1)) _, _, mul_mem (inv_mem k2) hc, ?_⟩
      have e4 : z = (u1 * fb (Sum.inl (e', true)))⁻¹ := eq_inv_of_mul_eq_one_right e1.symm
      rw [e2, eq_inv_mul_of_mul_eq ht, e4]
      group
  · obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, -, hL⟩ := lev N hN ho
    obtain ⟨b, ⟨hb, u1, hu1, z, hz, e1⟩, -⟩ := hC.2.2.2.1 (Sum.inr j) 1
    obtain ⟨w, ⟨rfl, u2, hu2, d, hd, rfl⟩, -⟩ := hC.2.1 v f
    obtain ⟨j', rfl⟩ := covering_flag_over_leg hC hb
    rw [← hb] at hz h ⊢
    obtain rfl := hL.2.2 j' w _ m hm (conj_flag_pow_mem_covering_vertexGroup hC (u1 := ⟨u1, hu1⟩) (u2 := ⟨u2, hu2⟩) hz e1 hd h)
    exact covering_flag_vertex_eq_and_mem hC hD hu1 hu2 hz e1 hd
  · obtain ⟨N, hN, ho, hb⟩ := exists_openNormal_invariant_of_locallyConstant₂ b b1
    obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, hOk, -⟩ := lev N hN ho
    rw [covering_invariant_function_const hC hOk b hb b2 b3 v f, covering_invariant_function_const hC hOk b hb b2 b3 v' f']

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
