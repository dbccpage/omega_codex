import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.LevelStabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Rigidity.Coverings

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.LevelTreeComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}

theorem st_nz (h1 : Con_Cut) (h2 : Cov_Cut) (h3 : Cpl_Cut p) (hp : p ≠ 2) (hn : n = 0) (hk : 0 < k)
    (hS : HasHyperbolicVertexGroups G x)
    (hP : PresAll G) (hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v) {N : Subgroup F} (ho : IsOpen (N : Set F))
    (hN : N.Normal) (s : F) :
    (∀ v : Fin (G.r + 1), cj s (G.D v) ⊓ N ≤ (G.D v ⊓ N) ⊔ Op p N → s ∈ G.D v ⊔ N) ∧
    ∀ e : Fin k, cj s (Cyc (G.c e)) ⊓ N ≤ (Cyc (G.c e) ⊓ N) ⊔ Op p N → s ∈ Cyc (G.c e) ⊔ N := by
  obtain ⟨F1, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_up p F N ho).1
  obtain ⟨k', n', S, A, pv, fv, pb, fb, hC, hS1, hP1⟩ := h2 F k n G x N hS hP hnv ho hN
  have hn' := covering_legs_eq_zero hC hn
  have hk' := covering_edges_pos hC hk
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  obtain ⟨g1, α1, β1, x1, A1, d, -, -, hG, hR, r1, r2, -⟩ := h3 h1 hp F N F1 q k' n' S A _ ho hq hn' hk' hS1 hP1
  refine ⟨fun v h => ?_, fun e h => ?_⟩
  · obtain ⟨w1, ⟨a1, u1, hu1, d1, hd1, e1⟩, -⟩ := c2 v s
    obtain ⟨w2, ⟨a2, u2, hu2, d2, hd2, e2⟩, -⟩ := c2 v 1
    have e3 : fv w2 = u2⁻¹ * d2⁻¹ := by rw [← mul_one u2⁻¹, e2]; group
    have hw : w1 = w2 := (hR.1 w1 w2 (q (⟨u1, hu1⟩⁻¹ * ⟨u2, hu2⟩)) fun a ha => by
      have ha' : a ∈ (A.D w1).map q := (r1 w1).1 ▸ ha
      obtain ⟨a0, h0, rfl⟩ := ha'
      have h4 := (c1 w1 a0).1 h0
      rw [a1] at h4
      obtain ⟨c, hc, e4⟩ := st_q hN hq (a := ⟨u1, hu1⟩ * a0 * ⟨u1, hu1⟩⁻¹) (h ⟨mem_cj_iff.2 (by
        have h5 := mul_mem (mul_mem (inv_mem hd1) h4) hd1
        rw [e1]
        simpa [mul_assoc] using h5), Subtype.property _⟩)
      change _ ∈ A1.D w2
      rw [(r1 w2).1]
      refine ⟨⟨u2, hu2⟩⁻¹ * c * ⟨u2, hu2⟩, (c1 w2 _).2 ?_, ?_⟩
      · rw [a2, e3]
        simpa [mul_assoc] using mul_mem (mul_mem hd2 hc) (inv_mem hd2)
      · simp only [map_mul, map_inv, e4]
        group).1
    rw [e1, hw, e3, ← mul_assoc, mul_assoc]
    exact mul_mem (Subgroup.mem_sup_right (mul_mem hu1 (inv_mem hu2)))
      (Subgroup.mem_sup_left (mul_mem (inv_mem hd2) hd1))
  · have sh : ∀ b : GraphFlag k' n', pb b = Sum.inl (e, true) → ∃ e' : Fin k', b = Sum.inl (e', true) := by
      rintro (⟨e', _ | _⟩ | j) hb
      · obtain ⟨e, -, a2, -⟩ := c5 e'
        exact absurd (a2.symm.trans hb) (by simp)
      · exact ⟨e', rfl⟩
      · obtain ⟨j', hj⟩ := c6 j
        exact absurd (hj.symm.trans hb) (by simp)
    obtain ⟨b1, ⟨a1, u1, hu1, z1, hz1, e1⟩, -⟩ := c4 (Sum.inl (e, true)) s
    obtain ⟨b2, ⟨a2, u2, hu2, z2, hz2, e2⟩, -⟩ := c4 (Sum.inl (e, true)) 1
    have e3 : fb b2 = u2⁻¹ * z2⁻¹ := by rw [← mul_one u2⁻¹, e2]; group
    have y1 := (c3 b1).2.2
    have y2 := (c3 b2).2.2
    rw [a1] at y1
    rw [a2] at y2
    have h4 := (mem_cyc_conj_iff_conj_mem_cyc _ _ _).1 ((procyclic_cuspElement_eq_inf ho (fb b1) (G.c e)).le (self_mem_procyclic _)).1
    obtain ⟨c, hc, e4⟩ := st_q hN hq (a := ⟨u1, hu1⟩ * A.y b1 * ⟨u1, hu1⟩⁻¹) (h ⟨mem_cj_iff.2 (by
      have h5 := mul_mem (mul_mem (inv_mem hz1) h4) hz1
      rw [e1, Subgroup.coe_mul, Subgroup.coe_mul, y1]
      simpa [mul_assoc, CuspidalGraphOfGroups.c] using h5), Subtype.property _⟩)
    have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen ho).isCompact
    have h6 : ⟨u2, hu2⟩⁻¹ * c * ⟨u2, hu2⟩ ∈ Cyc (A.y b2) := ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ N (N.isClosed_of_isOpen ho) (by
      rw [y2, procyclic_cuspElement_eq_inf ho]
      refine ⟨(mem_cyc_conj_iff_conj_mem_cyc _ _ _).2 ?_, Subtype.property _⟩
      rw [e3]
      simpa [mul_assoc] using mul_mem (mul_mem hz2 hc) (inv_mem hz2))
    have h7 := grp_map_mem q hq.1 (conj_mem_cyc_conj_of_mem₂ (d b2) h6)
    rw [← (r2 b2).2, show q (d b2 * (⟨u2, hu2⟩⁻¹ * c * ⟨u2, hu2⟩) * (d b2)⁻¹) =
      q (d b2 * ⟨u2, hu2⟩⁻¹ * ⟨u1, hu1⟩ * (d b1)⁻¹) * A1.y b1 * (q (d b2 * ⟨u2, hu2⟩⁻¹ * ⟨u1, hu1⟩ * (d b1)⁻¹))⁻¹ by
        simp only [(r2 b1).2, map_mul, map_inv, e4]; group] at h7
    obtain ⟨i1, rfl⟩ := sh b1 a1
    obtain ⟨i2, rfl⟩ := sh b2 a2
    have hw : i1 = i2 := by
      by_contra hne
      exact hG.2.1.2 i1 i2 hne ⟨_, le_antisymm ((maxCyc_conj_of_maxCyc _ (hG.2.1.1 i1).1).2 _ (grp_le_of_mem h7))
        (grp_le_of_mem h7)⟩
    rw [e1, hw, e3, ← mul_assoc, mul_assoc]
    exact mul_mem (Subgroup.mem_sup_right (mul_mem hu1 (inv_mem hu2)))
      (Subgroup.mem_sup_left (mul_mem (inv_mem hz2) hz1))

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
