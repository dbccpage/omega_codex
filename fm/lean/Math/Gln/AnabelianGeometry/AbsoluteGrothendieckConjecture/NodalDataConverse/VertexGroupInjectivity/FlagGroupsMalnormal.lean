import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.FixedEdges

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem mem_cyclicClosure_of_conj_mem (s : F) {a b : F} (h : s * a * s⁻¹ ∈ Cyc (s * b * s⁻¹)) : a ∈ Cyc b := by
  have := pt_conj_mem s⁻¹ h
  rwa [show s⁻¹ * (s * a * s⁻¹) * s⁻¹⁻¹ = a by group, show s⁻¹ * (s * b * s⁻¹) * s⁻¹⁻¹ = b by group] at this

theorem flagGroup_malnormal_at_vertex (hp : p ≠ 2) (hP : ProP p F) (hS : G.Str p x) (v : Fin (G.r + 1)) (b b' : {b : GraphFlag k n // G.vx b = v}) :
    G.y b.1 ≠ 1 ∧ ∀ h ∈ G.D v, ∀ d : F, d ≠ 1 → d ∈ Cyc (G.y b.1) → h * d * h⁻¹ ∈ Cyc (G.y b'.1) →
      b = b' ∧ h ∈ Cyc (G.y b.1) := by
  obtain ⟨hcl, hM, hz⟩ := hS.1 v
  choose δ hδ hz using hz
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 hcl.isCompact
  obtain ⟨c1, -, c3⟩ := cuspDifferenceLowersWeight_holds₂ p hp (G.D v) _ _ _ _ _ (ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP _) hM
  have hm : ∀ j, Cyc (G.z v j : F) = (Cyc (G.z v j)).map (G.D v).subtype := fun j =>
    grp_cyc_map (G.D v).subtype continuous_subtype_val _
  obtain ⟨j, rfl⟩ := (G.ev v).surjective b
  obtain ⟨j', rfl⟩ := (G.ev v).surjective b'
  refine ⟨fun h0 => (c1 j).1 (Subtype.ext ?_), fun h hh d hd h1 h2 => ?_⟩
  · have h1 := grp_self (G.z v j : F)
    rw [hz, h0, mul_one, mul_inv_cancel] at h1
    have h2 : Cyc (1 : F) ≤ ⊥ :=
      Subgroup.topologicalClosure_minimal _ (by simp) (by simpa using isClosed_singleton)
    exact h2 h1
  · have h3 := pt_conj_mem (δ j) h1
    have h4 := pt_conj_mem (δ j') h2
    rw [← hz, hm] at h3 h4
    obtain ⟨d1, e1, e2⟩ := h3
    obtain ⟨d2, e3, e4⟩ := h4
    let s : G.D v := ⟨δ j' * h * (δ j)⁻¹, mul_mem (mul_mem (hδ _) hh) (inv_mem (hδ _))⟩
    have e5 : s * d1 * s⁻¹ = d2 := Subtype.ext (by
      show δ j' * h * (δ j)⁻¹ * (G.D v).subtype d1 * (δ j' * h * (δ j)⁻¹)⁻¹ = (G.D v).subtype d2
      rw [e2, e4]
      group)
    obtain ⟨rfl, e6⟩ := c3 j j' s d1 (fun h0 => hd (by
      rw [h0, map_one] at e2
      exact conj_eq_one_iff.1 e2.symm)) e1 (e5 ▸ e3)
    refine ⟨rfl, mem_cyclicClosure_of_conj_mem (δ j) ?_⟩
    rw [← hz, hm]
    exact ⟨s, e6, rfl⟩

theorem flagGroup_malnormal (hp : p ≠ 2) (hP : ProP p F) (hS : G.Str p x) (b b' : GraphFlag k n) (hv : G.vx b' = G.vx b) (h d : F)
    (hh : h ∈ G.D (G.vx b)) (hd : d ≠ 1) (h1 : d ∈ Cyc (G.y b)) (h2 : h * d * h⁻¹ ∈ Cyc (G.y b')) :
    b = b' ∧ h ∈ Cyc (G.y b) := by
  obtain ⟨e1, e2⟩ := (flagGroup_malnormal_at_vertex hp hP hS _ ⟨b, rfl⟩ ⟨b', hv⟩).2 h hh d hd h1 h2
  exact ⟨congrArg Subtype.val e1, e2⟩

def edgeEndTransporter (G : CuspidalGraphOfGroups F k n) (e : Fin k) (s : Bool) : F := if s then 1 else G.t e

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem mem_edge_procyclic_iff_conj_mem_flag_procyclic (hS : G.Str p x) (e : Fin k) (s : Bool) (u : F) :
    u ∈ Cyc (G.c e) ↔ (edgeEndTransporter G e s)⁻¹ * u * edgeEndTransporter G e s ∈ Cyc (G.y (Sum.inl (e, s))) := by
  cases s
  · have h0 := hS.2.1 e
    have h1 : G.c e = G.t e * (G.y (Sum.inl (e, false)))⁻¹ * (G.t e)⁻¹ := by
      rw [CuspidalGraphOfGroups.c, eq_inv_of_mul_eq_one_right h0]
      group
    have h2 : Cyc (G.y (Sum.inl (e, false)))⁻¹ = Cyc (G.y (Sum.inl (e, false))) := by
      simp only [Cyc, Subgroup.zpowers_inv]
    rw [h1, ← h2]
    simp only [edgeEndTransporter, Bool.false_eq_true, if_false]
    refine ⟨fun h => mem_cyclicClosure_of_conj_mem (G.t e) (by convert h using 1; group), fun h => ?_⟩
    convert pt_conj_mem (G.t e) h using 1
    group
  · simp [edgeEndTransporter, CuspidalGraphOfGroups.c]

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
