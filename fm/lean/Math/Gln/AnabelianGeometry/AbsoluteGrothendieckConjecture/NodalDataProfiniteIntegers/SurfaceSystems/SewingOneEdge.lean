import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.SystemsOnGraph

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (rel)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape)
variable {G : Type} [Group G] {k n : ℕ} {S : NodalGraphShape k n} {τ : graphSystem₂ S G} {A : Finset (Fin (S.r + 1))} {B : Finset (Fin k)}

theorem flag_ne_of_not_mem_of_mem {e e' : Fin k} (he : e ∉ B) (h : e' ∈ B) (d d' : Bool) :
    (Sum.inl (e, d) : GraphFlag k n) ≠ Sum.inl (e', d') := fun h1 => by
  cases h1
  exact he h

theorem exists_perm_cons_of_nodup {ι : Type} {l : List ι} (h : l.Nodup) {a : ι} (ha : a ∈ l) :
    ∃ l' : List ι, l.Perm (a :: l') ∧ l'.Nodup ∧ ∀ b : ι, b ∈ l' ↔ b ≠ a ∧ b ∈ l := by
  classical
  exact ⟨l.erase a, List.perm_cons_erase ha, h.erase _, fun _ => h.mem_erase_iff⟩

theorem isSewnAlong_insert_inner_edge (h : graphSystemRelations τ) (hI : isSewnAlong τ A B) {e : Fin k} (he : e ∉ B) (ho : S.vo e ∈ A) (ht : S.vt e ∈ A) :
    isSewnAlong τ A (insert e B) := by
  obtain ⟨r, H, g, l, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  have m1 : Sum.inl (e, false) ∈ l := (h7 _).2 ⟨ho, fun e' h' d => flag_ne_of_not_mem_of_mem he h' _ _⟩
  obtain ⟨l1, p1, n1, q1⟩ := exists_perm_cons_of_nodup h6 m1
  have m2 : Sum.inl (e, true) ∈ l1 := (q1 _).2 ⟨by simp, (h7 _).2 ⟨ht, fun e' h' d => flag_ne_of_not_mem_of_mem he h' _ _⟩⟩
  obtain ⟨l2, p2, n2, q2⟩ := exists_perm_cons_of_nodup n1 m2
  have p := p1.trans (p2.cons _)
  have h9 := isSurfaceSystem_perm h8 (p.map _)
  rw [List.map_cons, List.map_cons, conjFlagElement_edge_relation h] at h9
  refine ⟨r, _, _, _, h1, h2, fun e' h' => ?_, fun v hv => containsVertexElements_mono (h4 v hv) le_sup_left rfl, ?_,
    n2, fun b => ?_, isSurfaceSystem_add_handle h9⟩
  · rcases Finset.mem_insert.1 h' with rfl | h'
    · exact ⟨ho, ht, Subgroup.mem_sup_right (Subgroup.mem_zpowers _)⟩
    · exact ⟨(h3 e' h').1, (h3 e' h').2.1, Subgroup.mem_sup_left (h3 e' h').2.2⟩
  · rw [Finset.card_insert_of_notMem he]; omega
  · rw [q2, q1, h7, Finset.forall_mem_insert, Bool.forall_bool]
    tauto

theorem isSewnAlong_insert_vertex (h : graphSystemRelations τ) (hI : isSewnAlong τ A B) {e : Fin k} (he : e ∉ B) (d : Bool)
    (ho : S.vx (Sum.inl (e, d)) ∈ A) (ht : S.vx (Sum.inl (e, !d)) ∉ A) :
    isSewnAlong τ (insert (S.vx (Sum.inl (e, !d))) A) (insert e B) := by
  obtain ⟨r, H, g, l, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  have hne : S.vx (Sum.inl (e, d)) ≠ S.vx (Sum.inl (e, !d)) := fun e1 => ht (e1 ▸ ho)
  obtain ⟨r', hr, hr1⟩ : ∃ r' : Fin (S.r + 1) → G, (∀ v ∈ A, r' v = r v) ∧ conjEdgeElement τ r' e = 1 := by
    cases d
    · refine ⟨Function.update r (S.vt e) (r (S.vo e) * (τ.s e)⁻¹), fun v hv => Function.update_of_ne
        (fun e1 : v = S.vt e => ht (show S.vt e ∈ A from e1 ▸ hv)) _ _, ?_⟩
      rw [conjEdgeElement, Function.update_self, Function.update_of_ne (show S.vo e ≠ S.vt e from hne)]; group
    · refine ⟨Function.update r (S.vo e) (r (S.vt e) * τ.s e), fun v hv => Function.update_of_ne
        (fun e1 : v = S.vo e => ht (show S.vo e ∈ A from e1 ▸ hv)) _ _, ?_⟩
      rw [conjEdgeElement, Function.update_self, Function.update_of_ne (show S.vt e ≠ S.vo e from hne)]; group
  have hz : conjFlagElement τ r' (Sum.inl (e, !d)) = (conjFlagElement τ r' (Sum.inl (e, d)))⁻¹ := by
    have := conjFlagElement_edge_relation h r' e
    rw [hr1] at this
    cases d <;> simp [this]
  obtain ⟨H', l', k1, k2, k3, k4⟩ := exists_vertex_isSurfaceSystem h r' (S.vx (Sum.inl (e, !d)))
  have m1 : Sum.inl (e, d) ∈ l := (h7 _).2 ⟨ho, fun e' h' d => flag_ne_of_not_mem_of_mem he h' _ _⟩
  have m2 : Sum.inl (e, !d) ∈ l' := (k2 _).2 rfl
  have e1 : l.map (conjFlagElement τ r) = l.map (conjFlagElement τ r') := List.map_congr_left fun b hb => by
    unfold conjFlagElement
    rw [hr _ ((h7 b).1 hb).1]
  rw [e1] at h8
  obtain ⟨l1, p1, n1, q1⟩ := exists_perm_cons_of_nodup h6 m1
  obtain ⟨l2, p2, n2, q2⟩ := exists_perm_cons_of_nodup k1 m2
  have h9 := isSurfaceSystem_perm h8 (p1.map _)
  have k9 := isSurfaceSystem_perm k4 (p2.map _)
  rw [List.map_cons] at h9 k9
  rw [hz] at k9
  have k5 := surfaceSystem_sew_sup h9 k9
  rw [← List.map_append] at k5
  refine ⟨r', _, _, _, (hr 0 h2).trans h1, Finset.mem_insert_of_mem h2, fun e' h' => ?_, fun v hv => ?_, ?_,
    ?_, fun b => ?_, k5⟩
  · rcases Finset.mem_insert.1 h' with rfl | h'
    · refine ⟨?_, ?_, hr1 ▸ Subgroup.one_mem _⟩ <;> cases d <;>
        first | exact Finset.mem_insert_of_mem ho | exact Finset.mem_insert_self _ _
    · obtain ⟨a1, a2, a3⟩ := h3 e' h'
      refine ⟨Finset.mem_insert_of_mem a1, Finset.mem_insert_of_mem a2, Subgroup.mem_sup_left ?_⟩
      unfold conjEdgeElement at a3 ⊢
      rwa [hr _ a1, hr _ a2]
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · exact containsVertexElements_mono k3 le_sup_right rfl
    · exact containsVertexElements_mono (h4 v hv) le_sup_left (hr v hv)
  · rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem ht, Finset.sum_insert ht]; omega
  · refine n1.append n2 fun b b1 b2 => ht ?_
    rw [← (k2 b).1 ((q2 b).1 b2).2]
    exact ((h7 b).1 ((q1 b).1 b1).2).1
  · rw [List.mem_append, q1, q2, h7, k2, Finset.forall_mem_insert, Finset.mem_insert]
    have a1 : (∀ d' : Bool, b ≠ Sum.inl (e, d')) ↔ b ≠ Sum.inl (e, d) ∧ b ≠ Sum.inl (e, !d) := by
      rw [Bool.forall_bool]; cases d <;> simp [and_comm]
    rw [a1]
    constructor
    · rintro (⟨b1, b2, b3⟩ | ⟨b1, b2⟩)
      · exact ⟨.inr b2, ⟨b1, fun e2 => ht (e2 ▸ b2)⟩, b3⟩
      · refine ⟨.inl b2, ⟨fun e2 => hne (e2 ▸ b2), b1⟩, fun e' h' d' e2 => ht ?_⟩
        rw [← b2, e2]
        cases d'
        exacts [(h3 e' h').1, (h3 e' h').2.1]
    · rintro ⟨b1 | b1, ⟨b2, b3⟩, b4⟩
      exacts [.inr ⟨b3, b1⟩, .inl ⟨b2, b1, b4⟩]

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
