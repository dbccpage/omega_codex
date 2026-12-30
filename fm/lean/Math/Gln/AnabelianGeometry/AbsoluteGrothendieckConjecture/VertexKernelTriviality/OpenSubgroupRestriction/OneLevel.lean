import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.OpenSubgroupRestriction.Subgroups

namespace AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {N0 : OpenSubgroup F} {T : SubgroupTreeData F} {g : ℕ}

theorem exists_up_eq_of_mem_vertices {N : Subgroup (N0 : Subgroup F)} (a : T.Ax1 p (nil F) g (up N0 N)) {X : Subgroup F}
    (h : X ∈ T.VertexSubgroups (up N0 N)) : ∃ Y : Subgroup (N0 : Subgroup F), up N0 Y = X :=
  exists_up_eq_of_le ((a.sub X (Or.inl h)).2.1.trans (up_le_openSubgroup N))
theorem exists_up_eq_of_mem_edges {N : Subgroup (N0 : Subgroup F)} (a : T.Ax1 p (nil F) g (up N0 N)) {X : Subgroup F}
    (h : X ∈ T.Ed (up N0 N)) : ∃ Y : Subgroup (N0 : Subgroup F), up N0 Y = X :=
  exists_up_eq_of_le ((a.sub X (Or.inr h)).2.1.trans (up_le_openSubgroup N))
omit [IsTopologicalGroup F] in
theorem mem_res_vertices_iff {N V : Subgroup (N0 : Subgroup F)} : V ∈ (res T N0).VertexSubgroups N ↔ up N0 V ∈ T.VertexSubgroups (up N0 N) := Iff.rfl
omit [IsTopologicalGroup F] in
theorem mem_res_edges_iff {N V : Subgroup (N0 : Subgroup F)} : V ∈ (res T N0).Ed N ↔ up N0 V ∈ T.Ed (up N0 N) := Iff.rfl
omit [IsTopologicalGroup F] in
theorem res_dg_eq_up {N V : Subgroup (N0 : Subgroup F)} : (res T N0).dg N V = T.dg (up N0 N) (up N0 V) := rfl
omit [IsTopologicalGroup F] in
theorem up_subgroupOf (X : Subgroup (N0 : Subgroup F)) : (up N0 X).subgroupOf N0 = X :=
  Subgroup.comap_map_eq_self_of_injective (N0 : Subgroup F).subtype_injective X

theorem rs0_ax1 {g0 : ℕ} (hg : 2 * g0 - 2 = (N0 : Subgroup F).index * (2 * g - 2)) {N : Subgroup (N0 : Subgroup F)}
    (a : T.Ax1 p (nil F) g (up N0 N)) : (res T N0).Ax1 p (nil (N0 : Subgroup F)) g0 N where
  eqV := fun h hh V hV => by rw [mem_res_vertices_iff, up_conj₂]; exact a.eqV h (coe_mem_normalizer_up_iff.2 hh) _ hV
  eqE := fun h hh V hV => by rw [mem_res_edges_iff, up_conj₂]; exact a.eqE h (coe_mem_normalizer_up_iff.2 hh) _ hV
  eqD := fun u hu V hV => by rw [res_dg_eq_up, res_dg_eq_up, up_conj₂]; exact a.eqD u (coe_mem_up_iff.2 hu) _ hV
  sub := fun X hX => by
    obtain ⟨h1, h2, h3⟩ := a.sub (up N0 X) hX
    rw [← up_op_eq_op_up] at h1
    rw [← up_inf_normalizer] at h3
    exact ⟨lt_of_le_of_ne (up_le_up_iff.1 h1.le) fun e => h1.ne (up_eq_up_iff.2 e), up_le_up_iff.1 h2, up_eq_up_iff.1 h3⟩
  two := fun C V1 V2 h W hW hl =>
    (a.two _ _ _ ((res_ends_iff_up T).1 h) _ hW (up_le_up_iff.2 hl)).imp up_eq_up_iff.1 up_eq_up_iff.1
  leg := fun j => j.elim0
  legK := fun j => j.elim0
  conn := fun b b1 b2 V1 h1 V2 h2 hb => by
    have := a.conn (fun X : Subgroup F => b (X.subgroupOf N0)) (fun V hV u hu h => by
      obtain ⟨Y, rfl⟩ := exists_up_eq_of_mem_vertices a hV
      obtain ⟨u, hu, rfl⟩ := hu
      rw [up_subgroupOf] at h
      have := b1 Y hV u hu h
      rwa [← up_subgroupOf (cj u Y), up_conj₂] at this) (fun C U1 U2 hE h => by
      obtain ⟨C, rfl⟩ := exists_up_eq_of_mem_edges a hE.1
      obtain ⟨U1, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.1
      obtain ⟨U2, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.2.1
      rw [up_subgroupOf] at h ⊢
      exact b2 C U1 U2 ((res_ends_iff_up T).2 hE) h) _ h1 _ h2 (by rwa [up_subgroupOf])
    rwa [up_subgroupOf] at this
  finE := by
    obtain ⟨S, h1, h2⟩ := a.finE
    refine ⟨(fun t : Subgroup F × Subgroup F × Subgroup F =>
      (t.1.subgroupOf N0, t.2.1.subgroupOf N0, t.2.2.subgroupOf N0)) '' S, h1.image _, fun C V1 V2 hE => ?_⟩
    obtain ⟨⟨C', U1, U2⟩, t1, t2, _, ⟨u, hu, rfl⟩, e1, e2, e3⟩ := h2 _ _ _ ((res_ends_iff_up T).1 hE)
    obtain ⟨C', rfl⟩ := exists_up_eq_of_mem_edges a t2.1
    obtain ⟨U1, rfl⟩ := exists_up_eq_of_mem_vertices a t2.2.1
    obtain ⟨U2, rfl⟩ := exists_up_eq_of_mem_vertices a t2.2.2.1
    refine ⟨_, ⟨_, t1, rfl⟩, ?_⟩
    simp only [up_subgroupOf]
    exact ⟨(res_ends_iff_up T).2 t2, u, hu, up_eq_up_iff.1 (e1.trans (up_conj₂ u _).symm), up_eq_up_iff.1 (e2.trans (up_conj₂ u _).symm),
      up_eq_up_iff.1 (e3.trans (up_conj₂ u _).symm)⟩
  finV := by
    obtain ⟨r, V, h1, h2, h3⟩ := a.finV
    choose Y hY using fun i : Fin r => exists_up_eq_of_mem_vertices a (h1 i)
    obtain rfl : V = fun i : Fin r => up N0 (Y i) := funext fun i => (hY i).symm
    refine ⟨r, Y, h1, fun W hW => by simpa only [exists_conj_up_iff] using h2 _ hW, ?_⟩
    rw [add_zero, hg, ← mul_assoc, ← index_up_eq_mul]
    exact h3
  pos := fun V hV => a.pos _ hV
  kp := fun V hV s hs => by
    obtain ⟨m, m1, m2⟩ := a.kp _ hV s ((kc_up_iff N0 _ _ _).2 hs)
    exact ⟨m, m1, coe_mem_up_iff.1 m2⟩
  kN := fun V hV s hs hk => coe_mem_up_iff.1 (by
    rw [up_op_eq_op_up]; exact a.kN _ hV s (coe_mem_up_iff.2 hs) ((kc_up_iff N0 _ _ _).2 hk))
  kcm := fun C V1 V2 hE s hs t ht => (kc_up_iff N0 _ _ _).1 (a.kcm _ _ _ ((res_ends_iff_up T).1 hE) s
    ⟨⟨coe_mem_normalizer_up_iff.2 hs.1.1, coe_mem_normalizer_up_iff.2 hs.1.2⟩, coe_mem_normalizer_up_iff.2 hs.2⟩ t ⟨⟨coe_mem_normalizer_up_iff.2 ht.1.1, coe_mem_normalizer_up_iff.2 ht.1.2⟩, coe_mem_normalizer_up_iff.2 ht.2⟩)

omit [IsTopologicalGroup F] in
theorem move_of_move_up {N1 C U U' : Subgroup (N0 : Subgroup F)} {h : (N0 : Subgroup F)}
    (m : MovesTripleAs (up N0 N1) (h : F) (up N0 C) (up N0 U) (up N0 U')) : MovesTripleAs N1 h C U U' := by
  obtain ⟨_, ⟨u, hu, rfl⟩, e1, e2, e3⟩ := m
  refine ⟨u, hu, up_eq_up_iff.1 ?_, up_eq_up_iff.1 ?_, up_eq_up_iff.1 ?_⟩ <;> rw [up_conj₂, up_conj₂] <;> assumption
theorem res_path_subgroupOf {N2 N1 : Subgroup (N0 : Subgroup F)} (a : T.Ax1 p (nil F) g (up N0 N2)) {A : F → Prop}
    {A' : ↥(N0 : Subgroup F) → Prop} (hA : ∀ h : (N0 : Subgroup F), A' h → A h) {U U' : Subgroup F}
    (h : T.Path (up N0 N2) (up N0 N1) A U U') : (res T N0).Path N2 N1 A' (U.subgroupOf N0) (U'.subgroupOf N0) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    obtain ⟨C, hE, hm⟩ := e
    obtain ⟨C, rfl⟩ := exists_up_eq_of_mem_edges a hE.1
    obtain ⟨U1, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.1
    obtain ⟨U2, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.2.1
    rw [up_subgroupOf] at ih ⊢
    exact ih.tail ⟨C, (res_ends_iff_up T).2 hE, fun h hh => move_of_move_up (hm h (hA h hh))⟩

end
end AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
