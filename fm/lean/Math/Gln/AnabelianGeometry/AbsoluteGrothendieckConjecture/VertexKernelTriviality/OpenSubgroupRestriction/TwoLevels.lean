import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.OpenSubgroupRestriction.OneLevel

namespace AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {N0 : OpenSubgroup F} {T : SubgroupTreeData F} {g : ℕ}

theorem rs0_ax2 {N2 N1 : Subgroup (N0 : Subgroup F)} (a : T.Ax1 p (nil F) g (up N0 N2))
    (b : T.Ax2 p (nil F) (up N0 N2) (up N0 N1)) : (res T N0).Ax2 p (nil (N0 : Subgroup F)) N2 N1 where
  ex := fun V hV => by
    obtain ⟨V', h1, h2⟩ := b.ex _ hV
    obtain ⟨V', rfl⟩ := exists_up_eq_of_mem_vertices a h1
    exact ⟨V', h1, up_eq_up_iff.1 (by rwa [up_im_eq_im_up])⟩
  orb := fun V' h1 V'' h2 h3 h4 => by
    rw [mem_res_vertices_iff, up_im_eq_im_up] at h3
    have := b.orb _ h1 _ h2 h3 (by rw [← up_im_eq_im_up, ← up_im_eq_im_up, h4])
    rwa [← up_op_eq_op_up, exists_conj_up_iff] at this
  kernel_descends := fun V' h1 h3 s hs hk => by
    rw [mem_res_vertices_iff, up_im_eq_im_up] at h3
    rw [← kc_up_iff, up_im_eq_im_up]
    exact b.kernel_descends _ h1 h3 s (coe_mem_normalizer_up_iff.2 hs) ((kc_up_iff N0 _ _ _).2 hk)
  kernel_lifts := fun V' h1 h3 s hs hk => by
    rw [mem_res_vertices_iff, up_im_eq_im_up] at h3
    rw [← kc_up_iff, up_im_eq_im_up] at hk
    obtain ⟨_, ⟨o, ho, rfl⟩, h⟩ := b.kernel_lifts _ h1 h3 s (coe_mem_normalizer_up_iff.2 hs) hk
    exact ⟨o, ho, (kc_up_iff N0 _ _ _).1 h⟩
  un := fun H => by
    obtain ⟨u1, u2⟩ := b.un fun V' h1 h3 s hs hk => by
      obtain ⟨V', rfl⟩ := exists_up_eq_of_mem_vertices a h1
      obtain ⟨s, hs, rfl⟩ := hs
      exact coe_mem_up_iff.2 (H V' h1 (by rwa [mem_res_vertices_iff, up_im_eq_im_up]) s hs ((kc_up_iff N0 _ _ _).1 hk))
    refine ⟨fun V' h1 => ?_, fun C U U' hE => ?_⟩
    · obtain ⟨q, s, hs⟩ := u1 _ h1
      rw [mem_res_vertices_iff, res_dg_eq_up, up_im_eq_im_up]
      have hs0 : ∀ i, s i ∈ (N0 : Subgroup F) := fun i =>
        (sup_le (inf_le_left.trans (up_le_openSubgroup N1)) (up_le_openSubgroup N2) : (up N0 N1 ⊓ SubgroupNormaliser (up N0 V')) ⊔ up N0 N2 ≤ N0)
          (hs ▸ Subgroup.mem_sup_left (Subgroup.subset_closure ⟨i, rfl⟩))
      refine ⟨q, fun i => ⟨s i, hs0 i⟩, up_eq_up_iff.1 ?_⟩
      unfold up
      rw [Subgroup.map_sup, Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp]
      exact hs.trans (congrArg (· ⊔ up N0 N2) (up_inf_normalizer N1 V').symm)
    · obtain ⟨q1, q2⟩ := u2 _ _ _ ((res_ends_iff_up T).1 hE)
      refine ⟨(res_ends_iff_up T).2 (by rwa [up_im_eq_im_up, up_im_eq_im_up, up_im_eq_im_up]), fun h hh e1 e2 => move_of_move_up (q2 h
        ⟨coe_mem_normalizer_up_iff.2 hh.1, coe_mem_normalizer_up_iff.2 hh.2⟩ ?_ ?_)⟩
      · rw [← up_im_eq_im_up, ← up_conj₂, e1]
      · rw [← up_im_eq_im_up, ← up_conj₂, e2]
  chE := fun C V1 V2 hE => by
    obtain ⟨⟨C', U, U', h1, h2, h3⟩, A, hA, A', hA', e1, e2, hp⟩ := b.chE _ _ _ ((res_ends_iff_up T).1 hE)
    obtain ⟨C', rfl⟩ := exists_up_eq_of_mem_edges a h1.1
    obtain ⟨U, rfl⟩ := exists_up_eq_of_mem_vertices a h1.2.1
    obtain ⟨U', rfl⟩ := exists_up_eq_of_mem_vertices a h1.2.2.1
    obtain ⟨A, rfl⟩ := exists_up_eq_of_mem_vertices a hA
    obtain ⟨A', rfl⟩ := exists_up_eq_of_mem_vertices a hA'
    rw [← up_im_eq_im_up, up_eq_up_iff] at h2 h3 e1 e2
    refine ⟨⟨C', U, U', (res_ends_iff_up T).2 h1, h2, h3⟩, A, hA, A', hA', e1, e2, ?_⟩
    have := res_path_subgroupOf a (A' := fun h : (N0 : Subgroup F) => h ∈ SubgroupNormaliser N2 ⊓ SubgroupNormaliser N1 ∧ cj h C = C ∧ cj h V1 = V1)
      (fun h hh => ⟨⟨coe_mem_normalizer_up_iff.2 hh.1.1, coe_mem_normalizer_up_iff.2 hh.1.2⟩, by rw [← up_conj₂, hh.2.1], by rw [← up_conj₂, hh.2.2]⟩) hp
    rwa [up_subgroupOf, up_subgroupOf] at this
  chL := fun j => j.elim0

theorem invertsEdge_res_iff {N2 N1 C : Subgroup (N0 : Subgroup F)} (a : T.Ax1 p (nil F) g (up N0 N2)) :
    InvertsEdge (res T N0) N1 N2 C ↔ InvertsEdge T (up N0 N1) (up N0 N2) (up N0 C) := by
  constructor
  · rintro ⟨s, hs, V1, V2, hE, e1, e2⟩
    exact ⟨s, coe_mem_up_iff.2 hs, _, _, (res_ends_iff_up T).1 hE, by rw [← up_conj₂, e1], by rw [← up_conj₂, e2]⟩
  · rintro ⟨_, ⟨s, hs, rfl⟩, V1, V2, hE, e1, e2⟩
    obtain ⟨V1, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.1
    obtain ⟨V2, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.2.1
    exact ⟨s, hs, V1, V2, (res_ends_iff_up T).2 hE, up_eq_up_iff.1 ((up_conj₂ _ _).trans e1), up_eq_up_iff.1 ((up_conj₂ _ _).trans e2)⟩
theorem im_eq_op_iff_up {N X : Subgroup (N0 : Subgroup F)} :
    Im p N X = LevelTreeComparison.Op p N ↔ Im p (up N0 N) (up N0 X) = LevelTreeComparison.Op p (up N0 N) := by
  rw [← up_im_eq_im_up, ← up_op_eq_op_up, up_eq_up_iff]
theorem al_res_iff_up {N2 N1 V : Subgroup (N0 : Subgroup F)} (a : T.Ax1 p (nil F) g (up N0 N2)) :
    HasNontrivialEdgeStabiliser p (res T N0) N1 N2 V ↔ HasNontrivialEdgeStabiliser p T (up N0 N1) (up N0 N2) (up N0 V) := by
  refine and_congr Iff.rfl ⟨fun ⟨X, h1, h2, h3⟩ => ⟨_, h1, up_le_up_iff.2 h2, fun e => h3 (im_eq_op_iff_up.2 e)⟩, ?_⟩
  rintro ⟨X, h1, h2, h3⟩
  obtain ⟨X, rfl⟩ := exists_up_eq_of_mem_edges a h1
  exact ⟨X, h1, up_le_up_iff.1 h2, fun e => h3 (im_eq_op_iff_up.1 e)⟩
omit [IsTopologicalGroup F] in
theorem representatives_up {S : Set (Subgroup F)} (hS : ∀ X ∈ S, ∃ Y : Subgroup (N0 : Subgroup F), up N0 Y = X)
    {A : Subgroup (N0 : Subgroup F)} {m : ℕ} {r : Fin m → Subgroup (N0 : Subgroup F)}
    (h : IsConjugacyRepresentatives {V : Subgroup (N0 : Subgroup F) | up N0 V ∈ S} A r) : IsConjugacyRepresentatives S (up N0 A) fun i : Fin m => up N0 (r i) := by
  refine ⟨h.1, fun W hW => ?_⟩
  obtain ⟨W, rfl⟩ := hS W hW
  simpa only [exists_conj_up_iff] using h.2 W hW

theorem subgroupGraphTransition_res {g0 : ℕ} (hg : 2 * g0 - 2 = (N0 : Subgroup F).index * (2 * g - 2))
    {N2 N1 : Subgroup (N0 : Subgroup F)} (a : T.Ax1 p (nil F) g (up N0 N2))
    (b : SubgroupGraphTransition p T g (up N0 N2) (up N0 N1)) : SubgroupGraphTransition p (res T N0) g0 N2 N1 where
  tri := fun V hV => by
    rw [mem_res_vertices_iff, mem_res_edges_iff, im_eq_op_iff_up, up_im_eq_im_up]
    exact b.tri _ hV
  dead := fun C h => im_eq_op_iff_up.2 (b.dead _ ((invertsEdge_res_iff a).1 h))
  fix := fun X hX V hV hl hn s hs => coe_mem_normalizer_up_iff.1 (b.fix _ hX _ hV (up_le_up_iff.2 hl) (fun h => hn ((invertsEdge_res_iff a).2 h))
    ⟨coe_mem_up_iff.2 hs.1, coe_mem_normalizer_up_iff.2 hs.2⟩)
  image_eq_of_trivial_edge_stabilisers := fun V hV hn => im_eq_op_iff_up.2 (b.image_eq_of_trivial_edge_stabilisers _ hV fun h => hn ((al_res_iff_up a).2 h))
  con := fun f b1 b2 V1 V2 h1 h2 => by
    have := b.con (fun X : Subgroup F => f (X.subgroupOf N0)) (fun V hV u hu => by
      obtain ⟨Y, rfl⟩ := exists_up_eq_of_mem_vertices a hV
      obtain ⟨u, hu, rfl⟩ := hu
      have := b1 Y hV u hu
      rw [← up_subgroupOf (cj u Y), up_conj₂] at this
      rw [up_subgroupOf]
      exact this) (fun C U1 U2 hE h => by
      obtain ⟨C, rfl⟩ := exists_up_eq_of_mem_edges a hE.1
      obtain ⟨U1, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.1
      obtain ⟨U2, rfl⟩ := exists_up_eq_of_mem_vertices a hE.2.2.1
      rw [up_subgroupOf, up_subgroupOf]
      exact b2 C U1 U2 ((res_ends_iff_up T).2 hE) fun e => h (im_eq_op_iff_up.1 e)) _ _ ((al_res_iff_up a).1 h1) ((al_res_iff_up a).1 h2)
    rwa [up_subgroupOf, up_subgroupOf] at this
  mid := fun V hV hI => by
    rw [mem_res_edges_iff, up_im_eq_im_up] at hI
    obtain ⟨X1, X2, h⟩ := b.mid _ hV hI
    refine ⟨X1.subgroupOf N0, X2.subgroupOf N0, fun Y hY hl hn => ?_⟩
    obtain ⟨_, ⟨⟨o, ho, rfl⟩, ho2⟩, e⟩ := h _ hY (up_le_up_iff.2 hl) fun e => hn (im_eq_op_iff_up.2 e)
    have key : ∀ X : Subgroup F, up N0 Y = cj (o : F) X → Y = cj o (X.subgroupOf N0) := fun X e => by
      have : X = up N0 (cj o⁻¹ Y) := by
        rw [up_conj₂, e]
        exact (cj_inv_cj_eq_self _ _).symm
      rw [this, up_subgroupOf, ← cj_mul_eq_cj_cj, mul_inv_cancel, cj_one_eq_self]
    exact ⟨o, ⟨ho, coe_mem_normalizer_up_iff.1 ho2⟩, e.imp (key _) (key _)⟩
  cnt := fun m k V C r1 r2 => by
    have := b.cnt m k _ _ (representatives_up (fun X => exists_up_eq_of_mem_vertices a) r1) (representatives_up (fun X => exists_up_eq_of_mem_edges a) r2)
    refine Eq.trans (congrArg Finset.card ?_) (this.trans (congrArg Finset.card ?_)) <;> ext i <;>
      simp only [Finset.mem_filter, invertsEdge_res_iff a, al_res_iff_up a, im_eq_op_iff_up (N := N1)]
  eqa := fun m k V C h r1 r2 r3 => by
    have := b.eqa m k _ _ h (representatives_up (fun X => exists_up_eq_of_mem_vertices a) r1) (representatives_up (fun X => exists_up_eq_of_mem_edges a) r2) fun i => by
      rw [← up_op_eq_op_up, ← up_inf_normalizer, rank_up_iff]
      exact r3 i
    rw [hg, ← mul_assoc, ← index_up_eq_mul]
    refine this.trans (congrArg (_ + Finset.card ·) ?_)
    ext i
    simp only [Finset.mem_filter, invertsEdge_res_iff a]

end
end AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
