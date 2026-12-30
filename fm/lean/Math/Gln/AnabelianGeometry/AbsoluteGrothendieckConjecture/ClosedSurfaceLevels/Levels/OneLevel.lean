import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.SingleLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.OpenImage

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]
  {g n : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} {N N2 : Subgroup π.ker}
variable {L : Lv x N}

theorem exists_level_aut_of_normalizer (h0 : QuotientGenusAndHomologyAction p) (hp : p ≠ 2) (H : IsClosedSurfaceWeightExtension p π α β x) (h : LIs π L) {s : π.ker}
    (hs : s ∈ nz N) : ∃ κ : L.F1 ≃* L.F1, PreservesGraphGenerators L.G κ ∧ (∀ D : Subgroup L.F1, L.pre (D.map κ.toMonoidHom) = cj s (L.pre D)) ∧
      ∀ u : N, L.q ⟨s * u * s⁻¹, conj_mem_of_mem_normaliser₂ hs u.2⟩ = κ (L.q u) := by
  obtain ⟨κ, k⟩ := exists_mulEquiv_lift_conjNormal (e := (s : E)) h.1 h.2.1 h.2.1 (by rw [cE_coe_eq_cj, mem_normaliser_iff_conj_eq.1 hs])
  refine ⟨κ, ⟨k.2.1, fun b => ?_⟩, fun D => by rw [k.pre, cE_coe_eq_cj], fun u => k.2.2 u _ rfl⟩
  obtain ⟨b', f, a1, a2, a3⟩ := flag_generator_image_padicPow h0 hp H h k (actsOnSecondHomologyBy_one_of_inner (s := s) fun _ => rfl) b
  exact ⟨b', f, a1, a2, eq_of_padicPower_one a3⟩

variable (p) in
theorem oneCuspOpenSubgroup_of_levelTrees₂ (h0 : QuotientGenusAndHomologyAction p) (hL : LevelTrees p) : OneCaseStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N _ hN
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  obtain ⟨-, ⟨L, h⟩, hu, -⟩ := hL hp Γ E π g n α β x H N hN
  obtain ⟨-, e1, e2, e3⟩ := hu L h
  have K := isGoodRigidPresentation_of_level hp h
  have hs := h.2.1.2.1
  have hb := levelPreimage_bot L h.2.1
  have inj : ∀ {A B : Subgroup L.F1}, L.pre A = L.pre B ↔ A = B := levelPreimage_inj L hs
  have le : ∀ {A B : Subgroup L.F1}, L.pre A ≤ L.pre B ↔ A ≤ B := levelPreimage_le_iff L hs
  have nb : ∀ {A B : Subgroup L.F1}, L.pre A ⊓ L.pre B ≠ Op p N → A ⊓ B ≠ ⊥ := fun h1 h2 => h1 (by
    rw [← levelPreimage_inf, h2, hb])
  rw [LevelFlags₂, ← e1, ← e2, ← e3]
  refine ⟨fun X hX => ?_, fun V hV => ?_, Set.disjoint_left.2 fun X a b => ?_, fun X hX Y hY hne => ?_,
    fun C hC => ?_, fun C hC => ?_, fun c => (c.cast H.2.2.2.1).elim0, ?_, fun X hX => ?_, ⟨L.k, fun e => L.pre (Cyc (L.G.c e)), fun e =>
      ⟨e, 1, by rw [cj_one_left]⟩, ?_⟩, fun U b hU hUN b1 b2 V1 hV1 V2 hV2 => ?_,
    fun s C V1 V2 a1 a2 a3 a4 a5 a6 a7 a8 a9 c hc => ?_, fun s X V a1 a2 a3 a4 a5 a6 c hc => ?_,
    L.G.r, fun v => L.pre (L.G.D v), fun v => 2 * L.G.gv v + L.G.nv v - 2, fun v => ?_, ?_, ?_⟩
  · obtain ⟨Y, ⟨y1, y2, y3⟩, rfl⟩ : ∃ Y : Subgroup L.F1, (IsClosed (Y : Set L.F1) ∧ Y ≠ ⊥ ∧ nz Y = Y) ∧ L.pre Y = X :=
      hX.elim (fun a => (mem_vt_iff_exists_pre.1 a).imp fun _ b => ⟨vertexGroup_isClosed_ne_bot_normalizer_eq K b.1, b.2⟩)
        fun a => (mem_edges_union_cusps_iff.1 a).imp fun _ b => ⟨flag_isClosed_ne_bot_normalizer_eq K b.1, b.2⟩
    exact ⟨pre_closed L (N.isClosed_of_isOpen hN) h.2.1.1 y1, lt_of_le_of_ne (proPResidual_le_levelPreimage L h.2.1 _)
      fun a => y2 (inj.1 (a.symm.trans hb.symm)), pre_leN L _, by rw [← pre_nz L hs, y3]⟩
  · replace hV := mem_vt_iff_exists_pre.1 hV; obtain ⟨V, hV, rfl⟩ := hV
    refine ⟨fun a => ?_, fun W hW hl => ?_⟩
    · obtain ⟨Y, hY, a⟩ := mem_edges_union_cusps_iff.1 a
      obtain ⟨z, -, rfl⟩ := exists_maximal_procyclic_of_flag K hY
      exact vertexGroup_not_le_procyclic K hV z (inj.1 a).ge
    · replace hW := mem_vt_iff_exists_pre.1 hW; obtain ⟨W, hW, rfl⟩ := hW
      rw [vertexGroup_eq_of_le K hV hW (le.1 hl)]
  · obtain ⟨Y, hY, rfl⟩ := mem_ed_iff_exists_pre.1 a
    obtain ⟨Z, hZ, b⟩ := mem_cu_iff_exists_pre.1 b
    exact edgeGroup_not_mem_cuspGroups K hY (inj.1 b ▸ hZ)
  · replace hX := mem_edges_union_cusps_iff.1 hX; obtain ⟨X, hX, rfl⟩ := hX
    replace hY := mem_edges_union_cusps_iff.1 hY; obtain ⟨Y, hY, rfl⟩ := hY
    rw [← levelPreimage_inf, flagGroup_inf_eq_bot_of_ne₂ K hX hY fun a => hne (congrArg _ a), hb]
  · obtain ⟨e, f, rfl⟩ := hC
    obtain ⟨o1, o2, o3⟩ := edgeGroup_two_end_vertices K e f
    refine ⟨_, ⟨_, _, rfl⟩, _, ⟨_, _, rfl⟩, fun a => conj_vertexGroup_target_ne_origin K.hR e f (inj.1 a), le.2 (flag_le_vertex_of_oriented K o1), le.2 (flag_le_vertex_of_oriented K o2), fun W hW a => ?_⟩
    replace hW := mem_vt_iff_exists_pre.1 hW; obtain ⟨W, hW, rfl⟩ := hW
    exact (o3 W hW (nb a)).imp (congrArg _) (congrArg _)
  · replace hC := mem_cu_iff_exists_pre.1 hC; obtain ⟨C, hC, rfl⟩ := hC
    obtain ⟨V, c, o, o3⟩ := cuspGroup_unique_end_vertex K hC
    refine ⟨_, mem_vt_iff_exists_pre.2 ⟨V, o.vt, rfl⟩, le.2 (flag_le_vertex_of_oriented K o), fun W hW a => ?_⟩
    replace hW := mem_vt_iff_exists_pre.1 hW; obtain ⟨W, hW, rfl⟩ := hW
    exact congrArg _ (o3 W hW (nb a))
  · rintro _ ⟨j, -⟩
    exact (j.cast K.hM.1).elim0
  · replace hX := mem_edges_union_cusps_iff.1 hX; obtain ⟨X, hX, rfl⟩ := hX
    obtain ⟨z, -, rfl⟩ := exists_maximal_procyclic_of_flag K hX
    obtain ⟨u, rfl⟩ := hs z
    exact ⟨u, preimage_procyclic_eq_sup h u⟩
  · rintro _ ⟨e, f, rfl⟩
    obtain ⟨u, rfl⟩ := hs f
    refine ⟨e, ⟨u, u.2, pre_cj_q_eq_cj_pre L u _⟩, fun e' ⟨w, hw, a⟩ => by_contra fun hne => K.hG.2.1.2 e' e hne (conjCyc_iff_exists_conj_eq.2 ?_)⟩
    rw [← pre_cj_q_eq_cj_pre L ⟨w, hw⟩, inj] at a
    exact ⟨(L.q u)⁻¹ * L.q ⟨w, hw⟩, by rw [cj_mul_left, ← a, cj_inv_cj₂]⟩
  · replace hV1 := mem_vt_iff_exists_pre.1 hV1; obtain ⟨V1, hV1, rfl⟩ := hV1
    replace hV2 := mem_vt_iff_exists_pre.1 hV2; obtain ⟨V2, hV2, rfl⟩ := hV2
    refine vertexGroups_connected K (isOpen_map_subgroupOf_level₂ h hU) (fun W => b (L.pre W)) ?_ (fun C hC A hA B hB l1 l2 =>
      b2 _ (mem_ed_iff_exists_pre.2 ⟨C, hC, rfl⟩) _ (mem_vt_iff_exists_pre.2 ⟨A, hA, rfl⟩) _ (mem_vt_iff_exists_pre.2 ⟨B, hB, rfl⟩) (le.2 l1) (le.2 l2)) _ hV1 _ hV2
    rintro V hV _ ⟨u, hu, rfl⟩
    rw [pre_cj_q_eq_cj_pre]
    exact b1 _ (mem_vt_iff_exists_pre.2 ⟨V, hV, rfl⟩) u hu
  · obtain ⟨C, hC, rfl⟩ := mem_ed_iff_exists_pre.1 a2
    obtain ⟨V1, hV1, rfl⟩ := mem_vt_iff_exists_pre.1 a3
    obtain ⟨V2, hV2, rfl⟩ := mem_vt_iff_exists_pre.1 a4
    obtain ⟨κ, k1, k2, k3⟩ := exists_level_aut_of_normalizer h0 hp H h a1
    obtain ⟨hcN, hc⟩ := (mem_levelPreimage_iff L).1 hc
    refine (mem_proPResidual_iff_map_eq_one h.2.1 (⟨_, conj_mem_of_mem_normaliser₂ a1 hcN⟩ * ⟨c, hcN⟩)).2 ?_
    rw [map_mul, k3 ⟨c, hcN⟩, apply_eq_inv_of_swap_vertices K k1 hC hV1 hV2 (fun a => a5 (congrArg _ a)) (le.1 a6) (le.1 a7)
      (inj.1 ((k2 _).trans a8)) (inj.1 ((k2 _).trans a9)) hc, inv_mul_cancel]
  · obtain ⟨X, hX, rfl⟩ := mem_edges_union_cusps_iff.1 a2
    obtain ⟨V, hV, rfl⟩ := mem_vt_iff_exists_pre.1 a3
    obtain ⟨κ, k1, k2, k3⟩ := exists_level_aut_of_normalizer h0 hp H h a1
    obtain ⟨hcN, hc⟩ := (mem_levelPreimage_iff L).1 hc
    refine (mem_proPResidual_iff_map_eq_one h.2.1 (⟨_, conj_mem_of_mem_normaliser₂ a1 hcN⟩ * ⟨c, hcN⟩⁻¹)).2 ?_
    rw [map_mul, map_inv, k3 ⟨c, hcN⟩, apply_eq_self_of_map_flag_vertex_eq K k1 hX hV (le.1 a4) (inj.1 ((k2 _).trans (mem_normaliser_iff_conj_eq.1 a5)))
      (inj.1 ((k2 _).trans (mem_normaliser_iff_conj_eq.1 a6))) hc, mul_inv_cancel]
  · have a := (K.hG.1.1 v).2.1.2.1
    refine ⟨⟨v, 1, by rw [cj_one_left]⟩, by dsimp only; omega, ?_⟩
    rw [show 2 * L.G.gv v + L.G.nv v - 2 + 1 = 2 * L.G.gv v + L.G.nv v - 1 by omega]
    exact rank_preimage_vertexGroup h v
  · rintro _ ⟨v, f, rfl⟩
    obtain ⟨u, rfl⟩ := hs f
    refine ⟨v, ⟨u, u.2, pre_cj_q_eq_cj_pre L u _⟩, fun w ⟨t, ht, a⟩ => ?_⟩
    rw [← pre_cj_q_eq_cj_pre L ⟨t, ht⟩, inj] at a
    exact (vertex_eq_of_conj_vertexGroup_le K.hR a.ge).1
  · have a1 := ((h0 _ g n α β x N _ L.q H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.1 h.1 h.2.1).2 _ _ _ _ _ K.hM).1
    rw [← sum_vertex_euler_char_add_two K] at a1
    exact Nat.add_right_cancel a1
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
