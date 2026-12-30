import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.ConjugateVertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.Existence

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (conjCyclicGroups IsFlagGenerator exists_coboundary_of_edge_function conjVertexGroups cj_eq_cj_of_inv_mul_mem conj_originFlagGroup_eq_conj_edgeGroup procyclic_inv_eq conj_flagGroup_le_conj_vertexGroup vertex_eq_of_conj_vertexGroup_le conj_vertexGroup_eq_end_of_mem_edgeGroup conj_vertexGroup_target_ne_origin conj_vertexGroup_eq_of_mem_legGroup)
export _root_.AbsoluteGrothendieck.LevelTreeComparison.Lv (conj_edgeGroup_eq_of_same_ends t_conj_flag_generator_eq_c_inv)
end AbsoluteGrothendieck.ClosedGroupLevels.Lv

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g k n : ℕ} {α β : Fin g → F} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

variable (p) in
structure IsGoodRigidPresentation (α β : Fin g → F) (x : Fin n → F) (G : CuspidalGraphOfGroups F k n) : Prop where
  hp : p ≠ 2
  hP : ProP p F
  hM : IsClosedProPSurfacePresentation p α β x
  hG : G.Good p x g
  hR : G.Rig

variable (H : IsGoodRigidPresentation p α β x G)
include H
theorem flag_le_vertex_of_oriented {V X : Subgroup F} {c : F} (h : IsFlagGenerator G V X c) : X ≤ V := by
  obtain ⟨b, f, rfl, rfl, -⟩ := h; exact conj_flagGroup_le_conj_vertexGroup H.hG.1 b f
theorem exists_maximal_procyclic_of_flag {X : Subgroup F} (h : X ∈ conjCyclicGroups G.c ∪ conjCyclicGroups x) : ∃ z : F, MaxCyc z ∧ X = Cyc z := by
  rcases h with ⟨i, f, rfl⟩ | ⟨i, f, rfl⟩
  · exact ⟨_, Pt.pt_max_conj f (H.hG.2.1.1 i).1, (Cyc_conj_eq_cj _ _).symm⟩
  · exact (i.cast H.hM.1).elim0
theorem flag_isClosed_ne_bot_normalizer_eq {X : Subgroup F} (h : X ∈ conjCyclicGroups G.c ∪ conjCyclicGroups x) : IsClosed (X : Set F) ∧ X ≠ ⊥ ∧ nz X = X := by
  obtain ⟨z, hz, rfl⟩ := exists_maximal_procyclic_of_flag H h
  exact ⟨Subgroup.isClosed_topologicalClosure _, fun h => hz.1 (Subgroup.mem_bot.1 (h.le (self_mem_procyclic z))),
    le_antisymm (fun s hs => NodalSurfaceGroup.as_norm H.hP H.hM.2 hz (conj_mem_of_mem_normaliser₂ hs (self_mem_procyclic z))) Subgroup.le_normalizer⟩
theorem vertexGroup_not_le_procyclic {V : Subgroup F} (h : V ∈ conjVertexGroups G) (z : F) : ¬ V ≤ Cyc z := by
  obtain ⟨v, f, rfl⟩ := h
  exact fun h => Pt.conj_vertex_group_not_le_procyclic H.hp H.hP H.hG.1 v f z fun d hd => h (mul_mul_inv_mem_conjSubgroup f hd)
theorem vertexGroup_isClosed_ne_bot_normalizer_eq {V : Subgroup F} (h : V ∈ conjVertexGroups G) : IsClosed (V : Set F) ∧ V ≠ ⊥ ∧ nz V = V := by
  refine ⟨?_, fun h0 => vertexGroup_not_le_procyclic H h 1 (h0 ▸ bot_le), le_antisymm (fun s hs => ?_) Subgroup.le_normalizer⟩
  · obtain ⟨v, f, rfl⟩ := h
    have : ((cj f (G.D v) : Subgroup F) : Set F) = (fun a => f⁻¹ * a * f) ⁻¹' G.D v := Set.ext fun _ => mem_cj_iff
    rw [this]; exact (H.hG.1.1 v).1.preimage (by fun_prop)
  · obtain ⟨v, f, rfl⟩ := h
    rw [mem_normaliser_iff_conj_eq, ← cj_mul_left] at hs
    exact mem_cj_iff.2 (by simpa [mul_assoc] using (vertex_eq_of_conj_vertexGroup_le H.hR hs.ge).2)
theorem vertexGroup_eq_of_le {V W : Subgroup F} (h : V ∈ conjVertexGroups G) (h' : W ∈ conjVertexGroups G) (hl : V ≤ W) : V = W := by
  obtain ⟨v, f, rfl⟩ := h
  obtain ⟨w, f', rfl⟩ := h'
  obtain ⟨rfl, h⟩ := vertex_eq_of_conj_vertexGroup_le H.hR hl
  exact (cj_eq_cj_of_inv_mul_mem h).symm
theorem edgeGroup_not_mem_cuspGroups {X : Subgroup F} (h : X ∈ conjCyclicGroups G.c) : X ∉ conjCyclicGroups x := by
  obtain ⟨e, f, rfl⟩ := h
  rintro ⟨j, f', h⟩
  exact (H.hG.2.1.1 e).2 (mem_cusp_iff_exists_procyclic_le.2 ⟨j, f⁻¹ * f', by rw [cj_mul_left, ← h, cj_inv_cj₂]⟩)
theorem flagGroup_inf_eq_bot_of_ne₂ {X Y : Subgroup F} (h : X ∈ conjCyclicGroups G.c ∪ conjCyclicGroups x) (h' : Y ∈ conjCyclicGroups G.c ∪ conjCyclicGroups x) (hne : X ≠ Y) : X ⊓ Y = ⊥ := by
  obtain ⟨z, hz, rfl⟩ := exists_maximal_procyclic_of_flag H h
  obtain ⟨w, hw, rfl⟩ := exists_maximal_procyclic_of_flag H h'
  refine (Subgroup.eq_bot_iff_forall _).2 fun d hd => by_contra fun h0 => hne ?_
  have hle : Cyc z ≤ Cyc w := fun s hs => (NodalSurfaceGroup.nodal_malnormality p F g _ _ H.hP H.hM.2).2.1 w s d hw h0 hd.2 (by
    rw [mul_comm_of_mem_cyc₃ z hs hd.1, mul_inv_cancel_right]; exact hd.2)
  exact le_antisymm hle (hz.2 _ hle)
theorem edgeGroup_two_end_vertices (e : Fin k) (f : F) : IsFlagGenerator G (cj f (G.D (G.vt e))) (cj f (Cyc (G.c e))) (f * G.c e * f⁻¹) ∧
    IsFlagGenerator G (cj (f * G.t e) (G.D (G.vo e))) (cj f (Cyc (G.c e))) (f * G.c e * f⁻¹)⁻¹ ∧
    ∀ W ∈ conjVertexGroups G, cj f (Cyc (G.c e)) ⊓ W ≠ ⊥ → W = cj f (G.D (G.vt e)) ∨ W = cj (f * G.t e) (G.D (G.vo e)) := by
  refine ⟨⟨Sum.inl (e, true), f, rfl, rfl, rfl⟩, ⟨Sum.inl (e, false), f * G.t e, rfl, (conj_originFlagGroup_eq_conj_edgeGroup H.hG.1 e f).symm, ?_⟩, ?_⟩
  · rw [conj_inv, ← t_conj_flag_generator_eq_c_inv H.hG.1]; group
  · rintro _ ⟨v, f', rfl⟩ h
    obtain ⟨d, h0⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h
    exact conj_vertexGroup_eq_end_of_mem_edgeGroup H.hR (fun a => h0 (Subtype.ext a)) d.2.1 d.2.2
theorem cuspGroup_unique_end_vertex {C : Subgroup F} (h : C ∈ conjCyclicGroups x) : ∃ (V : Subgroup F) (c : F), IsFlagGenerator G V C c ∧
    ∀ W ∈ conjVertexGroups G, C ⊓ W ≠ ⊥ → W = V := by
  obtain ⟨j, f, rfl⟩ := h
  obtain ⟨s, hs⟩ := conjCyc_iff_exists_conj_eq.1 (H.hG.1.2.2 j)
  have h1 : cj f (Cyc (x j)) = cj (f * s⁻¹) (Cyc (G.y (Sum.inr j))) := by rw [hs, cj_mul_left, cj_inv_cj₂]
  refine ⟨_, _, ⟨Sum.inr j, f * s⁻¹, rfl, h1, rfl⟩, ?_⟩
  rintro _ ⟨v, f', rfl⟩ h
  obtain ⟨d, h0⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 h
  exact conj_vertexGroup_eq_of_mem_legGroup H.hR (fun a => h0 (Subtype.ext a)) (h1 ▸ d.2.1) d.2.2
theorem flagGroup_inf_ne_bot_of_le₂ {X V : Subgroup F} (h : X ∈ conjCyclicGroups G.c ∪ conjCyclicGroups x) (hl : X ≤ V) : X ⊓ V ≠ ⊥ := by
  rw [inf_eq_left.2 hl]; exact (flag_isClosed_ne_bot_normalizer_eq H h).2.1
theorem exists_oriented_generator {X V : Subgroup F} (h : X ∈ conjCyclicGroups G.c ∪ conjCyclicGroups x) (hV : V ∈ conjVertexGroups G) (hl : X ≤ V) : ∃ c : F, IsFlagGenerator G V X c := by
  have h0 := flagGroup_inf_ne_bot_of_le₂ H h hl
  rcases h with ⟨e, f, rfl⟩ | h
  · obtain ⟨a, b, c⟩ := edgeGroup_two_end_vertices H e f
    rcases c V hV h0 with rfl | rfl
    exacts [⟨_, a⟩, ⟨_, b⟩]
  · obtain ⟨W, c, a, b⟩ := cuspGroup_unique_end_vertex H h
    exact ⟨c, b V hV h0 ▸ a⟩
theorem oriented_generator_unique {X V : Subgroup F} {c c' : F} (h : IsFlagGenerator G V X c) (h' : IsFlagGenerator G V X c') : c = c' := by
  obtain ⟨b, f, rfl, rfl, rfl⟩ := h
  obtain ⟨b', f', h1, h2, rfl⟩ := h'
  obtain ⟨h3, h4⟩ := vertex_eq_of_conj_vertexGroup_le H.hR h1.le
  obtain ⟨s1, s2, s3⟩ := H.hG.1.1 (G.vx b')
  choose a ha hz using s3
  simp only [Cyc_conj_eq_cj] at hz
  have : CompactSpace (G.D (G.vx b')) := isCompact_iff_compactSpace.1 s1.isCompact
  obtain ⟨m1, -, m3⟩ := cuspDifferenceLowersWeight_holds₂ p H.hp _ _ _ _ _ _ (ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p H.hP _) s2
  have hm : ∀ (j : Fin (G.nv (G.vx b'))) (d : G.D (G.vx b')), d ∈ Cyc (G.z _ j) ↔ (d : F) ∈ Cyc (G.z _ j : F) :=
    fun j d => by
      rw [← Subgroup.mem_map_iff_mem (G.D (G.vx b')).subtype_injective, procyclic_map_of_continuous _ continuous_subtype_val]; rfl
  obtain ⟨j, hj⟩ := (G.ev (G.vx b')).surjective ⟨b, h3⟩
  obtain ⟨j', hj'⟩ := (G.ev (G.vx b')).surjective ⟨b', rfl⟩
  have hzj := hz j
  have hzj' := hz j'
  rw [hj] at hzj
  rw [hj'] at hzj'
  obtain ⟨rfl, m4⟩ := m3 j j' (⟨a j', ha j'⟩ * ⟨_, h4⟩⁻¹ * ⟨a j, ha j⟩⁻¹) _ (m1 j).1 (self_mem_procyclic _) ((hm _ _).2 (by
    have := self_mem_procyclic (G.z _ j : F)
    rw [hzj, ← cj_inv_cj₂ f (Cyc _), h2, ← cj_mul_left, ← cj_mul_left, mem_cj_iff] at this
    rw [hzj', mem_cj_iff]
    simpa [mul_assoc] using this))
  obtain rfl : b = b' := congrArg Subtype.val (hj.symm.trans hj')
  rw [hm, hzj, mem_cj_iff] at m4
  have m5 := mul_comm_of_mem_cyc₃ (G.y b) (a := f'⁻¹ * f) (by simpa [mul_assoc] using m4) (self_mem_procyclic _)
  calc f * G.y b * f⁻¹ = f' * (f'⁻¹ * f * G.y b) * f⁻¹ := by group
    _ = _ := by rw [m5]; group
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
