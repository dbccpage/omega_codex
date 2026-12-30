import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Levels.Exactness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Levels.OpenImage

namespace AbsoluteGrothendieck.ClosedGroupLevels.Lv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem level_exactness_of_levelTrees₂ (hL : LevelTrees p) : Exa_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x H N U _ η hU hUN hη
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π H.2.1
  have hN : IsOpen (N : Set π.ker) := Subgroup.isOpen_mono hUN hU
  obtain ⟨-, ⟨L, h⟩, hu, -⟩ := hL hp Γ E π g n α β x H N hN
  obtain ⟨-, e1, e2, -⟩ := hu L h
  have K := isGoodRigidPresentation_of_level hp h
  have hs := h.2.1.2.1
  simp only [Ends, ← e1, ← e2] at hη ⊢
  have en : ∀ (e : Fin L.k) (f : L.F1), _ := fun e f => hη (L.pre (cj f (Cyc (L.G.c e))))
    (L.pre (cj f (L.G.D (L.G.vt e)))) (L.pre (cj (f * L.G.t e) (L.G.D (L.G.vo e))))
    ⟨⟨e, f, rfl⟩, ⟨_, _, rfl⟩, ⟨_, _, rfl⟩, fun a => conj_vertexGroup_target_ne_origin K.hR e f ((levelPreimage_inj L hs).1 a),
      levelPreimage_mono L (flag_le_vertex_of_oriented K (edgeGroup_two_end_vertices K e f).1), levelPreimage_mono L (flag_le_vertex_of_oriented K (edgeGroup_two_end_vertices K e f).2.1)⟩
  obtain ⟨φ, M, hM, a1, a2⟩ := exists_coboundary_of_edge_function K.hP K.hG K.hR
    (fun e f => η (L.pre (cj f (Cyc (L.G.c e)))) (L.pre (cj f (L.G.D (L.G.vt e)))))
    (fun e => isLocallyConstant_of_open_left_invariant (isOpen_map_subgroupOf_level₂ h hU) (by
      rintro _ ⟨u, hu, rfl⟩ f
      rw [cj_mul_left, cj_mul_left, pre_cj_q_eq_cj_pre, pre_cj_q_eq_cj_pre]
      exact (en e f).2 u hu))
    fun e f d hd => by
      rw [cj_mul_left, cj_mul_left, cj_eq_self_of_mem hd, cj_eq_self_of_mem (X := L.G.D (L.G.vt e)) (procyclic_le_of_isClosed₄ (K.hG.1.1 _).1 (L.G.hy _) hd)]
  have back : ∀ D : Subgroup L.F1, ((L.pre D).subgroupOf N).map L.q = D := fun D => by
    rw [LevelTreeComparison.Lv.pre, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective N.subtype_injective,
      Subgroup.map_comap_eq_self_of_surjective hs]
  refine ⟨fun W => φ ((W.subgroupOf N).map L.q), U ⊓ L.pre M,
    hU.inter (hN.isOpenMap_subtype_val _ (hM.preimage h.2.1.1)), inf_le_left, ?_, ?_⟩
  · rintro _ ⟨v, f, rfl⟩ u hu
    obtain ⟨huN, hm⟩ := (mem_levelPreimage_iff L).1 hu.2
    beta_reduce
    rw [← pre_cj_q_eq_cj_pre L ⟨u, huN⟩, back, back]
    exact a1 _ hm v f
  · rintro _ V1 V2 ⟨⟨e, f, rfl⟩, h1, h2, hne, l1, l2⟩
    replace h1 := mem_vt_iff_exists_pre.1 h1; obtain ⟨V1, h1, rfl⟩ := h1
    replace h2 := mem_vt_iff_exists_pre.1 h2; obtain ⟨V2, h2, rfl⟩ := h2
    beta_reduce
    rw [back, back]
    rcases end_vertices_eq_or_swap K h1 h2 (fun a => hne (congrArg _ a)) ((levelPreimage_le_iff L hs).1 l1) ((levelPreimage_le_iff L hs).1 l2) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← neg_sub, a2, eq_neg_of_add_eq_zero_right (en e f).1]
    · exact a2 e f
end
end AbsoluteGrothendieck.ClosedGroupLevels.Lv
