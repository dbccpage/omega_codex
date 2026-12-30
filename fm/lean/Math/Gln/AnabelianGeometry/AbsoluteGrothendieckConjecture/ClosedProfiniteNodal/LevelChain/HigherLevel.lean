import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.LevelChain.VerticesAndFlags

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
open AbsoluteGrothendieck.ProfiniteNodalTheorem AbsoluteGrothendieck.ProfiniteNodalTheorem.NodalLevelChain
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.LevelTreeComparison (Op nz cj Im HasCharacterRank Sv cE)
open AbsoluteGrothendieck.ClosedGroupLevels (LevelVertices₂ LevelEdges₂ LevelCusps₂ LevelFlags₂ Tw)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem deeper_level_holds : Up_Cut p := by
  intro hI hp Γ E _ _ _ _ _ _ π g n α β x k r vx N N' V X t hA h h' hl c
  have hu := image_mem_vertices_and_relIndex_mul_rank hI hp hA h' hl
  have hc := hI.cmp hp Γ E π g n α β x hA N N' h'.1 hl (subgroup_le_normalizer_level h' N)
  have cF : ∀ b : GraphFlag k n, X b ∈ LevelFlags₂ π x N := by
    rintro (⟨e, s⟩ | j)
    · exact Or.inl (c.ed e s)
    · obtain ⟨f, e⟩ := c.cu j
      exact Or.inr (e ▸ ((hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.2.2.1 j f).1)
  choose V' v1 v2 using fun v : Fin (r + 1) => (hc.2.2.2.2 (V v) (c.vt v)).1
  choose X' x1 x2 x3 using fun b : GraphFlag k n =>
    exists_flag_over_flag₂ hI hp hA h h' hl (v1 (vx b)) (cF b) (by rw [v2]; exact c.le b)
  have oV : ∀ W ∈ LevelVertices₂ π x N, ∀ o ∈ Op p N, cj o W = W := fun W a o ho =>
    conjugate_eq_self_of_mem ((isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h.1 (Or.inl a)).2.1.le ho)
  have xE : ∀ (e : Fin k) (s : Bool), X' (Sum.inl (e, s)) ∈ LevelEdges₂ π x N' := fun e s =>
    (x1 _).resolve_right fun d => not_mem_edges_and_cusps₂ hI hp hA h.1 (c.ed e s) (x3 _ ▸ image_mem_cusps hI hp hA h h' hl d)
  have hT : ∀ e : Fin k, ∃ o ∈ Op p N, cj (t e) (X' (Sum.inl (e, false))) = cj o (X' (Sum.inl (e, true))) := by
    intro e
    obtain ⟨W, w1, -⟩ := exists_other_end_of_edge₂ hI hp hA h'.1 (xE e true) (v1 _) (x2 _)
    have w2 := hu.1 _ _ _ w1
    rw [x3, v2] at w2
    obtain ⟨W0, -, w3⟩ := exists_other_end_of_edge₂ hI hp hA h.1 (c.ed e true) (c.vt _) (c.le _)
    have e1 := (w3 _ w2.2.2.1 w2.2.2.2.2.2).resolve_left w2.2.2.2.1.symm
    have e2 := (w3 _ (conj_mem_vertices hI hp hA h (t e) (c.vt (vx (Sum.inl (e, false)))))
      (by rw [c.te]; exact conjugate_mono₂ _ (c.le _))).resolve_left (c.ne e).symm
    obtain ⟨o, ho, -, d⟩ := exists_conj_of_vertex_flag_image_eq hI hp hA h h' hl w1.2.2.1 (x1 _) w1.2.2.2.2.2
      (conj_mem_vertices hI hp hA h' (t e) (v1 _)) (conj_mem_flags hI hp hA h' (t e) (x1 (Sum.inl (e, false)))) (conjugate_mono₂ _ (x2 _))
      (by rw [levelImage_conj h, v2, e1, e2]) (by rw [levelImage_conj h, x3, x3, c.te])
    exact ⟨o, ho, d⟩
  choose o o1 o2 using hT
  have nzV : ∀ v : Fin (r + 1), nz (V' v) ≤ nz (V v) := fun v s hs =>
    (mem_normaliser_iff_conjugate_eq s _).2 (by rw [← v2, ← levelImage_conj h, (mem_normaliser_iff_conjugate_eq s _).1 hs])
  have nzX : ∀ b : GraphFlag k n, nz (X' b) ≤ nz (X b) := fun b s hs =>
    (mem_normaliser_iff_conjugate_eq s _).2 (by rw [← x3, ← levelImage_conj h, (mem_normaliser_iff_conjugate_eq s _).1 hs])
  have two : ∀ (b : GraphFlag k n), ∀ s ∈ nz (X b), ∃ u ∈ Op p N, cj s (V' (vx b)) = cj u (V' (vx b)) ∧
      cj s (X' b) = cj u (X' b) := fun b s hs =>
    exists_conj_of_vertex_flag_image_eq hI hp hA h h' hl (v1 _) (x1 b) (x2 b) (conj_mem_vertices hI hp hA h' s (v1 _)) (conj_mem_flags hI hp hA h' s (x1 b))
      (conjugate_mono₂ s (x2 b)) (by rw [levelImage_conj h, v2, (mem_normaliser_iff_conjugate_eq s _).1 (c.normaliser_le b hs)]) (by rw [levelImage_conj h, x3, (mem_normaliser_iff_conjugate_eq s _).1 hs])
  have dec : ∀ (Y : Subgroup π.ker) (s : π.ker), ∀ u ∈ Op p N, cj s Y = cj u Y → s ∈ nz Y ⊔ Op p N := by
    intro Y s u hu e
    have : u⁻¹ * s ∈ nz Y := (mem_normaliser_iff_conjugate_eq _ _).2 (by rw [conjugate_mul₃, e, conjugate_inv_conjugate])
    simpa using mul_mem (Subgroup.mem_sup_right hu) (Subgroup.mem_sup_left this)
  refine ⟨V', X', fun e => (o e)⁻¹ * t e, ⟨v1, xE, fun j => ?_, x2, fun e => ?_, fun e d => ?_, fun W a => ?_,
    fun W a Y b d => ?_, fun b s hs => ?_⟩, fun v => ⟨v2 v, le_antisymm (sup_le (nzV v) ?_) fun s hs => ?_⟩,
    fun b => ⟨x3 b, le_antisymm (sup_le (nzX b) ?_) fun s hs => ?_⟩, fun e => by simpa using o1 e⟩
  · obtain ⟨f, e⟩ := c.cu j
    have a := (hI.one hp Γ E π g n α β x hA N' h'.1).2.2.2.2.2.2.1 j f
    have a0 := ((hI.one hp Γ E π g n α β x hA N h.1).2.2.2.2.2.2.1 j f).1
    have t1 : nz N' = ⊤ := top_le_iff.1 (subgroup_le_normalizer_level h' ⊤)
    have a2 := a.2
    rw [t1, top_inf_eq, inf_top_eq] at a2
    have xC : X' (Sum.inr j) ∈ LevelCusps₂ π x N' := (x1 _).resolve_left fun d =>
      not_mem_edges_and_cusps₂ hI hp hA h.1 (image_mem_edges_and_le hI hp hA h h' hl (v1 _) d (x2 _)).1 (by rw [x3, e]; exact a0)
    have i1 : Im p N ((Cyc (f * x j * f⁻¹) ⊓ N') ⊔ Op p N') = Im p N (X' (Sum.inr j)) := by
      haveI := normal_pResidual_of_normalLevel h'
      rw [x3, e, Im, a2]
      refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (le_inf inf_le_right (inf_le_left.trans le_sup_left)) _)
      rintro d ⟨d1, d2⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 d2
      have z1 := pResidual_mono₂ p hl hz
      exact mul_mem (Subgroup.mem_sup_left ⟨hy, (mul_mem_cancel_right (proPResidual_le_self p N z1)).1 d1⟩)
        (Subgroup.mem_sup_right z1)
    obtain ⟨u, -, d⟩ := hc.2.2.2.1 _ a.1 _ xC i1
    refine ⟨u * f, ?_⟩
    rw [d, conjugate_sup, conjugate_inf, conjSubgroup_eq_self_of_normal u (ProfiniteSurfaceGroupLocal.TowerChain.as_normal p h'), conjSubgroup_eq_self_of_normal u (normal_pResidual_of_normalLevel h'), ← procyclic_conj_eq_conjugate]
    simp [mul_assoc]
  · rw [conjugate_mul₃, o2, conjugate_inv_conjugate]
  · have := congrArg (Im p N) d
    rw [levelImage_conj h, v2, v2, conjugate_mul₃, oV _ (conj_mem_vertices hI hp hA h _ (c.vt _)) _ (inv_mem (o1 e))] at this
    exact c.ne e this
  · obtain ⟨v, ⟨f, e⟩, hv⟩ := c.allV _ (hu.2 W a).1
    obtain ⟨u, -, d⟩ := exists_conj_of_vertex_image_eq hI hp hA h' hl (conj_mem_vertices hI hp hA h' f (v1 v)) a (by rw [levelImage_conj h, v2, e])
    exact ⟨v, ⟨u * f, by rw [conjugate_mul₃, d]⟩, fun w ⟨f', e'⟩ => hv w ⟨f', by rw [e', levelImage_conj h, v2]⟩⟩
  · have i := image_mem_flags_and_le hI hp hA h h' hl a b d
    obtain ⟨b0, ⟨f, e1, e2⟩, hv⟩ := c.allF _ (hu.2 W a).1 _ i.1 i.2
    obtain ⟨u, -, d1, d2⟩ := exists_conj_of_vertex_flag_image_eq hI hp hA h h' hl (conj_mem_vertices hI hp hA h' f (v1 _)) (conj_mem_flags hI hp hA h' f (x1 b0))
      (conjugate_mono₂ f (x2 b0)) a b d (by rw [levelImage_conj h, v2, e1]) (by rw [levelImage_conj h, x3, e2])
    exact ⟨b0, ⟨u * f, by rw [conjugate_mul₃, d1], by rw [conjugate_mul₃, d2]⟩,
      fun w ⟨f', g1, g2⟩ => hv w ⟨f', by rw [g1, levelImage_conj h, v2], by rw [g2, levelImage_conj h, x3]⟩⟩
  · have s1 : X' b ≤ cj s (V' (vx b)) := by rw [← (mem_normaliser_iff_conjugate_eq s _).1 hs]; exact conjugate_mono₂ s (x2 b)
    have s2 := conj_mem_vertices hI hp hA h' s (v1 (vx b))
    refine (mem_normaliser_iff_conjugate_eq s _).2 ?_
    rcases x1 b with d | d
    · by_contra hn
      have := (hu.1 _ _ _ ⟨d, s2, v1 _, hn, s1, x2 b⟩).2.2.2.1
      rw [levelImage_conj h, v2, (mem_normaliser_iff_conjugate_eq s _).1 (c.normaliser_le b (nzX b hs))] at this
      exact this rfl
    · exact vertex_eq_of_cusp_le hI hp hA h'.1 d s2 (v1 _) s1 (x2 b)
  · exact (isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h.1 (Or.inl (c.vt v))).2.1.le.trans Subgroup.le_normalizer
  · obtain ⟨u, hu', d⟩ := exists_conj_of_vertex_image_eq hI hp hA h' hl (v1 v) (conj_mem_vertices hI hp hA h' s (v1 v))
      (by rw [levelImage_conj h, v2, (mem_normaliser_iff_conjugate_eq s _).1 hs])
    exact dec _ s u hu' d
  · exact (isClosed_and_inf_normalizer_eq_of_vertex_or_flag hI hp hA h.1 (Or.inr (cF b))).2.1.le.trans Subgroup.le_normalizer
  · obtain ⟨u, hu', -, d⟩ := two b s hs
    exact dec _ s u hu' d

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.NodalLevelChain₂
