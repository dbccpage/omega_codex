import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs.OperatorAction

namespace AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F]
variable {p : ℕ} [Fact p.Prime] {T : SubgroupTreeData F} {g : ℕ} {E : Type} [Group E] {κ : E →* MulAut F} {ι : F →* E} {σ : E}
  {u : ℤ_[p]}

theorem exists_inv_mul_mem_pResidual_of_mem_image {N X : Subgroup F} {y : F} (hy : y ∈ Im p N X) :
    ∃ h ∈ N ⊓ SubgroupNormaliser X, h⁻¹ * y ∈ LevelTreeComparison.Op p N := by
  unfold Im at hy
  rw [Subgroup.sup_eq_closure] at hy
  induction hy using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨y, hy, by rw [inv_mul_cancel]; exact Subgroup.one_mem _⟩
    · exact ⟨1, Subgroup.one_mem _, by rw [inv_one, one_mul]; exact hy⟩
  | one => exact ⟨1, Subgroup.one_mem _, by rw [inv_one, one_mul]; exact Subgroup.one_mem _⟩
  | mul s t _ _ a b =>
    obtain ⟨h, hh, a⟩ := a
    obtain ⟨k, hk, b⟩ := b
    refine ⟨h * k, Subgroup.mul_mem _ hh hk, ?_⟩
    convert (LevelTreeComparison.Op p N).mul_mem (memProPResidual_conj_mem (le_normaliser_self N (N.inv_mem hk.1)) a) b using 1
    group
  | inv s _ a =>
    obtain ⟨h, hh, a⟩ := a
    refine ⟨h⁻¹, Subgroup.inv_mem _ hh, ?_⟩
    convert memProPResidual_conj_mem (le_normaliser_self N hh.1) ((LevelTreeComparison.Op p N).inv_mem a) using 1
    group

theorem exists_finset_meeting_edge_groups {N : Subgroup F} (a : T.Ax1 p (nil F) g N) (b : SubgroupGraphEquivariance p T κ ι σ u N) : ∃ T0 : Finset F,
    (∀ t ∈ T0, t ∉ LevelTreeComparison.Op p N ∧ ∃ C ∈ T.Ed N, t ∈ C) ∧ ∀ C ∈ T.Ed N, ∃ t ∈ T0, ∃ m ∈ N, m * t * m⁻¹ ∈ C := by
  classical
  obtain ⟨S, hS, hE⟩ := a.finE
  have hc : ∀ t : (S ∩ T.EdgesWithEnds N : Set (Subgroup F × Subgroup F × Subgroup F)), ∃ c : F, c ∈ t.1.1 ∧
      c ∉ LevelTreeComparison.Op p N := fun t => SetLike.exists_of_lt (a.sub t.1.1 (Or.inr t.2.2.1)).1
  choose c c1 c3 using hc
  have : Finite (S ∩ T.EdgesWithEnds N : Set (Subgroup F × Subgroup F × Subgroup F)) := (hS.inter_of_left _).to_subtype
  refine ⟨(Set.finite_range c).toFinset, fun t ht => ?_, fun C hC => ?_⟩
  · obtain ⟨s, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
    exact ⟨c3 s, _, s.2.2.1, c1 s⟩
  · obtain ⟨V1, V2, e⟩ := b.ends C hC
    obtain ⟨t, t1, t2, m, hm, e1, -⟩ := hE _ _ _ e
    refine ⟨c ⟨t, t1, t2⟩, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, m, hm, ?_⟩
    rw [e1, mem_cj_iff_conj_mem]
    simpa [mul_assoc] using c1 ⟨t, t1, t2⟩

theorem fixed_sysOf_of_meets_edge_groups (a : T.Ax p (nil F) g) {N U : OpenSubgroup F} {T0 : Finset F} (hU : Nle U N) (hp : HasPrimePowerIndex p U N)
    (h : ∀ C ∈ T.Ed N, ∃ t ∈ T0, ∃ m ∈ N, m * t * m⁻¹ ∈ C) : ConjugatesFixDarts (sysOf a) N U T0 := by
  intro d
  obtain ⟨C, W, W', hC, rfl⟩ := exists_eq_md d
  have hun := ((a.2 U N hU).un fun V hV _ s hs hk => by
    obtain ⟨m, hm, h1⟩ := (a.1 U).kp V hV s hk
    obtain ⟨b, hb⟩ := (Pp_iff_forall_pow_mem hU.2).1 hp s hs
    exact mem_of_coprime_pow_mem (Nat.Coprime.pow_left b hm) hb h1).2 C W W' hC
  have hn : ∀ X ∈ T.VertexSubgroups U ∪ T.Ed U, Im p N X ≤ SubgroupNormaliser X := fun X hX => sup_le inf_le_right (by
    rw [Bd.bd_op_eq hU hp]
    exact le_trans ((a.1 U).sub X hX).1.le (le_normaliser_self X))
  obtain ⟨t, ht, m, hm, hh⟩ := h _ hun.1.1
  have hN : m * t * m⁻¹ ∈ SubgroupNormaliser (U : Subgroup F) := hU.2 (((a.1 N).sub _ (Or.inr hun.1.1)).2.1 hh)
  exact ⟨t, ht, m, hm, (levelGraphOf_dartAction_mk (a.1 U) hN C W W' hC).trans (dart_mk_congr (mem_Nm_iff_cj_eq.1 (hn C (Or.inr hC.1) hh))
    (mem_Nm_iff_cj_eq.1 (hn W (Or.inl hC.2.1) (hun.1.2.2.2.2.1 hh)))
    (mem_Nm_iff_cj_eq.1 (hn W' (Or.inl hC.2.2.1) (hun.1.2.2.2.2.2 hh))))⟩

theorem stabiliser_sysOf_of_meets_edge_groups (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) {B U : OpenSubgroup F} {T0 : Finset F}
    (hU : Nle U B) (hp : HasPrimePowerIndex p U B) (h : ∀ C ∈ T.Ed B, ∃ t ∈ T0, ∃ m ∈ B, m * t * m⁻¹ ∈ C) :
    Stab (sysOf a) B U T0 := by
  intro M v hM hMU
  obtain ⟨V, hV, rfl⟩ := exists_vertexClass_rep v
  have ho : LevelTreeComparison.Op p (B : Subgroup F) ≤ U := by rw [Bd.bd_op_eq hU hp]; exact memProPResidual_le
  have key : ∀ C ∈ T.Ed B, C ≤ Im p B V → ∃ t ∈ T0, ∃ m ∈ B,
      ∃ h ∈ ((sysOf a).X M).VertexStabiliser (T.mv M V hV) ⊓ B, h⁻¹ * (m * t * m⁻¹) ∈ U := fun C hC hle => by
    obtain ⟨t, ht, m, hm, hh⟩ := h C hC
    obtain ⟨k, hk, h1⟩ := exists_inv_mul_mem_pResidual_of_mem_image (hle hh)
    exact ⟨t, ht, m, hm, k, ⟨⟨hM.2 hk.1, (lvOf_av_mv (a.1 M) (hM.2 hk.1) V hV).trans
      (vertex_mk_congr (mem_Nm_iff_cj_eq.1 hk.2))⟩, hk.1⟩, ho h1⟩
  rcases (b.two M B hM).tri V hV with h1 | h1 | h1
  · obtain ⟨C, hC, hle⟩ := (b.one B).flag _ h1
    exact Or.inr (key C hC hle)
  · exact Or.inr (key _ h1 le_rfl)
  · refine Or.inl fun k hk => ?_
    obtain ⟨m, hm, e⟩ := vertexClass_eq_iff_conj.1 ((lvOf_av_mv (a.1 M) hk.1.1 V hV).symm.trans hk.1.2)
    have h2 : m * k ∈ Im p B V := Subgroup.mem_sup_left
      ⟨B.toSubgroup.mul_mem (hM.1 hm) hk.2, mem_Nm_iff_cj_eq.2 (by rw [cj_mul_eq_cj_cj, ← e])⟩
    rw [h1] at h2
    simpa using U.toSubgroup.mul_mem (U.toSubgroup.inv_mem (hMU hm)) (ho h2)

theorem sigma_condition_of_mem_edge_group (a : T.Ax p (nil F) g) (b : SubgroupGraphAllLevels p T g κ ι σ u) {B U : OpenSubgroup F} (hU : Nle U B)
    (hp : HasPrimePowerIndex p U B) {C : Subgroup F} (hC : C ∈ T.Ed B) {s : F} (hs : s ∈ C) (hsU : s ∈ U) : Sig p (κ σ) U s := by
  obtain ⟨V1, V2, e⟩ := (b.one B).ends C hC
  obtain ⟨⟨C', W, W', e', hI, -⟩, -⟩ := (a.2 U B hU).chE C V1 V2 e
  obtain ⟨s1, -, s3⟩ := (a.1 U).sub C' (Or.inr e'.1)
  have hs' : s ∈ C' := by
    obtain ⟨k, hk, h1⟩ := exists_inv_mul_mem_pResidual_of_mem_image (hI ▸ hs : s ∈ Im p B C')
    rw [Bd.bd_op_eq hU hp] at h1
    have h2 : k ∈ (U : Subgroup F) := by
      simpa using U.toSubgroup.mul_mem hsU (U.toSubgroup.inv_mem (memProPResidual_le h1))
    have h3 : k ∈ C' := s3 ▸ (⟨h2, hk.2⟩ : k ∈ (U : Subgroup F) ⊓ SubgroupNormaliser C')
    simpa using C'.mul_mem h3 (s1.le h1)
  obtain ⟨j, h1, h2⟩ := (b.one U).sm
  obtain ⟨m, hm, e1, -, e3⟩ := h2 C' W W' e'
  have hk := preserves_of_apply_mul_inv_mem h1
  have hp0 : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  refine ⟨p ^ j, u ^ p ^ j, hp0, fun i hi => ?_, by rwa [← map_pow], fun k ψ hψ c c' hc hc' => ?_⟩
  · rw [← pow_mul]; exact b.tor _ (Nat.mul_pos hp0 hi)
  have hm' : m⁻¹ ∈ (U : Subgroup F) := U.toSubgroup.inv_mem hm
  have := (b.one U).chi C' W W' e' m⁻¹ (p ^ j)
    (by rw [map_mul]; exact preserves_subgroup_mul ((preserves_operator_inclusion_iff b.operatorDatum).2 (le_normaliser_self _ hm')) hk)
    (by rw [preserves_iff_autImage_eq, autImage_operator_mul, e1, autImage_operator_inclusion b.operatorDatum, cj_inv_cj_eq_self])
    (by rw [preserves_iff_autImage_eq, autImage_operator_mul, e3, autImage_operator_inclusion b.operatorDatum, cj_inv_cj_eq_self]) k ψ hψ c (⟨m⁻¹, hm'⟩ * c' * ⟨m⁻¹, hm'⟩⁻¹)
    (hc ▸ hs') (by rw [map_mul, MulAut.mul_apply, b.operatorDatum.inn, map_pow, hc, ← hc']; rfl)
  rw [← this, map_mul, map_mul, map_inv, mul_inv_cancel_comm]

theorem operatorActionAndEdges_holds : OperatorActionAndEdges p := by
  intro F _ _ _ _ _ _ g T a E _ κ ι σ u b
  refine ⟨actOf_ok a b, actOf_small a b, nonempty_dart_sysOf a b, dartStabiliserCyclic_sysOf a b, fun B => ?_⟩
  obtain ⟨T0, h1, h2⟩ := exists_finset_meeting_edge_groups (a.1 B) (b.one B)
  refine ⟨T0, fun t ht => ?_, fun U hU hp => ⟨fixed_sysOf_of_meets_edge_groups a hU hp h2, stabiliser_sysOf_of_meets_edge_groups a b hU hp h2, fun t ht m hm i hi => ?_⟩⟩
  · obtain ⟨h, C, hC, htC⟩ := h1 t ht
    exact ⟨((a.1 B).sub C (Or.inr hC)).2.1 htC, fun h' => h (Bd.bd_op_to B.isOpen h')⟩
  · obtain ⟨-, C, hC, htC⟩ := h1 t ht
    refine sigma_condition_of_mem_edge_group a b hU hp ((a.1 B).eqE m (le_normaliser_self _ hm) C hC) (Subgroup.pow_mem _ ?_ i) hi
    rw [mem_cj_iff_conj_mem]; simpa [mul_assoc] using htC

end
end AbsoluteGrothendieck.LeglessGraphSystems.SubgroupGraphs
