import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.ThreeLevels.ProPResiduals

namespace AbsoluteGrothendieck.VertexKernelTriviality.Bd
open AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {T : SubgroupTreeData F} {n : ℕ} {x : Fin n → F} {g : ℕ}

omit [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] in
theorem bd_trans (a : T.Ax p x g) : ∀ N3 N2 N1 : OpenSubgroup F, Nle N3 N2 → Nle N2 N1 → Nle N3 N1 →
    ∀ (v : ((sysOf a).X N3).V) (w : ((sysOf a).X N1).V), (sysOf a).ov N3 N1 v w ↔
      ∃ u : ((sysOf a).X N2).V, (sysOf a).ov N3 N2 v u ∧ (sysOf a).ov N2 N1 u w := by
  intro N3 N2 N1 h32 h21 h31 v w
  have key : ∀ V ∈ T.VertexSubgroups N3, Im p N2 V ∈ T.VertexSubgroups N2 → Im p N1 (Im p N2 V) = Im p N1 V := fun V hV hI =>
    bd_im_im (a.1 N3) (a.2 N3 N2 h32) h21.1 h21.2 h31.2 hV hI
  constructor
  · rintro ⟨V, hV, hI, rfl, rfl⟩
    obtain ⟨V2, hV2, e2⟩ := (a.2 N2 N1 h21).ex _ hI
    obtain ⟨V3, hV3, e3⟩ := (a.2 N3 N2 h32).ex _ hV2
    have e : Im p N1 V3 = Im p N1 V := by rw [← key V3 hV3 (e3 ▸ hV2), e3, e2]
    obtain ⟨o, ho, eo⟩ := (a.2 N3 N1 h31).orb V3 hV3 V hV (e ▸ hI) e.symm
    have ho2 := h21.2 (memProPResidual_le ho)
    have h2 : Im p N2 V ∈ T.VertexSubgroups N2 := by
      rw [eo, MarkedExtensionTwoLevels.Im_cj_eq_cj_Im p ho2, e3]
      exact (a.1 N2).eqV o ho2 _ hV2
    refine ⟨T.mv N2 _ h2, ⟨V, hV, h2, rfl, rfl⟩, ⟨_, h2, (key V hV h2).symm ▸ hI, rfl, ?_⟩⟩
    exact vertexClass_eq_iff_conj.2 ⟨1, N1.toSubgroup.one_mem, by rw [cj_one_eq_self, key V hV h2]⟩
  · rintro ⟨u, ⟨V, hV, hI, rfl, rfl⟩, V2, hV2, hI2, e, rfl⟩
    obtain ⟨m, hm, e⟩ := vertexClass_eq_iff_conj.1 e
    have hm1 := h21.1 hm
    have e1 : Im p N1 V2 = cj m (Im p N1 V) := by rw [e, MarkedExtensionTwoLevels.Im_cj_eq_cj_Im p (le_normaliser_self _ hm1), key V hV hI]
    have h1 : Im p N1 V ∈ T.VertexSubgroups N1 := by
      have := (a.1 N1).eqV m⁻¹ (le_normaliser_self _ (N1.toSubgroup.inv_mem hm1)) _ hI2
      rwa [e1, cj_inv_cj_eq_self] at this
    exact ⟨V, hV, h1, rfl, (vertexClass_eq_iff_conj.2 ⟨m, hm1, e1⟩).symm⟩

omit [T2Space F] in
theorem bd_edge (a : T.Ax p x g) : ∀ N : OpenSubgroup F, ∃ T0 : Finset F,
    (∀ t ∈ T0, t ∈ N ∧ ¬ VertexKernelTriviality.MemProPResidual p (N : Subgroup F) t) ∧
    ∀ U : OpenSubgroup F, Nle U N → (∃ b : ℕ, (U : Subgroup F).relIndex N = p ^ b) →
      ∀ d : ((sysOf a).X U).Dt, ∃ t ∈ T0, ∃ m ∈ N, ((sysOf a).X U).ad (m * t * m⁻¹) d = d := by
  classical
  intro N
  obtain ⟨S, hS, hE⟩ := (a.1 N).finE
  have hc : ∀ t : (S ∩ T.EdgesWithEnds N : Set (Subgroup F × Subgroup F × Subgroup F)), ∃ c : F, c ∈ t.1.1 ∧ c ∈ N ∧
      c ∉ LevelTreeComparison.Op p (N : Subgroup F) := fun t => by
    obtain ⟨h1, h2, -⟩ := (a.1 N).sub t.1.1 (Or.inr t.2.2.1)
    obtain ⟨c, c1, c2⟩ := SetLike.exists_of_lt h1
    exact ⟨c, c1, h2 c1, c2⟩
  choose c c1 c2 c3 using hc
  have : Finite (S ∩ T.EdgesWithEnds N : Set (Subgroup F × Subgroup F × Subgroup F)) := (hS.inter_of_left _).to_subtype
  refine ⟨(Set.finite_range c).toFinset, fun t ht => ?_, fun U hU hp d => ?_⟩
  · obtain ⟨s, rfl⟩ := (Set.Finite.mem_toFinset _).1 ht
    exact ⟨c2 s, fun h => c3 s (bd_op_to N.isOpen h)⟩
  obtain ⟨C, W, W', hC, rfl⟩ := exists_eq_md d
  have hun := ((a.2 U N hU).un fun V hV _ s hs hk => by
    obtain ⟨m, hm, h1⟩ := (a.1 U).kp V hV s hk
    obtain ⟨b, hb⟩ := (Pp_iff_forall_pow_mem hU.2).1 hp s hs
    exact mem_of_coprime_pow_mem (Nat.Coprime.pow_left b hm) hb h1).2 C W W' hC
  obtain ⟨t, t1, t2, u, hu, e, -⟩ := hE _ _ _ hun.1
  have hn : ∀ X ∈ T.VertexSubgroups U ∪ T.Ed U, Im p N X ≤ SubgroupNormaliser X := fun X hX => sup_le inf_le_right (by
    rw [bd_op_eq hU hp]
    exact le_trans ((a.1 U).sub X hX).1.le (le_normaliser_self X))
  have hh : u * c ⟨t, t1, t2⟩ * u⁻¹ ∈ Im p N C := by
    rw [e, mem_cj_iff_conj_mem]
    simpa [mul_assoc] using c1 ⟨t, t1, t2⟩
  refine ⟨c ⟨t, t1, t2⟩, (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, u, hu, ?_⟩
  have hN : u * c ⟨t, t1, t2⟩ * u⁻¹ ∈ SubgroupNormaliser (U : Subgroup F) := hU.2 (conj_mem_of_mem_normaliser₃ (le_normaliser_self _ hu) (c2 ⟨t, t1, t2⟩))
  refine (levelGraphOf_dartAction_mk (a.1 U) hN C W W' hC).trans (md_eq_md_iff.2 ⟨1, U.toSubgroup.one_mem, ?_, ?_, ?_⟩)
  · rw [cj_one_eq_self, mem_Nm_iff_cj_eq.1 (hn C (Or.inr hC.1) hh)]
  · rw [cj_one_eq_self, mem_Nm_iff_cj_eq.1 (hn W (Or.inl hC.2.1) (hun.1.2.2.2.2.1 hh))]
  · rw [cj_one_eq_self, mem_Nm_iff_cj_eq.1 (hn W' (Or.inl hC.2.2.1) (hun.1.2.2.2.2.2 hh))]

omit [T2Space F] in
theorem bd_cmp (a : T.Ax p x g) (h1 : ∀ N : OpenSubgroup F, ((sysOf a).X N).IsAdmissibleLevelGraph p x g)
    (h2 : ∀ N2 N1 : OpenSubgroup F, Nle N2 N1 → Pair ((sysOf a).X N2) ((sysOf a).X N1) ((sysOf a).ov N2 N1) x) :
    (sysOf a).Cmp p x g := ⟨h1, h2, bd_trans a, bd_edge a⟩

end
end AbsoluteGrothendieck.VertexKernelTriviality.Bd
