import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

namespace ProPGrothendieck.Birational₂
theorem exists_finset_span_on_closure {G k V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [NontriviallyNormedField k] [CompleteSpace k] [NormedAddCommGroup V] [NormedSpace k V]
    (H : Subgroup G) [H.FiniteIndex] (hH : IsOpen (H : Set G)) (K : G → V) (hK : ContinuousOn K H) (hc : ∀ g ∈ H, ∃ c : k, c ≠ 0 ∧ ∀ h ∈ H, K (g * h) = K g + c • K h) (T : Finset G) :
    ∃ S : Finset V, S.card ≤ T.card * H.relIndex (Subgroup.closure (T : Set G)).topologicalClosure ∧ ∀ g ∈ (Subgroup.closure (T : Set G)).topologicalClosure, g ∈ H → K g ∈ Submodule.span k (S : Set V) := by
  classical
  obtain ⟨S, s1, s2⟩ := Group.rank_spec (H.subgroupOf (Subgroup.closure (T : Set G)))
  refine ⟨S.image fun x => K x.1.1, Finset.card_image_le.trans ?_, fun g m o => ?_⟩
  · rw [s1, mul_comm]
    exact (Subgroup.rank_le_index_mul_rank _).trans (Nat.mul_le_mul (Subgroup.relIndex_le_of_le_right (Subgroup.le_topologicalClosure _) Subgroup.FiniteIndex.index_ne_zero) (Subgroup.rank_closure_finset_le_card T))
  have k1 : K 1 = 0 := by
    obtain ⟨c, c0, e⟩ := hc 1 H.one_mem
    simpa [c0] using e 1 H.one_mem
  have a : ∀ x : H.subgroupOf (Subgroup.closure (T : Set G)), K x.1.1 ∈ Submodule.span k ((S.image fun x => K x.1.1 : Finset V) : Set V) := fun x => by
    induction (show x ∈ Subgroup.closure (S : Set _) from s2 ▸ trivial) using Subgroup.closure_induction with
    | mem x h => exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
    | one => show K 1 ∈ _; rw [k1]; exact Submodule.zero_mem _
    | mul x y _ _ u v =>
      obtain ⟨c, -, e⟩ := hc x.1.1 x.2
      exact (e y.1.1 y.2 ▸ Submodule.add_mem _ u (Submodule.smul_mem _ c v) : K (x.1.1 * y.1.1) ∈ _)
    | inv x _ u =>
      obtain ⟨c, c0, e⟩ := hc x.1.1 x.2
      have := e (x.1.1)⁻¹ (H.inv_mem x.2)
      rw [mul_inv_cancel, k1, eq_comm, add_eq_zero_iff_neg_eq] at this
      refine (Submodule.smul_mem_iff _ c0).1 ?_
      show c • K (x.1.1)⁻¹ ∈ _
      rw [← this]
      exact Submodule.neg_mem _ u
  have := ((hK g o).mono Set.inter_subset_left).mem_closure_image (hH.inter_closure ⟨o, m⟩)
  exact (Submodule.closed_of_finiteDimensional _).closure_subset_iff.2 (by rintro _ ⟨x, ⟨u, v⟩, rfl⟩; exact a ⟨⟨x, v⟩, u⟩) this
theorem finitelyGeneratedKummerSpan_holds : FinitelyGeneratedKummerSpan := fun l _ F Ω _ _ _ _ _ f hf M _ _ a T B hB => by
  subst hB
  have : IsGalois F Ω := {}
  have ho := M.fixingSubgroup_isOpen
  have := Subgroup.quotient_finite_of_isOpen _ ho
  have : M.fixingSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  choose κ k1 k2 using hf.co
  have fx : ∀ g ∈ M.fixingSubgroup, ∀ x : M, g x = x := fun g m x => (M.mem_fixingSubgroup_iff g).1 m x x.2
  obtain ⟨S, s1, s2⟩ := exists_finset_span_on_closure (k := ℚ_[l]) M.fixingSubgroup ho (fun g (σ : M ≃ₐ[F] M) => κ (σ a) g) (continuousOn_pi.2 fun σ => (k1 _).mono fun g m => fx g m _)
    (fun g m => ⟨(cyclotomicCharacter Ω l g.toRingEquiv : ℤ_[l]), PadicInt.coe_ne_zero.2 (Units.ne_zero _), fun h o => funext fun σ => (k2 _ g (fx g m _)).2 h (fx h o _)⟩) T
  refine ((Submodule.finrank_mono (Submodule.span_le.2 ?_)).trans (finrank_span_finset_le_card S)).trans s1
  rintro _ ⟨g, m, o, c, rfl⟩
  rw [← funext fun σ : M ≃ₐ[F] M => (k2 _ g (fx g o (σ a))).1 c]
  exact s2 g m o
end ProPGrothendieck.Birational₂
