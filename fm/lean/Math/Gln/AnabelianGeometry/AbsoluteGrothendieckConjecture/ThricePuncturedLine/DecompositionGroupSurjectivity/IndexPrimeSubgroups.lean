import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroupSurjectivity.Defs

namespace AbsoluteGrothendieck.ThricePuncturedLine
open scoped Pointwise

theorem on_fin {Q : Type} [Group Q] [Finite Q] {l : ℕ} [hl : Fact l.Prime] (hQ : IsPGroup l Q) {S : Subgroup Q}
    (hS : S ≠ ⊤) : ∃ M : Subgroup Q, M.Normal ∧ S ≤ M ∧ M.index = l := by
  obtain ⟨M, hM, hSM⟩ := (eq_top_or_exists_le_coatom S).resolve_left hS
  have := hQ.isNilpotent
  have hn : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent hM
  refine ⟨M, hn, hSM, ?_⟩
  obtain ⟨k, hk⟩ := hQ.index M
  have hd : l ∣ Nat.card (Q ⧸ M) := by
    rw [← Subgroup.index, hk]
    refine dvd_pow_self l ?_
    rintro rfl
    exact hM.1 (Subgroup.index_eq_one.1 (by simpa using hk))
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l hd
  have h1 : M < (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    refine lt_of_le_of_ne (fun z hz => ?_) fun h => ?_
    · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff z).2 hz]
      exact Subgroup.one_mem _
    · have h2 : y ∈ M := by rw [h]; exact Subgroup.mem_zpowers _
      rw [(QuotientGroup.eq_one_iff y).2 h2, orderOf_one] at hx
      exact hl.out.one_lt.ne hx
  have h3 : Subgroup.zpowers x = ⊤ := by
    refine top_le_iff.1 fun z _ => ?_
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective z
    have : y ∈ (Subgroup.zpowers x).comap (QuotientGroup.mk' M) := by rw [hM.2 _ h1]; trivial
    exact this
  rw [Subgroup.index, ← hx, ← Nat.card_zpowers, h3, Subgroup.card_top]

theorem exists_normal_index_prime_of_index_prime_pow {G : Type} [Group G] {l a : ℕ} [hl : Fact l.Prime] {V S : Subgroup G} [V.Normal]
    (hV : V.index = l ^ a) (hVS : V ≤ S) (hS : S ≠ ⊤) : ∃ M : Subgroup G, M.Normal ∧ S ≤ M ∧ M.index = l := by
  have : Finite (G ⧸ V) := Nat.finite_of_card_ne_zero (by
    rw [← Subgroup.index, hV]; exact pow_ne_zero _ hl.out.ne_zero)
  have hs := QuotientGroup.mk'_surjective V
  obtain ⟨M, h1, h2, h3⟩ := on_fin (l := l) (Q := G ⧸ V) (IsPGroup.of_card hV)
    (S := S.map (QuotientGroup.mk' V)) fun h => hS (by
      have h4 := Subgroup.comap_map_eq_self (f := QuotientGroup.mk' V) (H := S) (by rwa [QuotientGroup.ker_mk'])
      rw [← h4, h, Subgroup.comap_top])
  exact ⟨M.comap (QuotientGroup.mk' V), h1.comap _, Subgroup.map_le_iff_le_comap.1 h2,
    by rw [Subgroup.index_comap_of_surjective _ hs, h3]⟩

theorem on_top {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {D N : Subgroup G} [N.Normal] (hD : IsClosed (D : Set G))
    (hN : IsClosed (N : Set G)) (h : ∀ V : Subgroup G, V.Normal → IsOpen (V : Set G) → N ≤ V → D ⊔ V = ⊤) :
    D ⊔ N = ⊤ := by
  refine top_le_iff.1 fun g _ => ?_
  by_contra hg
  have hc : IsClosed ((D ⊔ N : Subgroup G) : Set G) := by
    rw [Subgroup.mul_normal]
    exact (hD.isCompact.mul hN.isCompact).isClosed
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun u : G => g * u) ⁻¹' ((D ⊔ N : Subgroup G) : Set G)ᶜ)
    (hc.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using hg)
  have h1 := h (N ⊔ U.toSubgroup) inferInstance (Subgroup.isOpen_mono le_sup_right U.isOpen) le_sup_left
  rw [← sup_assoc] at h1
  have h2 : g ∈ ((D ⊔ N ⊔ U.toSubgroup : Subgroup G) : Set G) := by rw [h1]; trivial
  rw [Subgroup.mul_normal] at h2
  obtain ⟨x, hx, u, hu, rfl⟩ := h2
  exact hU (U.toSubgroup.inv_mem hu) (by simpa using hx)

theorem on_Dcl {k : Type} [Field k] (O : ValuationSubring (AbsoluteGrothendieck.LocalLinesDensityOne.Kb k)) :
    IsClosed (Dec O : Set (AbsoluteGrothendieck.LocalLinesDensityOne.AbsGaloisGroup₂ k)) := by
  refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun σ hσ => ?_)
  obtain ⟨z, hz⟩ := not_forall.1 hσ
  refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer (AbsoluteGrothendieck.LocalLinesDensityOne.AbsGaloisGroup₂ k) z : Set (AbsoluteGrothendieck.LocalLinesDensityOne.AbsGaloisGroup₂ k)), fun τ hτ h => hz ?_,
    (stabilizer_isOpen_of_isIntegral z).preimage (continuous_const.mul continuous_id), by simp⟩
  have h1 : σ⁻¹ (τ z) = z := hτ
  have h2 : τ z = σ z := by rw [← σ.apply_symm_apply (τ z)]; exact congrArg σ h1
  rw [← h2]
  exact h z

end AbsoluteGrothendieck.ThricePuncturedLine
