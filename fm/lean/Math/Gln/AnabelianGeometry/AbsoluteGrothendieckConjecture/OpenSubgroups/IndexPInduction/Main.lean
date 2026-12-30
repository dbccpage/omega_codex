import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP

variable {p : ℕ} [hp : Fact p.Prime]

theorem finite_step {Q : Type*} [Group Q] [Finite Q] (hQ : IsPGroup p Q) (W : Subgroup Q)
    (hW : W ≠ ⊤) : ∃ K : Subgroup Q, K.Normal ∧ K.index = p ∧ W ≤ K := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hQ
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup W)
  have hdvd : p ^ a ∣ p ^ m := by
    rw [← ha, ← hm]; exact Subgroup.card_subgroup_dvd_card W
  have ham : a ≤ m := (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd
  have ham' : a < m := by
    rcases lt_or_eq_of_le ham with h | h
    · exact h
    · exact absurd (Subgroup.eq_top_of_card_eq W (by rw [ha, hm, h])) hW
  obtain ⟨K, hK, hWK⟩ := Sylow.exists_subgroup_card_pow_prime_le p
    (n := a) (m := m - 1) (by rw [hm]; exact Nat.pow_dvd_pow p (Nat.sub_le m 1)) W ha (by omega)
  have hidx : K.index = p := by
    have h1 := K.index_mul_card
    rw [hK, hm] at h1
    have h2 : p ^ m = p * p ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h2] at h1
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos _) h1
  refine ⟨K, Subgroup.normal_of_index_eq_minFac_card ?_, hidx, hWK⟩
  rw [hidx, hm, Nat.Prime.pow_minFac hp.out (by omega)]

theorem exists_indexPKernel_ge_of_proper_open {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (hF : ProP p F) (U V : Subgroup F) (hV : IsOpen (V : Set F)) (hVU : V ≤ U) (hne : ¬ U ≤ V) :
    ∃ U' : Subgroup F, V ≤ U' ∧ IsIndexPKernel p U U' ∧ U'.relIndex U = p := by
  classical
  have hVc : IsClosed (V : Set F) := V.isClosed_of_isOpen hV
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed hVc)
  obtain ⟨n, hn⟩ := hF V.normalCore hNo (Subgroup.normalCore_normal V)
  have hNV : V.normalCore ≤ V := V.normalCore_le
  let N' : Subgroup U := V.normalCore.subgroupOf U
  have : N'.Normal := (Subgroup.normalCore_normal V).subgroupOf U
  have hcard : Nat.card (U ⧸ N') ∣ p ^ n := by
    rw [← hn]; exact Subgroup.relIndex_dvd_index_of_le (hNV.trans hVU)
  have : Finite (U ⧸ N') :=
    Nat.finite_of_card_ne_zero (fun h => by rw [h, zero_dvd_iff] at hcard; exact pow_ne_zero n hp.out.ne_zero hcard)
  have hQ : IsPGroup p (U ⧸ N') := IsPGroup.of_card_dvd_pow hcard
  let W : Subgroup (U ⧸ N') := (V.subgroupOf U).map (QuotientGroup.mk' N')
  have hW : W ≠ ⊤ := by
    intro h
    apply hne
    intro u hu
    have hmem : QuotientGroup.mk' N' (⟨u, hu⟩ : U) ∈ W := h ▸ Subgroup.mem_top _
    obtain ⟨v, hv, hvu⟩ := Subgroup.mem_map.mp hmem
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hvu
    have h2 : ((v⁻¹ * ⟨u, hu⟩ : U) : F) ∈ V := hNV (Subgroup.mem_subgroupOf.mp hvu)
    have h1 : (v : F) ∈ V := Subgroup.mem_subgroupOf.mp hv
    have h3 := V.mul_mem h1 h2
    simpa using h3
  obtain ⟨K, hKn, hKi, hWK⟩ := finite_step hQ W hW
  have hcK : Nat.card ((U ⧸ N') ⧸ K) = p := hKi
  have hcZ : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  let e : (U ⧸ N') ⧸ K ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq hcK hcZ
  let ch : U →* Multiplicative (ZMod p) :=
    e.toMonoidHom.comp ((QuotientGroup.mk' K).comp (QuotientGroup.mk' N'))
  have hch : ∀ x : U, ch x = 1 ↔ QuotientGroup.mk' N' x ∈ K := by
    intro x
    change e (QuotientGroup.mk' K (QuotientGroup.mk' N' x)) = 1 ↔ _
    rw [MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have hN'o : IsOpen (N' : Set U) := hNo.preimage continuous_subtype_val
  have : DiscreteTopology (U ⧸ N') := QuotientGroup.discreteTopology hN'o
  refine ⟨(K.comap (QuotientGroup.mk' N')).map U.subtype, ?_, ⟨Subgroup.map_subtype_le _, ch, ?_, ?_, ?_⟩, ?_⟩
  · intro v hv
    have hvU : v ∈ U := hVU hv
    refine Subgroup.mem_map.mpr ⟨⟨v, hvU⟩, ?_, rfl⟩
    rw [Subgroup.mem_comap]
    exact hWK (Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.mpr hv))
  · exact (IsLocallyConstant.of_discrete
      (fun q : U ⧸ N' => e (QuotientGroup.mk' K q))).comp_continuous QuotientGroup.continuous_mk
  · exact e.surjective.comp ((QuotientGroup.mk'_surjective K).comp (QuotientGroup.mk'_surjective N'))
  · intro x
    rw [hch x]
    constructor
    · intro h
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp h
      have : y = x := Subtype.ext hyx
      rw [← this]; exact hy
    · intro h
      exact Subgroup.mem_map.mpr ⟨x, h, rfl⟩
  · unfold Subgroup.relIndex
    rw [← Subgroup.comap_subtype, Subgroup.comap_map_eq_self_of_injective U.subtype_injective,
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N')]
    exact hKi

theorem openSubgroupIndexPInduction_holds : AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.OpenSubgroupIndexPInduction p := by
  intro F _ _ _ _ _ _ hF Pr hTop hStep V hV
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have key : ∀ k, ∀ U : Subgroup F, IsOpen (U : Set F) → Pr U → V ≤ U → V.relIndex U = k →
      Pr V := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro U hU hPU hVU hk
      by_cases hUV : U ≤ V
      · have hEq : V = U := le_antisymm hVU hUV
        rw [hEq]; exact hPU
      · obtain ⟨U', hVU', hI, hr⟩ := exists_indexPKernel_ge_of_proper_open hF U V hV hVU hUV
        have hU'o : IsOpen (U' : Set F) := Subgroup.isOpen_mono hVU' hV
        refine ih _ ?_ U' hU'o (hStep U U' hU hPU hI) hVU' rfl
        have hmul := Subgroup.relIndex_mul_relIndex V U' U hVU' hI.1
        rw [hr] at hmul
        have h0 : V.relIndex U ≠ 0 := by
          intro h
          have hd := Subgroup.relIndex_dvd_index_of_le hVU
          rw [h, zero_dvd_iff] at hd
          exact Subgroup.FiniteIndex.index_ne_zero hd
        have hp2 := hp.out.two_le
        have hx : 0 < V.relIndex U' := by
          rcases Nat.eq_zero_or_pos (V.relIndex U') with h | h
          · rw [h, zero_mul] at hmul; exact absurd hmul.symm h0
          · exact h
        rw [← hk, ← hmul]
        nlinarith
  exact key _ ⊤ (by simp) hTop le_top rfl

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.IndexPInduction
