import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.FieldAndLocalHypotheses
noncomputable section
namespace CMBaseChange

def BrN : Prop := ∀ (Γ : Type) [Group Γ] [Finite Γ], ∃ (I : Type) (_ : Fintype I) (n : I → ℤ)
  (H : I → Subgroup Γ) (χ : ∀ i, H i →* ℂˣ), (∀ i, Group.IsNilpotent (H i)) ∧
  ∀ g, ∑ i, (n i : ℂ) * SymmetricPowerDeduction.indChar (H i) (χ i) g = 1

variable {H : Type*} [Group H] [Finite H]

theorem nil_chain [Group.IsNilpotent H] (J : Subgroup H) (hJ : J ≠ ⊤) :
    ∃ J' : Subgroup H, J < J' ∧ (J.subgroupOf J').Normal ∧ (J.relIndex J').Prime := by
  have hlt : J < Subgroup.normalizer (J : Set H) :=
    Group.normalizerCondition_of_isNilpotent J (lt_top_iff_ne_top.2 hJ)
  let N := Subgroup.normalizer (J : Set H)
  let J0 : Subgroup N := J.subgroupOf N
  have hJN : J ≤ N := hlt.le
  have : J0.Normal := Subgroup.normal_in_normalizer
  have hne : Nontrivial (N ⧸ J0) := by
    rw [QuotientGroup.nontrivial_iff]
    intro e
    obtain ⟨x, hx, hnx⟩ := SetLike.exists_of_lt hlt
    exact hnx (Subgroup.mem_subgroupOf.1 (show (⟨x, hx⟩ : N) ∈ J0 from e ▸ Subgroup.mem_top _))
  obtain ⟨p, hp, hd⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (N ⧸ J0) :=
    ⟨_, Nat.minFac_prime Finite.one_lt_card.ne', Nat.minFac_dvd _⟩
  have := Fact.mk hp
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let K : Subgroup (N ⧸ J0) := Subgroup.zpowers x
  let K' : Subgroup N := K.comap (QuotientGroup.mk' J0)
  have hJK : J0 ≤ K' := fun a ha => by
    have : QuotientGroup.mk' J0 a = 1 := (QuotientGroup.eq_one_iff _).2 ha
    show _ ∈ K
    rw [this]; exact one_mem _
  have hmap : J0.map N.subtype = J := Subgroup.map_subgroupOf_eq_of_le hJN
  have hri : J0.relIndex K' = p := by
    have h1 := Subgroup.relIndex_mul_index hJK
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective J0),
      Subgroup.index_eq_card J0] at h1
    have h2 := K.card_mul_index
    have h3 : Nat.card K = p := by rw [Nat.card_zpowers, hx]
    rw [h3] at h2
    have h4 : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    exact Nat.eq_of_mul_eq_mul_right h4 (h1.trans h2.symm)
  refine ⟨K'.map N.subtype, ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (hmap ▸ Subgroup.map_mono hJK) fun e => ?_
    have : K' = J0 := Subgroup.map_injective N.subtype_injective (e.symm.trans hmap.symm)
    rw [this, Subgroup.relIndex_self] at hri
    exact hp.one_lt.ne hri
  · refine (Subgroup.normal_subgroupOf_iff_le_normalizer (hmap ▸ Subgroup.map_mono hJK)).2 ?_
    exact Subgroup.map_subtype_le K'
  · rw [← hmap, Subgroup.relIndex_map_map_of_injective _ _ N.subtype_injective, hri]
    exact hp

theorem nil_chain_up [Group.IsNilpotent H] (J : Subgroup H) (P : Subgroup H → Prop) (h0 : P J)
    (step : ∀ K K' : Subgroup H, J ≤ K → K < K' → (K.subgroupOf K').Normal →
      (K.relIndex K').Prime → P K → P K') : P ⊤ := by
  have : ∀ K : Subgroup H, J ≤ K → P K → P ⊤ := fun K => by
    induction K using WellFoundedGT.induction with | _ K ih => ?_
    intro hK hP
    by_cases e : K = ⊤
    · exact e ▸ hP
    obtain ⟨K', h1, h2, h3⟩ := nil_chain K e
    exact ih K' h1 (hK.trans h1.le) (step K K' hK h1 h2 h3 hP)
  exact this J le_rfl h0

theorem nil_chain_down [Group.IsNilpotent H] (J : Subgroup H) (P : Subgroup H → Prop) (h0 : P ⊤)
    (step : ∀ K K' : Subgroup H, J ≤ K → K < K' → (K.subgroupOf K').Normal →
      (K.relIndex K').Prime → P K' → P K) : P J := by
  have : ∀ K : Subgroup H, J ≤ K → P K := fun K => by
    induction K using WellFoundedGT.induction with | _ K ih => ?_
    intro hK
    by_cases e : K = ⊤
    · exact e ▸ h0
    obtain ⟨K', h1, h2, h3⟩ := nil_chain K e
    exact step K K' hK h1 h2 h3 (ih K' h1 (hK.trans h1.le))
  exact this J le_rfl

end CMBaseChange
