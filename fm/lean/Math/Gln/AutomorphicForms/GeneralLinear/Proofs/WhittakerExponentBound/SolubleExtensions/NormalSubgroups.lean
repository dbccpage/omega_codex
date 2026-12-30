import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.PrimeDegreeExtensions

namespace GeneralLinearForms.Proofs₂.SolubleNormalSubgroups

theorem ex_norm (G : Type) [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] :
    ∃ N : Subgroup G, N.Normal ∧ N.index.Prime := by
  obtain ⟨N, hN, le⟩ := (eq_top_or_exists_le_coatom (commutator G)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial G).ne
  have n : N.Normal := Subgroup.Normal.of_commutator_le G le
  refine ⟨N, n, ?_⟩
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd (mt Subgroup.index_eq_one.1 hN.1)
  have := Fact.mk pp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ N) p hp
  have h1 : (Subgroup.zpowers g).comap (QuotientGroup.mk' N) = ⊤ := hN.2 _ (lt_of_le_of_ne
    (fun x hx => by rw [Subgroup.mem_comap, show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).2 hx]; exact one_mem _)
    fun h => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N g
      have hx : x ∈ N := h.ge (Subgroup.mem_zpowers _)
      rw [show QuotientGroup.mk' N x = 1 from (QuotientGroup.eq_one_iff x).2 hx, orderOf_one] at hg
      exact pp.ne_one hg.symm)
  have h2 : Subgroup.zpowers g = ⊤ := Subgroup.comap_injective (QuotientGroup.mk'_surjective N) (h1.trans (Subgroup.comap_top _).symm)
  rwa [Subgroup.index, ← orderOf_eq_card_of_zpowers_eq_top h2, hg]

theorem main : GeneralLinearForms.WhittakerExponentBound.St_sol := by
  intro 𝒯 hP
  have : ∀ (n : ℕ) (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] [IsGalois k K],
      Module.finrank k K = n → Group.IsSolvable Gal(K/k) → 𝒯 k → 𝒯 K := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro k K _ _ _ _ _ _ hn hs hk
    rcases subsingleton_or_nontrivial Gal(K/k) with h | h
    · exact hP k K (.inl (by rw [← IsGalois.card_aut_eq_finrank]; exact Nat.card_unique)) hk
    obtain ⟨N, nN, pN⟩ := ex_norm Gal(K/k)
    let M := IntermediateField.fixedField N
    have : IsGalois k M := IsGalois.of_fixedField_normal_subgroup N
    have e1 := Module.finrank_mul_finrank k M K
    have p0 : 0 < Module.finrank M K := Module.finrank_pos
    have e2 : Module.finrank k M = N.index := Nat.eq_of_mul_eq_mul_right p0 (by
      rw [e1, IntermediateField.finrank_fixedField_eq_card, N.index_mul_card, IsGalois.card_aut_eq_finrank])
    refine ih _ ?_ M K rfl ?_ (hP k M (.inr (e2 ▸ pN)) hk)
    · have := pN.two_le
      nlinarith
    · exact Group.isSolvable_of_surjective (f := (IntermediateField.subgroupEquivAlgEquiv N).toMonoidHom)
        (IntermediateField.subgroupEquivAlgEquiv N).surjective
  exact fun k K _ _ _ _ _ _ => this _ k K rfl

end GeneralLinearForms.Proofs₂.SolubleNormalSubgroups
