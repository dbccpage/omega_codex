import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
theorem isEmpty_ringEquiv_rat_of_fg_finite_index {F Ω : Type} [Field F] [CharZero F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (T : Finset (Ω ≃ₐ[F] Ω))
    (h : (Subgroup.closure (T : Set (Ω ≃ₐ[F] Ω))).topologicalClosure.index ≠ 0) : IsEmpty (F ≃+* ℚ) := ⟨fun e => by
  have := IsAlgClosure.isAlgClosed F (K := Ω)
  have := (index_ne_zero_iff_finite).1 h
  choose r hr using fun q : Nat.Primes => IsAlgClosed.exists_eq_mul_self ((q : ℕ) : Ω)
  let u : T ⊕ _ ⧸ (Subgroup.closure (T : Set (Ω ≃ₐ[F] Ω))).topologicalClosure → Ω ≃ₐ[F] Ω := Sum.elim (·.1) Quotient.out
  obtain ⟨q, q', n, k⟩ := Finite.exists_ne_map_eq_of_infinite fun q i => u i (r q) = r q
  have s : ∀ (g : Ω ≃ₐ[F] Ω) q, g (r q) = r q ∨ g (r q) = -r q := fun g q => mul_self_eq_mul_self_iff.1 (by rw [← map_mul, ← hr, map_natCast])
  let S := MulAction.stabilizer (Ω ≃ₐ[F] Ω) (r q * r q')
  have m : ∀ i, u i ∈ S := fun i => show u i _ = _ by
    have := iff_of_eq (congrFun k i)
    by_cases o : u i (r q) = r q
    · rw [map_mul, o, this.1 o]
    · rw [map_mul, (s _ q).resolve_left o, (s _ q').resolve_left (mt this.2 o), neg_mul_neg]
  have le := topologicalClosure_minimal _ ((Subgroup.closure_le S).2 fun t o => m (.inl ⟨t, o⟩)) (S.isClosed_of_isOpen (stabilizer_isOpen_of_isIntegral _))
  obtain ⟨c, hc⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := F) (r q * r q')).2 fun g => by
    obtain ⟨b, e⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.closure (T : Set (Ω ≃ₐ[F] Ω))).topologicalClosure g
    exact (S.mul_mem_cancel_right (le b.2)).1 (e ▸ m (.inr g))
  replace hc : algebraMap F Ω c = _ := hc
  have : ((q * q' : ℕ) : F) = c * c := (algebraMap F Ω).injective (by rw [map_mul, hc, map_natCast, Nat.cast_mul, hr q, hr q']; ring)
  obtain ⟨d, hd⟩ := Rat.isSquare_natCast_iff.1 ⟨e c, by rw [← map_mul, ← this, map_natCast]⟩
  have := (Nat.squarefree_mul ((Nat.coprime_primes q.2 q'.2).2 fun o => n (Subtype.ext o))).2 ⟨q.2.squarefree, q'.2.squarefree⟩ d hd.symm.dvd
  rw [Nat.isUnit_iff.1 this] at hd
  exact q.2.one_lt.ne' (Nat.eq_one_of_mul_eq_one_right hd)⟩
theorem finitelyGeneratedSubnormal_of_kummerSpan (kf : KummerCharacterExists₂) (k0 : K0) (kv : SubnormalKummerSpanBound) (kr : FinitelyGeneratedKummerSpan) : FinitelyGeneratedSubnormalStatement := by
  intro l _ F Ω _ _ _ _ _ ba n T B hB sn
  obtain ⟨f, hf⟩ := kf l F Ω
  refine B.bot_or_exists_ne_one.imp_right fun ⟨s, hs, s1⟩ => (fun h => ⟨h, isEmpty_ringEquiv_rat_of_fg_finite_index T (hB ▸ h)⟩) fun h => ?_
  have := index_eq_zero_iff_infinite.1 h
  have cl : IsClosed (B : Set (Ω ≃ₐ[F] Ω)) := hB ▸ isClosed_topologicalClosure _
  let x : Fin (2 * T.card + 1) → Ω ≃ₐ[F] Ω := fun i => (Infinite.natEmbedding (_ ⧸ B) i).out
  have ev : ∀ᶠ g in nhds (1 : Ω ≃ₐ[F] Ω), g ≠ s ∧ ∀ i j, i ≠ j → (x i)⁻¹ * x j * g⁻¹ ∉ B := (eventually_ne_nhds s1.symm).and (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => Filter.eventually_imp_distrib_left.2 fun o =>
    (cl.isOpen_compl.preimage (f := fun g => (x i)⁻¹ * x j * g⁻¹) (by fun_prop)).mem_nhds fun m => o (by
      beta_reduce at m
      rw [inv_one, mul_one, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at m
      exact Fin.ext ((Infinite.natEmbedding _).injective m)))
  obtain ⟨M, _, _, hM⟩ := (krullTopology_mem_nhds_one_iff_of_normal F Ω _).1 ev
  have : IsGalois F M := {}
  have := (InfiniteGalois.normal_iff_isGalois M).2 this
  obtain ⟨a, a0, ha⟩ := k0 l F Ω f hf M ba
  have h1 := (kv l F Ω f hf M a n B a0 ha sn s hs fun o => (hM o).1 rfl).1
  have h2 := kr l F Ω f hf M a T B hB
  have h3 := relIndex_mul_index (le_sup_right : M.fixingSubgroup ≤ B ⊔ _)
  rw [relIndex_sup_right, ← finrank_eq_fixingSubgroup_index, ← IsGalois.card_aut_eq_finrank] at h3
  have p := h3 ▸ Nat.card_pos (α := M ≃ₐ[F] M)
  have := index_ne_zero_iff_finite.1 (Nat.pos_of_mul_pos_left p).ne'
  have h4 := Nat.card_le_card_of_injective (fun i => (x i : _ ⧸ (B ⊔ M.fixingSubgroup))) fun i j o => by_contra fun q => by
    obtain ⟨b, hb, g, hg, e⟩ := mem_sup_of_normal_right.1 (QuotientGroup.eq.1 o)
    exact (hM hg).2 i j q (by rwa [← e, mul_inv_cancel_right])
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, ← index_eq_card] at h4
  have := Nat.pos_of_mul_pos_right p
  nlinarith [Nat.mul_le_mul_left (M.fixingSubgroup.relIndex B) h4]
end ProPGrothendieck.Birational₂
