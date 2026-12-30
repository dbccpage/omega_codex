import Mathlib
set_option autoImplicit false
namespace ArtinGaloisProofs.layerMult

def IsNormalOfPrimeIndex {G : Type} [Group G] (A B : Subgroup G) : Prop :=
  A ≤ B ∧ (A.subgroupOf B).Normal ∧ (A.relIndex B).Prime

theorem exists_pstep {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (K : Subgroup G) (hK : K ≠ ⊤) :
    ∃ K' : Subgroup G, IsNormalOfPrimeIndex K K' ∧ K'.index < K.index := by
  have hlt : K < Subgroup.normalizer (K : Set G) :=
    Group.normalizerCondition_of_isNilpotent K (lt_top_iff_ne_top.2 hK)
  set N := Subgroup.normalizer (K : Set G) with hNdef
  have hKN : K ≤ N := hlt.le
  set K0 : Subgroup N := K.subgroupOf N with hK0
  have : K0.Normal := Subgroup.normal_in_normalizer
  obtain ⟨y, hyN, hyK⟩ := SetLike.exists_of_lt hlt
  have hne : Nat.card (N ⧸ K0) ≠ 1 := by
    intro h1
    have : Subsingleton (N ⧸ K0) := (Nat.card_eq_one_iff_unique.1 h1).1
    have : (QuotientGroup.mk (⟨y, hyN⟩ : N) : N ⧸ K0) = 1 := Subsingleton.elim _ _
    rw [QuotientGroup.eq_one_iff] at this
    exact hyK this
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N ⧸ K0) p hpd
  set P : Subgroup (N ⧸ K0) := Subgroup.zpowers x with hP
  set K1 : Subgroup N := P.comap (QuotientGroup.mk' K0) with hK1
  have hsub : K ≤ K1.map N.subtype := fun k hk => ⟨⟨k, hKN hk⟩, by
      show QuotientGroup.mk' K0 ⟨k, hKN hk⟩ ∈ P
      rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).2 (show (⟨k, hKN hk⟩ : N) ∈ K.subgroupOf N from Subgroup.mem_subgroupOf.2 hk)]
      exact P.one_mem, rfl⟩
  have hidx : K.relIndex (K1.map N.subtype) = p := by
    rw [← Subgroup.relIndex_comap]
    have e1 : K.comap N.subtype = (⊥ : Subgroup (N ⧸ K0)).comap (QuotientGroup.mk' K0) := by
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']; rfl
    rw [e1, Subgroup.relIndex_comap, hK1,
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K0),
      Subgroup.relIndex_bot_left, hP, Nat.card_zpowers, hx]
  refine ⟨K1.map N.subtype, ⟨hsub, ?_, hidx ▸ hp⟩, ?_⟩
  · rw [Subgroup.normal_subgroupOf_iff hsub]
    rintro h g hh ⟨g', -, rfl⟩
    exact (Subgroup.mem_normalizer_iff.1 g'.2 h).1 hh
  · rw [← Subgroup.relIndex_mul_index hsub, hidx]
    have h0 : (K1.map N.subtype).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have h2 := hp.two_le
    calc (K1.map N.subtype).index = 1 * (K1.map N.subtype).index := (one_mul _).symm
      _ < p * (K1.map N.subtype).index := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero h0)

theorem chain_top {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (K : Subgroup G) :
    Relation.ReflTransGen IsNormalOfPrimeIndex K ⊤ := by
  induction hn : K.index using Nat.strong_induction_on generalizing K with
  | _ n ih =>
    by_cases hK : K = ⊤
    · subst hK; exact Relation.ReflTransGen.refl
    · obtain ⟨K', hs, hlt⟩ := exists_pstep K hK
      exact Relation.ReflTransGen.head hs (ih _ (hn ▸ hlt) K' rfl)

theorem pstep_pull {G Q : Type} [Group G] [Group Q] (S : Subgroup G) (f : S →* Q) (hf : Function.Surjective f)
    {A B : Subgroup Q} (h : IsNormalOfPrimeIndex A B) : IsNormalOfPrimeIndex ((A.comap f).map S.subtype) ((B.comap f).map S.subtype) := by
  obtain ⟨hAB, hn, hp⟩ := h
  have hle : (A.comap f).map S.subtype ≤ (B.comap f).map S.subtype := Subgroup.map_mono (Subgroup.comap_mono hAB)
  refine ⟨hle, ?_, ?_⟩
  · rw [Subgroup.normal_subgroupOf_iff hle]
    rintro h k ⟨h', hh', rfl⟩ ⟨k', hk', rfl⟩
    refine ⟨k' * h' * k'⁻¹, ?_, by simp⟩
    show f (k' * h' * k'⁻¹) ∈ A
    rw [map_mul, map_mul, map_inv]
    exact (Subgroup.normal_subgroupOf_iff hAB).1 hn _ _ hh' hk'
  · rw [Subgroup.relIndex_map_map_of_injective _ _ S.subtype_injective, Subgroup.relIndex_comap,
      Subgroup.map_comap_eq_self_of_surjective hf]
    exact hp

theorem chain_rel {G : Type} [Group G] (S N : Subgroup G) (hNS : N ≤ S) (hNn : (N.subgroupOf S).Normal)
    [Finite (S ⧸ N.subgroupOf S)] (m : ℕ) (hlcs : S.lowerCentralSeries m ≤ N) (K : Subgroup G) (hNK : N ≤ K)
    (hKS : K ≤ S) : Relation.ReflTransGen IsNormalOfPrimeIndex K S := by
  set N' := N.subgroupOf S
  set f : S →* S ⧸ N' := QuotientGroup.mk' N'
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N'
  have hnil : Group.IsNilpotent (S ⧸ N') := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨m, ?_⟩
    rw [← Subgroup.map_top_of_surjective f hf, ← Subgroup.map_lowerCentralSeries, eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : (x : G) ∈ N := hlcs (by rw [← Subgroup.top_subtype_lowerCentralSeries]; exact ⟨x, hx, rfl⟩)
    show (QuotientGroup.mk x : S ⧸ N') = 1
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hx')
  have hc := chain_top ((K.subgroupOf S).map f)
  have hg : ∀ {A B : Subgroup (S ⧸ N')}, IsNormalOfPrimeIndex A B →
      IsNormalOfPrimeIndex ((A.comap f).map S.subtype) ((B.comap f).map S.subtype) := fun h => pstep_pull S f hf h
  have hker : f.ker ≤ K.subgroupOf S := by
    rw [QuotientGroup.ker_mk']
    intro x hx
    exact Subgroup.mem_subgroupOf.2 (hNK (Subgroup.mem_subgroupOf.1 hx))
  have hK : (((K.subgroupOf S).map f).comap f).map S.subtype = K := by
    rw [Subgroup.comap_map_eq_self hker, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 hKS]
  have hS : ((⊤ : Subgroup (S ⧸ N')).comap f).map S.subtype = S := by
    rw [Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have key : ∀ {X : Subgroup (S ⧸ N')}, Relation.ReflTransGen IsNormalOfPrimeIndex ((K.subgroupOf S).map f) X →
      Relation.ReflTransGen IsNormalOfPrimeIndex ((((K.subgroupOf S).map f).comap f).map S.subtype) ((X.comap f).map S.subtype) := by
    intro X h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.tail (hg h)
  have := key hc
  rw [hK, hS] at this
  exact this

end ArtinGaloisProofs.layerMult
