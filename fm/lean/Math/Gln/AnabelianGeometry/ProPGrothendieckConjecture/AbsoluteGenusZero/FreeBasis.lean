import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative
theorem exists_ne_one_hom_zmod_trivial_on (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (d : IsPGroup p G) (H : Subgroup G) (h : H ≠ ⊤) :
    ∃ φ : G →* Multiplicative (ZMod p), φ ≠ 1 ∧ ∀ g ∈ H, φ g = 1 := by
  obtain ⟨M, m, l⟩ := (eq_top_or_exists_le_coatom H).resolve_left h
  have := d.isNilpotent
  have n : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent m
  have : Nontrivial (G ⧸ M) := QuotientGroup.nontrivial_iff.2 m.1
  obtain ⟨k, k0, e⟩ := (d.to_quotient M).nontrivial_iff_card.1 this
  obtain ⟨g, o⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ M) p (e ▸ dvd_pow_self p k0.ne')
  have z : Subgroup.zpowers g = ⊤ := by
    refine Subgroup.comap_injective (QuotientGroup.mk'_surjective M) (m.2 _ (lt_of_le_of_ne (fun a b => ?_) fun q => ?_))
    · rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff a).2 b]; exact one_mem _
    · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective g
      have : a ∈ M := q ▸ Subgroup.mem_zpowers _
      rw [(QuotientGroup.eq_one_iff a).2 this, orderOf_one] at o
      exact (Fact.out : p.Prime).ne_one o.symm
  have c : Nat.card (G ⧸ M) = p := by rw [← o, ← Nat.card_zpowers, z, Subgroup.card_top]
  let i := mulEquivOfPrimeCardEq (G' := Multiplicative (ZMod p)) c (by simp)
  refine ⟨i.toMonoidHom.comp (QuotientGroup.mk' M), fun q => m.1 (eq_top_iff.2 fun a _ => ?_), fun a b => by simp [(QuotientGroup.eq_one_iff a).2 (l b)]⟩
  simpa using DFunLike.congr_fun q a
theorem freeBasisChange_holds : FreeBasisChange := by
  intro p _ P I J _ _ _ _ O x y fx c m u
  refine ⟨m, fun D _ _ d => ?_⟩
  let A := {t : O →* D // IsLocallyConstant t}
  let ev : A → J → D := fun t j => t.1 ⟨y j, m j⟩
  have inj : Function.Injective ev := fun s t e => by
    let f := s.1.prod t.1
    have pg : IsPGroup p (D × D) := fun g => by
      obtain ⟨a, ea⟩ := d g.1
      obtain ⟨b, eb⟩ := d g.2
      exact ⟨a + b, Prod.ext (by simp [pow_add, pow_mul, ea]) (by simp [pow_add, pow_mul', eb])⟩
    by_contra ne
    obtain ⟨φ, n, k⟩ := exists_ne_one_hom_zmod_trivial_on p f.range (pg.to_subgroup _) (((MonoidHom.fst D D).eqLocus (MonoidHom.snd D D)).subgroupOf _) fun q =>
      ne (Subtype.ext (MonoidHom.ext fun z => q.ge (Subgroup.mem_top (f.rangeRestrict z))))
    have lc : IsLocallyConstant f.rangeRestrict := IsLocallyConstant.desc _ Subtype.val (s.2.prodMk t.2) Subtype.val_injective
    have := u (φ.comp f.rangeRestrict) (lc.comp φ) fun j z q => k _ (by
      obtain rfl : z = ⟨y j, m j⟩ := Subtype.ext q
      exact congrFun e j)
    refine n (MonoidHom.ext fun g => ?_)
    obtain ⟨z, rfl⟩ := f.rangeRestrict_surjective g
    exact DFunLike.congr_fun this z
  have sur : Function.Surjective fun (t : A) i => t.1 ⟨x i, fx.1 i⟩ := fun v => by
    obtain ⟨t, ⟨a, b⟩, -⟩ := fx.2 D d v
    exact ⟨⟨t, a⟩, funext fun i => b i _ rfl⟩
  have : Finite A := Finite.of_injective _ inj
  have bij : Function.Bijective ev := inj.bijective_of_nat_card_le (le_trans (by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := I), Nat.card_eq_fintype_card (α := J)]
    exact Nat.pow_le_pow_right Nat.card_pos c) (Nat.card_le_card_of_surjective _ sur))
  intro v
  obtain ⟨t, e⟩ := bij.2 v
  refine ⟨t.1, ⟨t.2, fun j z q => ?_⟩, fun s h => congrArg Subtype.val (inj (a₁ := ⟨s, h.1⟩) ((funext fun j => h.2 j _ rfl).trans e.symm))⟩
  obtain rfl : z = ⟨y j, m j⟩ := Subtype.ext q
  exact congrFun e j
theorem isFreeProPOn_int_one (p : ℕ) : IsFreeProPOn p (⊤ : Subgroup (Multiplicative ℤ)) fun _ : Unit => ofAdd 1 := by
  refine ⟨fun _ => trivial, fun D _ _ _ v => ⟨(zpowersHom D (v ())).comp (Subgroup.subtype _), ⟨IsLocallyConstant.of_discrete _, fun _ y q => by simp [q]⟩, fun t h => MonoidHom.ext fun z => ?_⟩⟩
  have : z = (⟨ofAdd 1, trivial⟩ : (⊤ : Subgroup (Multiplicative ℤ))) ^ z.1.toAdd := Subtype.ext (by simp [← ofAdd_zsmul])
  rw [this, map_zpow, map_zpow, h.2 () _ rfl]
  simp
theorem isFreeProPOn_int_succ (p : ℕ) [Fact p.Prime] : IsFreeProPOn p (⊤ : Subgroup (Multiplicative ℤ)) fun _ : Unit => ofAdd 1 ^ (p + 1) := by
  refine freeBasisChange_holds p _ Unit Unit ⊤ _ _ (isFreeProPOn_int_one p) le_rfl (fun _ => trivial) fun t l h => ?_
  have pp : ∀ a : Multiplicative (ZMod p), a ^ p = 1 := fun a => by simpa using pow_card_eq_one' (x := a)
  refine ((isFreeProPOn_int_one p).2 _ (fun a => ⟨1, by simpa using pp a⟩) 1).unique ⟨l, fun _ z q => ?_⟩ ⟨IsLocallyConstant.of_discrete _, fun _ _ _ => rfl⟩
  have := h () (z ^ (p + 1)) (by simp [q])
  rwa [map_pow, pow_succ, pp, one_mul] at this
end ProPGrothendieck.AbsoluteGenusZero
