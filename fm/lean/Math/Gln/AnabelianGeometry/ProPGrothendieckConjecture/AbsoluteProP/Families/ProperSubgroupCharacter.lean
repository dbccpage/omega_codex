import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
theorem exists_hom_zmod_le_ker_of_ne_top (p : ℕ) [Fact p.Prime] (P : Type) [Group P] [Finite P] (g : IsPGroup p P) (F : Subgroup P) (n : F ≠ ⊤) : ∃ f : P →* Multiplicative (ZMod p), F ≤ f.ker ∧ f.ker ≠ ⊤ := by
  obtain ⟨M, c, l⟩ := (eq_top_or_exists_le_coatom F).resolve_left n
  have := g.isNilpotent
  have : M.Normal := Subgroup.NormalizerCondition.normal_of_coatom M normalizerCondition_of_isNilpotent c
  have : Nontrivial (P ⧸ M) := QuotientGroup.nontrivial_iff.2 c.1
  obtain ⟨k, k0, e⟩ := (g.to_quotient M).nontrivial_iff_card.1 this
  obtain ⟨y, o⟩ := exists_prime_orderOf_dvd_card' (G := P ⧸ M) p (e ▸ dvd_pow_self p k0.ne')
  have t : (Subgroup.zpowers y).comap (QuotientGroup.mk' M) = ⊤ := c.2 _ (lt_of_le_of_ne (fun x m => by
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 m]; exact one_mem _) fun z => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      rw [(QuotientGroup.eq_one_iff x).2 (z.ge (Subgroup.mem_zpowers _)), orderOf_one] at o
      exact (Fact.out : p.Prime).ne_one o.symm)
  have q : Nat.card (P ⧸ M) = p := by
    rw [← o]
    refine (orderOf_eq_card_of_forall_mem_zpowers fun x => ?_).symm
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact t.ge (Subgroup.mem_top x)
  let i : (P ⧸ M) ≃* Multiplicative (ZMod p) := mulEquivOfPrimeCardEq q (by simp)
  have k : (i.toMonoidHom.comp (QuotientGroup.mk' M)).ker = M := Subgroup.ext fun x => by simp
  exact ⟨_, k.symm ▸ l, k.symm ▸ c.1⟩
theorem hallAutomorphismTheorem_holds : HallAutomorphismTheorem := fun p _ P _ _ H g a => by
  classical
  refine IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {l} lp d => by_contra fun n => ?_)
  have := Fact.mk lp
  obtain ⟨h, o⟩ := exists_prime_orderOf_dvd_card' (G := H) l d
  have e : h.1.toMonoidHom.eqLocus (.id P) = ⊤ := by_contra fun t => by
    obtain ⟨f, u, v⟩ := exists_hom_zmod_le_ker_of_ne_top p P g _ t
    refine v (eq_top_iff.2 fun x _ => ?_)
    have := Fintype.ofFinite P
    obtain ⟨k, c⟩ := IsPGroup.iff_card.1 (g.to_subgroup f.ker)
    have c' : Fintype.card {y // f y = f x} = p ^ k := by
      rw [← c, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr ((Equiv.mulLeft x).subtypeEquiv fun y => by simp).symm
    have w : MulAut.toPerm P h.1 ^ l ^ 1 = 1 := by rw [pow_one, ← map_pow, ← Subgroup.coe_pow, ← o, pow_orderOf_eq_one, Subgroup.coe_one, map_one]
    obtain ⟨y, z⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := l) (n := 1) (σ := (MulAut.toPerm P h.1).subtypePerm (p := fun y => f y = f x) fun y => by rw [← a h h.2 f y]; rfl)
      (c' ▸ fun b => n ((Nat.prime_dvd_prime_iff_eq lp Fact.out).1 (lp.dvd_of_dvd_pow b))) (by rw [Equiv.Perm.subtypePerm_pow]; ext y; simp only [w]; rfl)
    exact y.2.symm.trans (u (congrArg Subtype.val z))
  have : h = 1 := Subtype.ext (MulEquiv.ext fun x => e.ge (Subgroup.mem_top x))
  rw [this, orderOf_one] at o
  exact lp.ne_one o.symm
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
