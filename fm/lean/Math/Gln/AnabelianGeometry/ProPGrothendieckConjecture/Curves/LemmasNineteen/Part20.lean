import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Subgroup Polynomial
open scoped Pointwise
section
variable {F E : Type} [Group F] [Field E] [MulSemiringAction F E]
theorem out_mk_smul_of_fixed {U : Subgroup F} {b : E} (h : ∀ u ∈ U, u • b = b) (x : F) : (x : F ⧸ U).out • b = x • b := by
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U x
  rw [e, mul_smul, h u u.2]
theorem out_smul_smul_of_fixed {U : Subgroup F} {b : E} (h : ∀ u ∈ U, u • b = b) (x : F) (q : F ⧸ U) : (x • q).out • b = x • q.out • b := by
  rw [← mul_smul, ← out_mk_smul_of_fixed h (x * q.out), ← smul_eq_mul, ← MulAction.Quotient.smul_coe, QuotientGroup.out_eq']
theorem valuation_smul_le_smul_iff (g : F) (W : ValuationSubring E) (a b : E) : (g • W).valuation (g • a) ≤ (g • W).valuation (g • b) ↔ W.valuation a ≤ W.valuation b := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  exact ⟨fun ⟨r, e⟩ => ⟨⟨_, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.1 r.2⟩, by simpa using congrArg (g⁻¹ • ·) e⟩,
    fun ⟨r, e⟩ => ⟨⟨_, ValuationSubring.smul_mem_pointwise_smul g _ _ r.2⟩, by simp [← e]⟩⟩
theorem valuation_smul_lt_one_iff₂ (g : F) (W : ValuationSubring E) (a : E) : (g • W).valuation (g • a) < 1 ↔ W.valuation a < 1 := by
  have := valuation_smul_le_smul_iff g W 1 a
  rw [smul_one, map_one, map_one] at this
  rw [← not_le, this, not_le]
theorem valuation_smul_sub_lt_one_of_twisted {p n e : ℕ} [Fact p.Prime] [CharP E p] {W : ValuationSubring E} {M : Set E} {g : F} {z : E} (st : ∀ i : ℕ, g ^ i • z ∈ M) (l : ∀ x ∈ M, x ∈ W) (u : W.valuation z = 1) (fx : g ^ p ^ e • z = z)
    (y : ∀ x ∈ M, W.valuation ((g • z) ^ n * g • x - z ^ n * x) < 1) : ∀ x ∈ M, W.valuation (g • x - x) < 1 := by
  have u' : W.valuation (g • z) = 1 := by
    have := W.valuation.map_eq_of_sub_lt ((y z (fx ▸ st _)).trans_eq (by simp only [map_mul, map_pow, u, one_pow, one_mul]))
    simp only [← pow_succ, map_pow, u, one_pow] at this
    exact (pow_eq_one_iff_left n.succ_ne_zero).1 this
  obtain ⟨c, vc, y2⟩ : ∃ c, W.valuation c = 1 ∧ ∀ x ∈ M, W.valuation (g • x - c * x) < 1 := by
    generalize g • z = b at y u'
    have : b ≠ 0 := fun o => by simp [o] at u'
    refine ⟨z ^ n / b ^ n, by rw [map_div₀, map_pow, map_pow, u, u', div_self (by simp)], fun x o => ?_⟩
    have q := y x o
    rwa [← mul_div_cancel₀ (z ^ n) (pow_ne_zero n this), mul_assoc, ← mul_sub, map_mul, map_pow, u', one_pow, one_mul] at q
  have y3 : ∀ i : ℕ, W.valuation (g ^ i • z - c ^ i * z) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i q =>
      have := W.valuation.map_add_lt (y2 _ (st i)) (show W.valuation (c * (g ^ i • z - c ^ i * z)) < 1 by rwa [map_mul, vc, one_mul])
      rwa [mul_sub, sub_add_sub_cancel, ← mul_smul, ← pow_succ', ← mul_assoc, ← pow_succ'] at this
  have y4 := y3 (p ^ e)
  rw [fx, ← one_sub_mul, map_mul, u, mul_one, ← one_pow (p ^ e), ← sub_pow_char_pow, map_pow] at y4
  intro x o
  have := mul_lt_one_of_lt_of_le (lt_of_not_ge fun r => y4.not_ge (one_le_pow₀ r)) ((W.valuation_le_one_iff _).2 (l x o))
  rw [← map_mul] at this
  have := W.valuation.map_sub_lt (y2 x o) this
  rwa [one_sub_mul, sub_sub_sub_cancel_right] at this
theorem trace_eq_one_or_exists_fixes_point {U : Subgroup F} [U.Normal] [Fintype (F ⧸ U)] (S : Subring E) (st : ∀ g : F, ∀ b ∈ S, g • b ∈ S) (fx : ∀ b ∈ S, ∀ u ∈ U, u • b = b) :
    (∃ b ∈ S, ∑ q : F ⧸ U, q.out • b = 1) ∨ ∃ W : ValuationSubring E, ∃ g ∉ U, ∀ b ∈ S, W.valuation (g • b - b) < 1 := by
  let A : Subring E := S ⊓ FixedPoints.subring E F
  let I : Ideal A :=
    { carrier := {a | ∃ b ∈ S, ∑ q : F ⧸ U, q.out • b = a}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨b, m, e⟩ ⟨b', m', e'⟩ => ⟨b + b', add_mem m m', by simp [Finset.sum_add_distrib, e, e']⟩
      smul_mem' := fun c _ ⟨b, m, e⟩ => ⟨c * b, mul_mem c.2.1 m, by
        have : ∀ g : F, g • c.1 = c := c.2.2
        simp [this, ← Finset.mul_sum, e]⟩ }
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨W, a, i⟩ := I.image_subset_nonunits_valuationSubring (fun e => n ((Ideal.eq_top_iff_one I).1 e))
  have l : ∀ b ∈ S, b ∈ W := fun b m => by
    let P : E[X] := ∏ q : F ⧸ U, (X - C (q.out • b))
    have : P ∈ lifts (algebraMap W.toSubring E) := (lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, a (x := P.coeff k) ⟨by
      rw [show P = map S.subtype (∏ q : F ⧸ U, (X - C ⟨_, st q.out b m⟩)) by simp [P, Polynomial.map_prod], coeff_map]; exact Subtype.prop _, fun g => by
      have : P.map (MulSemiringAction.toRingHom F E g) = P := by
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply, ← out_smul_smul_of_fixed (fx b m)]
        exact Equiv.prod_comp (MulAction.toPerm g) fun q : F ⧸ U => X - C (q.out • b)
      conv_rhs => rw [← this, coeff_map]
      rfl⟩⟩, rfl⟩
    obtain ⟨Q, e, -, mo⟩ := lifts_and_natDegree_eq_and_monic this (monic_prod_X_sub_C _ _)
    refine LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring ⟨Q, mo, ?_⟩
    erw [eval₂_eq_eval_map, e]
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : F) : F ⧸ U)) (by simp only [out_mk_smul_of_fixed (fx b m)]; simp)
  let f : F ⧸ U → S →+* W := fun q => ((MulSemiringAction.toRingHom F E q.out).comp S.subtype).codRestrict W fun b => l _ (st _ _ b.2)
  let χ : F ⧸ U → S →* IsLocalRing.ResidueField W := fun q => ((IsLocalRing.residue W).comp (f q)).toMonoidHom
  have : ¬ χ.Injective := fun j => one_ne_zero (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom S _).comp χ j) 1 (funext fun b => by
    have t : ∑ q : F ⧸ U, q.out • b.1 ∈ A := ⟨sum_mem fun q _ => st _ _ b.2, fun g => by
      simp only [Finset.smul_sum, ← out_smul_smul_of_fixed (fx b b.2)]
      exact Equiv.sum_comp (MulAction.toPerm g) fun q : F ⧸ U => q.out • b.1⟩
    have : IsLocalRing.residue W (∑ q, f q b) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 (ValuationSubring.coe_mem_nonunits_iff.1 (i ⟨⟨_, t⟩, ⟨b, b.2, rfl⟩, by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl⟩))
    simpa [χ] using this) 1)
  obtain ⟨q, r, e, d⟩ := Function.not_injective_iff.1 this
  refine ⟨W, q.out * r.out⁻¹, fun m => d ?_, fun b m => ?_⟩
  · rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]; exact m
  · have e' : IsLocalRing.residue W (f q ⟨_, st r.out⁻¹ b m⟩ - f r ⟨_, st r.out⁻¹ b m⟩) = 0 := by rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun e _
    have : W.valuation (q.out • r.out⁻¹ • b - r.out • r.out⁻¹ • b) < 1 := (W.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 e')
    rwa [smul_inv_smul, ← mul_smul] at this
end
theorem exists_level_disjoint_normalized_subgroups {p : ℕ} (hp : p.Prime) {F : Type} [Group F] [TopologicalSpace F] [MeasureValuedCocycles.Pf F] (V : OpenSubgroup F)
    (h : ∀ N : OpenSubgroup F, ∃ n, 2 ≤ n ∧ Nat.card {l : N.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} = p ^ n) :
    ∃ U : OpenNormalSubgroup F, U.toOpenSubgroup ≤ V ∧ ∀ H : Subgroup (F ⧸ U.toSubgroup), H ≠ ⊥ → ∃ C ≤ H, ∃ D, C ≠ ⊥ ∧ D ≠ ⊥ ∧ Disjoint D C ∧ C ≤ normalizer D := by
  have := Fact.mk hp
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one V.isOpen V.one_mem
  obtain ⟨n, n2, c⟩ := h N.toOpenSubgroup
  have := Nat.finite_of_card_ne_zero (c ▸ pow_ne_zero n hp.ne_zero)
  let K : Subgroup N.toSubgroup := ⨅ l : {l : N.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l}, l.1.ker
  let U : OpenNormalSubgroup F :=
    { toSubgroup := K.map N.toSubgroup.subtype
      isOpen' := N.isOpen'.isOpenMap_subtype_val _ (by rw [coe_iInf]; exact isOpen_iInter_of_finite fun l => l.2 {1})
      isNormal' := ⟨fun _ ⟨x, m, e⟩ g => ⟨MulAut.conjNormal g x, mem_iInf.2 fun l => (mem_iInf.1 m ⟨l.1.comp (MulAut.conjNormal (H := N.toSubgroup) g).toMonoidHom,
        l.2.comp_continuous (((continuous_subtype_val.const_mul g).mul_const g⁻¹).subtype_mk _)⟩ :), e ▸ rfl⟩⟩ }
  have := U.isNormal'
  let ρ := (QuotientGroup.mk' U.toSubgroup).comp N.toSubgroup.subtype
  have k : ∀ x, ρ x = 1 ↔ x ∈ K := fun x => (QuotientGroup.eq_one_iff _).trans (mem_map_iff_mem N.toSubgroup.subtype_injective)
  have z : ∀ g, ¬ ∀ x, ∃ i : ℤ, ρ (x / g ^ i) = 1 := fun g a => by
    have := Nat.card_le_card_of_injective (fun l : {l : N.toSubgroup →* Multiplicative (ZMod p) // IsLocallyConstant l} => l.1 g) fun l l' e => Subtype.ext (MonoidHom.ext fun x => by
      obtain ⟨i, o⟩ := a x
      have o := fun l => div_eq_one.1 ((_root_.map_div _ _ _).symm.trans (mem_iInf.1 ((k _).1 o) l))
      rw [o l, o l', map_zpow, map_zpow, show l.1 g = l'.1 g from e])
    rw [c, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at this
    exact this.not_gt (by simpa using Nat.pow_lt_pow_right hp.one_lt n2)
  refine ⟨U, fun _ ⟨x, _, e⟩ => e ▸ hN x.2, fun H o => ?_⟩
  by_cases d : Disjoint (N.toSubgroup.map (QuotientGroup.mk' U.toSubgroup)) H
  · have := N.isNormal'.map _ (QuotientGroup.mk'_surjective U.toSubgroup)
    exact ⟨H, le_rfl, N.toSubgroup.map (QuotientGroup.mk' U.toSubgroup), o, fun e => z 1 fun x => ⟨0, e.le ⟨_, (x / 1 ^ (0 : ℤ)).2, rfl⟩⟩, d, le_normalizer_of_normal⟩
  · rw [disjoint_def] at d
    push Not at d
    obtain ⟨_, ⟨g, m, rfl⟩, a, b⟩ := d
    obtain ⟨l, t⟩ := not_forall.1 (mt mem_iInf.2 (mt (k ⟨g, m⟩).2 b))
    refine ⟨zpowers (ρ ⟨g, m⟩), zpowers_le.2 a, l.1.ker.map ρ, zpowers_ne_bot.2 b, fun e => z ⟨g, m⟩ fun x => ?_, disjoint_def.2 ?_,
      zpowers_le.2 (le_normalizer_map _ ⟨_, le_normalizer_of_normal (mem_top _), rfl⟩)⟩
    · obtain ⟨i, r⟩ := mem_zpowers_of_prime_card (p := p) (by simp) t (g' := l.1 x)
      exact ⟨i, e.le ⟨_, by rw [SetLike.mem_coe, MonoidHom.mem_ker, _root_.map_div, map_zpow, ← r]; exact div_self' _, rfl⟩⟩
    · rintro _ ⟨x, r, e⟩ ⟨i, rfl⟩
      have q : l.1 (x / ⟨g, m⟩ ^ i) = 1 := mem_iInf.1 ((k _).1 (by rw [_root_.map_div, map_zpow, e, div_self'])) l
      rw [_root_.map_div, div_eq_one, map_zpow, show l.1 x = 1 from r, eq_comm, ← orderOf_dvd_iff_zpow_eq_one, orderOf_eq_prime (by simpa using pow_card_eq_one (x := l.1 ⟨g, m⟩)) t] at q
      obtain ⟨i, rfl⟩ := q
      refine (map_zpow ρ _ _).symm.trans ((k _).2 (mem_iInf.2 fun l => ?_))
      rw [MonoidHom.mem_ker, map_zpow, zpow_mul, zpow_natCast, show l.1 ⟨g, m⟩ ^ p = 1 by simpa using pow_card_eq_one (x := l.1 ⟨g, m⟩), one_zpow]
end ProPGrothendieck.CurveTowers.S
