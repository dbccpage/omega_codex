import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Frames

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
namespace Rigidity.Hyperelliptic
open IntermediateField WithZero Module

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [IsFunctionField k F] {x y : F}
  {s : Finset k} {v : Place k F}

theorem ord_at_infinity (hy : y ^ 2 = ∏ a ∈ s, (x - algebraMap k F a)) (hv : v.ord x < 0) :
    2 * v.ord y = s.card * v.ord x := by
  have (a : k) : v.valuation (x - algebraMap k F a) = v.valuation x :=
    v.valuation.map_sub_eq_of_lt_left
      ((v.valuation_le_one_iff.2 (v.algebraMap_mem a)).trans_lt (v.one_lt_valuation_iff.2 hv))
  simpa [this, Place.ord] using congrArg (fun f => log (v.valuation f)) hy

theorem valuation_sq [DecidableEq k] (hy : y ^ 2 = ∏ a ∈ s, (x - algebraMap k F a)) {c : k}
    (hc : v.valuation (x - algebraMap k F c) < 1) :
    v.valuation y ^ 2 = if c ∈ s then v.valuation (x - algebraMap k F c) else 1 := by
  rw [← map_pow, hy, map_prod, ← s.prod_ite_eq c fun a => v.valuation (x - algebraMap k F a)]
  refine Finset.prod_congr rfl fun a _ => (ite_eq_left_iff.2 fun h => ?_).symm
  have := v.isTrivialOn.eq_one _ (sub_ne_zero.2 h)
  rw [← this] at hc ⊢
  exact (v.valuation.map_eq_of_sub_lt (by simpa using hc)).symm

theorem sum_ord_le (hF : finrank k⟮x⟯ F = 2) {c : k} (S : Finset (Place k F))
    (hS : ∀ v ∈ S, 0 < v.ord (x - algebraMap k F c)) : ∑ v ∈ S, v.ord (x - algebraMap k F c) ≤ 2 := by
  have h : k⟮(x - algebraMap k F c)⁻¹⟯ = k⟮x⟯ := eq_of_forall_ge_iff fun K => by
    rw [adjoin_simple_le_iff, adjoin_simple_le_iff, inv_mem_iff, sub_eq_add_neg,
      add_mem_cancel_right (neg_mem (K.algebraMap_mem c))]
  have := Place.sum_neg_ord_le_finrank_adjoin (x := (x - algebraMap k F c)⁻¹) (s := S) (by simpa)
  rw [h, hF] at this
  simpa

variable [IsAlgClosed k] [CharZero k] {σ : F →ₐ[k] F} {g : ℕ}

theorem comap_ne (hσ : σ y = -y) (hy : v.valuation y = 1) : v.comap σ ≠ v := fun h => by
  obtain ⟨b, hb, -⟩ := v.existsUnique_value (v.valuation_le_one_iff.1 hy.le)
  have e : (v.comap σ).valuation.IsEquiv (v.valuation.comap (σ : F →+* F)) :=
    Valuation.isEquiv_of_val_le_one fun f =>
      (v.comap σ).valuation_le_one_iff.trans (v.valuation_le_one_iff (f := σ f)).symm
  rw [h] at e
  have := v.valuation.map_sub_lt hb (e.lt_one_iff_lt_one.1 hb)
  have h2 := v.isTrivialOn.eq_one 2 two_ne_zero
  rw [map_ofNat] at h2
  simp [hσ, ← two_mul, hy, h2] at this

theorem canonicalDivisor_eq_add (hx : Transcendental k x) (hF : finrank k⟮x⟯ F = 2)
    (hy : y ^ 2 = ∏ a ∈ s, (x - algebraMap k F a)) (hs : s.card = 2 * g + 1) (hσx : σ x = x)
    (hσy : σ y = -y) :
    canonicalDivisor k x = principalDivisor k y + (g - 1 : ℤ) • (principalDivisor k x)⁻ := by
  classical
  ext v
  rw [Finsupp.add_apply, Finsupp.smul_apply, negPart_principalDivisor_apply, principalDivisor_apply,
    smul_eq_mul]
  rcases lt_or_ge (v.ord x) 0 with hv | hv
  · have h₁ := ord_at_infinity hy hv
    have h₂ := Place.sum_neg_ord_le_finrank_adjoin (x := x) (s := {v}) (by simpa)
    rw [Finset.sum_singleton, hF] at h₂
    rw [canonicalDivisor_apply_of_ord_ne_zero 0 (by simpa using hv.ne), map_zero, sub_zero,
      max_eq_left (by omega)]
    obtain h | h : v.ord x = -1 ∨ v.ord x = -2 := by omega
    all_goals rw [h] at h₁ ⊢; omega
  obtain ⟨c, hc, -⟩ := v.existsUnique_value (v.ord_nonneg_iff.1 hv)
  have h₁ := valuation_sq hy hc
  have h0 : x ≠ algebraMap k F c := fun h => hx (h ▸ isAlgebraic_algebraMap c)
  rw [v.valuation_eq_exp (sub_ne_zero.2 h0), ← exp_zero, exp_lt_exp, neg_lt_zero] at hc
  rw [canonicalDivisor_apply_of_ord_ne_zero c hc.ne', max_eq_right (by omega)]
  split_ifs at h₁
  · have h₂ := sum_ord_le hF (c := c) {v} (by simpa)
    have : 2 * v.ord y = v.ord (x - algebraMap k F c) := by simp [Place.ord, ← h₁]
    rw [Finset.sum_singleton] at h₂
    omega
  · rw [pow_eq_one_iff_of_nonneg zero_le two_ne_zero] at h₁
    have hc' := (v.ord_comap_pos_iff σ (x - algebraMap k F c)).2 (by simpa [hσx])
    have h₂ := sum_ord_le hF (c := c) {v.comap σ, v} (by simp [hc, hc'])
    have : v.ord y = 0 := by simp [Place.ord, h₁]
    rw [Finset.sum_pair (comap_ne hσy h₁)] at h₂
    omega

theorem genus_eq (hx : Transcendental k x) (hF : finrank k⟮x⟯ F = 2)
    (hy : y ^ 2 = ∏ a ∈ s, (x - algebraMap k F a)) (hs : s.card = 2 * g + 1) (hσx : σ x = x)
    (hσy : σ y = -y) : genus k F = g := by
  have := degree_canonicalDivisor hx
  rw [canonicalDivisor_eq_add hx hF hy hs hσx hσy, map_add, map_zsmul, degree_principalDivisor,
    degree_negPart_principalDivisor hx, hF, smul_eq_mul] at this
  omega

universe u in
theorem exists_genus_eq (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (g : ℕ) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (_ : IsFunctionField k F), genus k F = g := by
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq k (2 * g + 1)
  have h₁ : finrank k⟮(.X : RatFunc k)⟯ (RatFunc k) = 1 :=
    finrank_eq_one_iff_eq_top.2 RatFunc.adjoin_X
  have : IsFunctionField k (RatFunc k) := ⟨_, RatFunc.transcendental_X, .of_finrank_eq_succ h₁⟩
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ a ∈ s, (.X - algebraMap k (RatFunc k) a) := ⟨_, rfl⟩
  have : Fact (¬IsSquare p) := .mk fun ⟨r, hr⟩ => by
    obtain ⟨v, hv⟩ := Place.exists_notMem (RatFunc.transcendental_X (K := k))
    rw [← v.ord_nonneg_iff, not_le] at hv
    have h₂ := Place.sum_neg_ord_le_finrank_adjoin (x := .X) (s := {v}) (by simpa)
    have h₃ := ord_at_infinity (((sq r).trans hr.symm).trans hp) hv
    rw [Finset.sum_singleton, h₁] at h₂
    rw [show v.ord .X = -1 by omega] at h₃
    omega
  have : Fact (∀ r, r ^ 2 ≠ p + 0 * r) := ⟨fun r h => this.out ⟨r, by linear_combination -h⟩⟩
  let F := QuadraticAlgebra (RatFunc k) p 0
  have := IsFunctionField.of_finite k (RatFunc k) F
  let φ := IsScalarTower.toAlgHom k (RatFunc k) F
  refine ⟨F, inferInstance, inferInstance, this, genus_eq (x := φ .X) (y := .omega)
    (σ := ⟨starRingEnd F, fun c => ?_⟩) ((transcendental_algebraMap_iff φ.injective).2
      RatFunc.transcendental_X) ?_ ?_ hs ?_ ?_⟩
  · rw [← φ.commutes]
    ext <;> simp [φ, F, starRingEnd_apply]
  · rw [← Set.image_singleton, ← adjoin_map, RatFunc.adjoin_X, ← φ.fieldRange_eq_map,
      ← QuadraticAlgebra.finrank_eq_two p 0]
    exact (Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (.refl F) rfl).symm
  · simp only [← φ.commutes, ← map_sub, ← map_prod, ← hp]
    ext <;> simp [φ, F, sq]
  · ext <;> simp [φ, F, starRingEnd_apply]
  · ext <;> simp [F, starRingEnd_apply]

end Rigidity.Hyperelliptic

theorem Curve.nonempty (g : ℕ) : Nonempty (Curve g) :=
  let ⟨F, _, _, _, h⟩ := Rigidity.Hyperelliptic.exists_genus_eq Qbar g
  ⟨.of F h⟩

end MainClauses.AnabelianReciprocity.Forms
