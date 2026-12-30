import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.RationalFunctionOrders

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def finiteZerosAndPoles₂ (f : RatFunc (Qb p)) : Finset (Qb p) := by
  classical exact (f.num.roots + f.denom.roots).toFinset

theorem lineOrd_eq_zero_of_not_mem {f : RatFunc (Qb p)} (hf : f ≠ 0) {b : Qb p} (hb : b ∉ finiteZerosAndPoles₂ p f) :
    lineOrd p (some b) f = 0 := by
  classical
  have hn := RatFunc.num_ne_zero hf
  have hd := RatFunc.denom_ne_zero f
  have hb' : b ∉ (f.num.roots + f.denom.roots).toFinset := by
    unfold finiteZerosAndPoles₂ at hb; convert hb
  simp only [Multiset.mem_toFinset, Multiset.mem_add, mem_roots hn, mem_roots hd, not_or] at hb'
  show (f.num.rootMultiplicity b : ℤ) - f.denom.rootMultiplicity b = 0
  rw [rootMultiplicity_eq_zero hb'.1, rootMultiplicity_eq_zero hb'.2]
  rfl

theorem support_finite_and_finsum_lineOrd_eq_zero {f : RatFunc (Qb p)} (hf : f ≠ 0) :
    (Function.support fun a : Option (Qb p) => lineOrd p a f).Finite ∧ ∑ᶠ a, lineOrd p a f = 0 := by
  classical
  have hn := RatFunc.num_ne_zero hf
  have hd := RatFunc.denom_ne_zero f
  set S := finiteZerosAndPoles₂ p f with hS
  have hsub : (Function.support fun a : Option (Qb p) => lineOrd p a f) ⊆ ↑(insert none (S.image some)) := by
    intro a ha
    cases a with
    | none => simp
    | some b =>
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image, Finset.mem_coe,
        reduceCtorEq, Option.some.injEq, exists_eq_right, false_or]
      by_contra hb
      exact ha (lineOrd_eq_zero_of_not_mem p hf hb)
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_insert (by simp),
    Finset.sum_image (fun x _ y _ h => Option.some_injective _ h)]
  have e1 : ∀ b ∈ S, lineOrd p (some b) f = ((f.num.roots.count b : ℕ) : ℤ) - (f.denom.roots.count b : ℕ) :=
    fun b _ => by rw [count_roots, count_roots]; rfl
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum]
  have hS1 : S = (f.num.roots + f.denom.roots).toFinset := by rw [hS]; unfold finiteZerosAndPoles₂; congr
  rw [Multiset.sum_count_eq_card (fun a ha => by rw [hS1]; simp [ha]),
    Multiset.sum_count_eq_card (fun a ha => by rw [hS1]; simp [ha]),
    IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree]
  show (f.denom.natDegree : ℤ) - f.num.natDegree + _ = 0
  ring

theorem eq_C_of_lineOrd_eq_zero {h : RatFunc (Qb p)} (hh : h ≠ 0) (h0 : ∀ b : Qb p, lineOrd p (some b) h = 0) :
    ∃ c : Qb p, h = RatFunc.C c := by
  have hn := RatFunc.num_ne_zero hh
  have hd := RatFunc.denom_ne_zero h
  have key : ∀ b : Qb p, ¬ h.num.IsRoot b ∧ ¬ h.denom.IsRoot b := by
    intro b
    have e := h0 b
    change (h.num.rootMultiplicity b : ℤ) - h.denom.rootMultiplicity b = 0 at e
    have hnot : ¬ (h.num.IsRoot b ∧ h.denom.IsRoot b) := by
      rintro ⟨h1, h2⟩
      exact not_isUnit_X_sub_C b ((RatFunc.isCoprime_num_denom h).isUnit_of_dvd'
        (dvd_iff_isRoot.mpr h1) (dvd_iff_isRoot.mpr h2))
    have p1 := rootMultiplicity_pos hn (x := b)
    have p2 := rootMultiplicity_pos hd (x := b)
    constructor
    · intro h1
      exact hnot ⟨h1, p2.mp (by have := p1.mpr h1; omega)⟩
    · intro h2
      exact hnot ⟨p1.mp (by have := p2.mpr h2; omega), h2⟩
  have dn : h.num.degree = 0 := by
    by_contra hc
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root h.num hc
    exact (key b).1 hb
  have dd : h.denom.degree = 0 := by
    by_contra hc
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root h.denom hc
    exact (key b).2 hb
  have d1 : h.denom = 1 := eq_one_of_monic_natDegree_zero (RatFunc.monic_denom h) (natDegree_eq_of_degree_eq_some dd)
  refine ⟨h.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom h]
  rw [d1, map_one, div_one, eq_C_of_degree_eq_zero dn, RatFunc.algebraMap_C, coeff_C_zero]

theorem eq_C_mul_pow_of_forall_dvd_lineOrd {f : RatFunc (Qb p)} (hf : f ≠ 0) (h : ∀ a : Qb p, (p : ℤ) ∣ lineOrd p (some a) f) :
    ∃ c : Qb p, ∃ g : RatFunc (Qb p), f = RatFunc.C c * g ^ p := by
  classical
  set S := finiteZerosAndPoles₂ p f
  set g : RatFunc (Qb p) := ∏ b ∈ S, (RatFunc.X - RatFunc.C b) ^ (lineOrd p (some b) f / p) with hg
  have hF : ∀ b, (RatFunc.X - RatFunc.C b : RatFunc (Qb p)) ^ (lineOrd p (some b) f / p) ≠ 0 :=
    fun b => zpow_ne_zero _ (ratFunc_X_sub_C_ne_zero p b)
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => hF b
  have og : ∀ c : Qb p, lineOrd p (some c) g = lineOrd p (some c) f / p := by
    intro c
    rw [hg, lineOrd_prod p _ S _ hF]
    have e : ∀ b ∈ S, lineOrd p (some c) ((RatFunc.X - RatFunc.C b) ^ (lineOrd p (some b) f / p)) =
        if c = b then lineOrd p (some b) f / p else 0 := by
      intro b _
      rw [lineOrd_zpow p _ (ratFunc_X_sub_C_ne_zero p b)]
      by_cases hcb : c = b
      · rw [if_pos hcb, hcb, ord_X_sub_C_self_eq_one, mul_one]
      · rw [if_neg hcb, ord_X_sub_C_eq_zero_of_ne p hcb, mul_zero]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
    split_ifs with hc
    · rfl
    · rw [lineOrd_eq_zero_of_not_mem p hf hc, Int.zero_ediv]
  have hgp : g ^ p ≠ 0 := pow_ne_zero p hg0
  obtain ⟨c, hc⟩ := eq_C_of_lineOrd_eq_zero p (div_ne_zero hf hgp) fun b => by
    rw [div_eq_mul_inv, lineOrd_mul p _ hf (inv_ne_zero hgp), lineOrd_inv p _ hgp, lineOrd_pow p _ hg0, og b,
      Int.mul_ediv_cancel' (h b)]
    ring
  refine ⟨c, g, ?_⟩
  rw [← hc, div_mul_cancel₀ f hgp]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
