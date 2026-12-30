import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.Valuations

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
open Polynomial IntermediateField

variable {K M : Type} [Field K] [Field M] [Algebra K M] {V : ValuationSubring M} {u x : M}

theorem mem_of_sub_lt_one {y : M} (hx : x ∈ V) (h : V.valuation (x - y) < 1) : y ∈ V := by
  simpa using sub_mem hx (V.mem_of_valuation_le_one _ h.le)

theorem lt_one_congr {y : M} (h : V.valuation (x - y) < 1) : V.valuation x < 1 ↔ V.valuation y < 1 :=
  ⟨fun k => by simpa using V.valuation.map_sub_lt k h, fun k => by simpa using V.valuation.map_add_lt h k⟩

theorem residue_eq_iff {a b : V} :
    IsLocalRing.residue V a = IsLocalRing.residue V b ↔ V.valuation (a - b : M) < 1 :=
  Ideal.Quotient.eq.trans (V.valuation_lt_one_iff _)

theorem valuation_sub_eq_max {y : M} (h : V.valuation y ≠ V.valuation x) :
    V.valuation (x - y) = max (V.valuation x) (V.valuation y) := by
  simpa [sub_eq_add_neg] using V.valuation.map_add_of_distinct_val (x := x) (y := -y) (by simpa using h.symm)

variable (K) in
structure IsParameter (V : ValuationSubring M) (u : M) : Prop where
  lt_one : V.valuation u < 1
  lt : ∀ c, V.valuation (algebraMap K M c) < 1 → V.valuation (algebraMap K M c) < V.valuation u

theorem IsParameter.pos (h : IsParameter K V u) : 0 < V.valuation u := by simpa using h.lt 0

theorem IsParameter.ne_zero (h : IsParameter K V u) : u ≠ 0 := V.valuation.ne_zero_iff.1 h.pos.ne'

theorem IsParameter.ne (h : IsParameter K V u) (c : K) :
    V.valuation (algebraMap K M c) ≠ V.valuation u := fun e => (h.lt c (e ▸ h.lt_one)).ne e

variable [IsAlgClosed K]

@[elab_as_elim]
theorem linear_factor_induction {p : K[X] → Prop} (const : ∀ c, p (C c))
    (step : ∀ a P, p P → p ((X - C a) * P)) (P : K[X]) : p P := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  generalize P.roots = s
  induction s using Multiset.induction with
  | empty => simpa using const _
  | cons a s h => simpa [mul_left_comm] using step a _ h

section
variable (hu : ∀ c, V.valuation (algebraMap K M c) ≠ V.valuation u)
include hu

theorem exists_eq_monomial_mul (hx : x ∈ K⟮u⟯) :
    ∃ (c : K) (k : ℤ), ∃ w ∈ V.principalUnitGroup, x = algebraMap K M c * u ^ k * w := by
  have h0 : u ≠ 0 := fun h => hu 0 (by simp [h])
  have near {a b : M} (h : V.valuation (a - b) < V.valuation b) :
      ∃ w ∈ V.principalUnitGroup, a = b * w := by
    have hb := V.valuation.ne_zero_iff.1 (ne_zero_of_lt h)
    have ha := V.valuation.ne_zero_iff.1 (V.valuation.map_eq_of_sub_lt h ▸ ne_zero_of_lt h)
    refine ⟨.mk0 _ (div_ne_zero ha hb), ?_, (mul_div_cancel₀ _ hb).symm⟩
    rwa [V.mem_principalUnitGroup_iff, Units.val_mk0, div_sub_one hb, map_div₀,
      div_lt_one₀ (zero_lt_iff.2 (ne_zero_of_lt h))]
  have poly (P : K[X]) :
      ∃ (c : K) (k : ℤ), ∃ w ∈ V.principalUnitGroup, aeval u P = algebraMap K M c * u ^ k * w := by
    induction P using linear_factor_induction with
    | const c => exact ⟨c, 0, 1, one_mem _, by simp⟩
    | step a P h =>
      obtain ⟨c, k, w, hw, e⟩ := h
      rcases (hu a).lt_or_gt with h | h
      · obtain ⟨w', hw', e'⟩ := near (a := u - algebraMap K M a) (b := u) (by simpa using h)
        exact ⟨c, k + 1, _, mul_mem hw hw', by simp [e, e', zpow_add_one₀ h0]; ring⟩
      · obtain ⟨w', hw', e'⟩ := near (a := u - algebraMap K M a) (b := -algebraMap K M a)
          (by simpa using h)
        exact ⟨-a * c, k, _, mul_mem hw hw', by simp [e, e']; ring⟩
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff K x).1 hx
  obtain ⟨c, k, w, hw, e⟩ := poly P
  obtain ⟨c', k', w', hw', e'⟩ := poly Q
  exact ⟨c / c', k - k', _, div_mem hw hw', by simp [e, e', zpow_sub₀ h0, mul_div_mul_comm]⟩

theorem exists_valuation_eq_monomial (hx : x ∈ K⟮u⟯) :
    ∃ (c : K) (k : ℤ), V.valuation x = V.valuation (algebraMap K M c) * V.valuation u ^ k := by
  obtain ⟨c, k, w, hw, rfl⟩ := exists_eq_monomial_mul hu hx
  exact ⟨c, k, by simp [valuation_eq_one_of_sub_one hw]⟩

theorem eq_zero_of_monomial {c : K} {k : ℤ}
    (h : V.valuation (algebraMap K M c) * V.valuation u ^ k = 1) : k = 0 := by
  have key (c : K) (n : ℕ) (h : V.valuation (algebraMap K M c) = V.valuation u ^ n) : n = 0 := by
    by_contra hn
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
    exact hu c ((pow_left_inj₀ zero_le zero_le hn).1 (by simpa using h))
  have := eq_inv_of_mul_eq_one_left h
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using key c⁻¹ n (by simp [this])
  · simpa using key c n (by simp [this])

theorem exists_constant_of_mem_adjoin (hx : x ∈ K⟮u⟯) (hV : x ∈ V) :
    ∃ c, V.valuation (x - algebraMap K M c) < 1 := by
  rcases ((V.valuation_le_one_iff x).2 hV).lt_or_eq with h | h
  · exact ⟨0, by simpa using h⟩
  obtain ⟨c, k, w, hw, rfl⟩ := exists_eq_monomial_mul hu hx
  simp only [map_mul, map_zpow₀, valuation_eq_one_of_sub_one hw, mul_one] at h
  obtain rfl := eq_zero_of_monomial hu h
  rw [zpow_zero, mul_one] at h ⊢
  exact ⟨c, by rwa [← mul_sub_one, map_mul, h, one_mul]⟩

theorem exists_constant (hx : IsAlgebraic K⟮u⟯ x) (hV : x ∈ V) :
    ∃ c, V.valuation (x - algebraMap K M c) < 1 := by
  classical
  have hx1 := (V.valuation_le_one_iff x).2 hV
  by_contra! far
  have gauss (P : K[X]) (j : ℕ) :
      V.valuation (algebraMap K M (P.coeff j)) ≤ V.valuation (aeval x P) := by
    induction P using linear_factor_induction generalizing j with
    | const c => cases j <;> simp
    | step a P h =>
      have ha : V.valuation (algebraMap K M a) ≤ V.valuation (x - algebraMap K M a) := by
        simpa using V.valuation.map_sub_le (y := x - algebraMap K M a) (hx1.trans (far a)) le_rfl
      rw [map_mul, map_mul, map_sub, aeval_X, aeval_C, sub_mul, coeff_sub, map_sub]
      refine V.valuation.map_sub_le ?_ (by simpa using mul_le_mul' ha (h j))
      cases j with
      | zero => simp
      | succ j => simpa using mul_le_mul' (far a) (h j)
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨j, hj, hm⟩ := p.support.exists_max_image (fun i => V.valuation (p.coeff i)) (by simpa using hp)
  have h0 : (p.coeff j : M) ≠ 0 := by simpa using hj
  choose! c hc using fun i hi => exists_constant_of_mem_adjoin hu (div_mem (p.coeff i).2 (p.coeff j).2)
    ((valuation_le_iff_div_mem h0).1 (hm i hi))
  have hs : ∑ i ∈ p.support, (p.coeff i : M) * x ^ i = 0 := by rwa [aeval_def, eval₂_eq_sum] at hpx
  have small : V.valuation (∑ i ∈ p.support, algebraMap K M (c i) * x ^ i) < 1 := by
    have := V.valuation.map_sum_lt (s := p.support) one_ne_zero
      (f := fun i => ((p.coeff i : M) / p.coeff j - algebraMap K M (c i)) * x ^ i) fun i hi => by
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' hx1 _)).trans_lt (hc i hi)
    simpa [sub_mul, div_mul_eq_mul_div, ← Finset.sum_div, hs] using this
  have := gauss (∑ i ∈ p.support, monomial i (c i)) j
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hj, ↓reduceIte, map_sum,
    aeval_monomial] at this
  simpa [h0] using (lt_one_congr (hc j hj)).2 (this.trans_lt small)

end

theorem IsParameter.lt_zpow (h : IsParameter K V u) {c : K} (hc : V.valuation (algebraMap K M c) < 1)
    (k : ℤ) : V.valuation (algebraMap K M c) < V.valuation u ^ k := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c k.toNat.succ_pos
  simp only [map_pow] at hc ⊢
  refine (pow_lt_pow_left₀ (h.lt c ((pow_lt_one_iff (by simp)).1 hc)) zero_le (by simp)).trans_le ?_
  rw [← zpow_natCast]
  exact zpow_le_zpow_right_of_le_one₀ h.pos h.lt_one.le (by omega)

theorem IsParameter.le_of_lt_one (h : IsParameter K V u) (hx : x ∈ K⟮u⟯) (h1 : V.valuation x < 1) :
    V.valuation x ≤ V.valuation u := by
  obtain ⟨c, k, e⟩ := exists_valuation_eq_monomial h.ne hx
  rw [e] at h1 ⊢
  rcases lt_trichotomy (V.valuation (algebraMap K M c)) 1 with hc | hc | hc
  · simpa [← zpow_add₀ h.pos.ne'] using
      mul_le_mul' (h.lt_zpow hc (1 - k)).le (le_refl (V.valuation u ^ k))
  · rw [hc, one_mul] at h1 ⊢
    simpa using zpow_le_zpow_right_of_le_one₀ h.pos h.lt_one.le
      (show 1 ≤ k from (zpow_lt_one_iff_right_of_lt_one₀ h.pos h.lt_one).1 h1)
  · have := h.lt_zpow (c := c⁻¹) (by simpa using inv_lt_one_of_one_lt₀ hc) k
    rw [map_inv₀, map_inv₀, inv_lt_iff_one_lt_mul₀' (zero_lt_one.trans hc)] at this
    exact (this.not_gt h1).elim

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
