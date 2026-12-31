import Mathlib

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem ultrametric_norm_sum_lt₂ {ι E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (f : ι → E) {C : ℝ} (hC : 0 < C) (h : ∀ i ∈ s, ‖f i‖ < C) :
    ‖∑ i ∈ s, f i‖ < C := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt hle (h i hi)

theorem norm_eq_of_norm_sub_lt_ultrametric {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {a b : E} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = (a - b) + b := by abel
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h), max_eq_right h.le]

theorem padicComplex_norm_natCast (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']

theorem padicComplex_norm_natCast_le_one₂ (n : ℕ) : ‖(n : ℂ_[p])‖ ≤ 1 := by
  rw [padicComplex_norm_natCast]
  have := PadicInt.norm_le_one (n : ℤ_[p])
  rwa [PadicInt.norm_def, PadicInt.coe_natCast] at this

theorem padicComplex_norm_prime₃ : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [padicComplex_norm_natCast]
  first | exact padicNormE.norm_p | exact Padic.norm_p | simp

theorem norm_natCast_dvd {n : ℕ} (h : p ∣ n) : ‖(n : ℂ_[p])‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.cast_mul, norm_mul, padicComplex_norm_prime₃]
  have := padicComplex_norm_natCast_le_one₂ (p := p) k
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  nlinarith

theorem binom_id {R : Type*} [CommRing R] (q : ℕ) (x : R) :
    (x + 1) ^ (q + 2) - 1 - ((q + 2 : ℕ) : R) * x - x ^ (q + 2) =
      ∑ m ∈ Finset.range q, x ^ (m + 2) * (((q + 2).choose (m + 2) : ℕ) : R) := by
  rw [add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right,
    pow_zero, pow_one, Nat.cast_one, Nat.sub_self, zero_add]
  ring

theorem norm_add_one_pow_sub_linear_sub_pow_le (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(x + 1) ^ p - 1 - p * x - x ^ p‖ ≤ ‖x‖ ^ 2 * (p : ℝ)⁻¹ := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  have key : (x + 1) ^ p - 1 - p * x - x ^ p =
      ∑ m ∈ Finset.range q, x ^ (m + 2) * ((p.choose (m + 2) : ℕ) : ℂ_[p]) := by
    have := binom_id q x
    rw [← hq] at this
    exact this
  rw [key]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro m hm
  rw [Finset.mem_range] at hm
  rw [norm_mul, norm_pow]
  have hd : p ∣ p.choose (m + 2) := hp.out.dvd_choose_self (by omega) (by omega)
  have h1 := norm_natCast_dvd (p := p) hd
  have h2 : ‖x‖ ^ (m + 2) ≤ ‖x‖ ^ 2 := pow_le_pow_of_le_one (norm_nonneg _) hx (by omega)
  exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)

theorem norm_add_one_pow_sub_one_sub_pow_le (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) :
    ‖(x + 1) ^ p - 1 - x ^ p‖ ≤ ‖x‖ * (p : ℝ)⁻¹ := by
  have e : (x + 1) ^ p - 1 - x ^ p = p * x + ((x + 1) ^ p - 1 - p * x - x ^ p) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, padicComplex_norm_prime₃, mul_comm]
  · refine (norm_add_one_pow_sub_linear_sub_pow_le x hx).trans ?_
    have : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith [norm_nonneg x]
    exact mul_le_mul_of_nonneg_right this (by positivity)

def padicIntToPadicComplex₄ : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

theorem norm_padicIntToPadicComplex₂ (z : ℤ_[p]) : ‖(padicIntToPadicComplex₄ z : ℂ_[p])‖ = ‖z‖ := by
  simp only [padicIntToPadicComplex₄, RingHom.comp_apply]
  rw [norm_algebraMap', PadicInt.norm_def]
  rfl

theorem padicInt_norm_le_inv_prime_of_lt_one (z : ℤ_[p]) (h : ‖z‖ < 1) : ‖z‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨w, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd z).1 h
  rw [norm_mul, PadicInt.norm_p]
  have := PadicInt.norm_le_one w
  have hp0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  nlinarith

theorem norm_eval_eq_norm_pow_of_unit_coeff (P : ℤ_[p][X]) (la : ℕ)
    (hlow : ∀ i < la, ‖P.coeff i‖ < 1) (hla : ‖P.coeff la‖ = 1) (π : ℂ_[p]) (h0 : 0 < ‖π‖)
    (h1 : ‖π‖ < 1) (norms_le_uniformBound : (p : ℝ)⁻¹ < ‖π‖ ^ la) : ‖P.eval₂ padicIntToPadicComplex₄ π‖ = ‖π‖ ^ la := by
  rw [eval₂_eq_sum_range]
  have hne : P.coeff la ≠ 0 := by
    intro h; rw [h, norm_zero] at hla; exact zero_ne_one hla
  have hlt : la ∈ Finset.range (P.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (le_natDegree_of_ne_zero hne))
  rw [← Finset.add_sum_erase _ _ hlt]
  have hA : ‖padicIntToPadicComplex₄ (P.coeff la) * π ^ la‖ = ‖π‖ ^ la := by
    rw [norm_mul, norm_padicIntToPadicComplex₂, hla, one_mul, norm_pow]
  have hpos : 0 < ‖π‖ ^ la := pow_pos h0 _
  have hB : ‖∑ i ∈ (Finset.range (P.natDegree + 1)).erase la, padicIntToPadicComplex₄ (P.coeff i) * π ^ i‖ <
      ‖π‖ ^ la := by
    apply ultrametric_norm_sum_lt₂ _ _ hpos
    intro i hi
    have hi' : i ≠ la := Finset.ne_of_mem_erase hi
    rw [norm_mul, norm_padicIntToPadicComplex₂, norm_pow]
    rcases lt_or_gt_of_ne hi' with h | h
    · have c1 := padicInt_norm_le_inv_prime_of_lt_one _ (hlow i h)
      have c2 : ‖π‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.le
      calc ‖P.coeff i‖ * ‖π‖ ^ i ≤ (p : ℝ)⁻¹ * 1 :=
            mul_le_mul c1 c2 (by positivity) (by positivity)
        _ < ‖π‖ ^ la := by rw [mul_one]; exact norms_le_uniformBound
    · calc ‖P.coeff i‖ * ‖π‖ ^ i ≤ 1 * ‖π‖ ^ i :=
            mul_le_mul_of_nonneg_right (PadicInt.norm_le_one _) (by positivity)
        _ < ‖π‖ ^ la := by rw [one_mul]; exact pow_lt_pow_right_of_lt_one₀ h0 h1 h
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hA]; exact ne_of_gt hB), hA,
    max_eq_left hB.le]

section roots
variable (ζ : ℕ → ℂ_[p]) (h0 : ζ 0 = 1) (hs : ∀ M, ζ (M + 1) ^ p = ζ M)
include h0 hs

theorem rootSeq_pow_prime_pow_eq_one : ∀ M, ζ M ^ (p ^ M) = 1 := by
  intro M
  induction M with
  | zero => simp [h0]
  | succ M ih => rw [pow_succ', pow_mul, hs, ih]

theorem norm_rootSeq_sub_one_le_one (M : ℕ) : ‖ζ M - 1‖ ≤ 1 := by
  have h := congrArg (‖·‖) (rootSeq_pow_prime_pow_eq_one ζ h0 hs M)
  simp only [norm_pow, norm_one] at h
  have hn : ‖ζ M‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.out.ne_zero)).1 h
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
  simp [hn]

theorem norm_rootSeq_sub_one_lt_one : ∀ M, ‖ζ M - 1‖ < 1 := by
  intro M
  induction M with
  | zero => simp [h0]
  | succ M ih =>
    by_contra hc
    have hx : ‖ζ (M + 1) - 1‖ = 1 := le_antisymm (norm_rootSeq_sub_one_le_one ζ h0 hs _) (not_lt.1 hc)
    set x := ζ (M + 1) - 1 with hxdef
    have hz : ζ M - 1 = (x + 1) ^ p - 1 := by rw [hxdef, sub_add_cancel, hs]
    have hst := norm_add_one_pow_sub_one_sub_pow_le x hx.le
    rw [hx, one_mul] at hst
    have hxp : ‖x ^ p‖ = 1 := by rw [norm_pow, hx, one_pow]
    have hlt : ‖((x + 1) ^ p - 1) - x ^ p‖ < ‖x ^ p‖ := by
      rw [hxp]; exact lt_of_le_of_lt hst (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
    have := norm_eq_of_norm_sub_lt_ultrametric hlt
    rw [← hz, hxp] at this
    rw [this] at ih; exact lt_irrefl _ ih

variable (h1 : ζ 1 ≠ 1)
include h1

theorem inv_prime_le_norm_rootSeq_one_sub_one : (p : ℝ)⁻¹ ≤ ‖ζ 1 - 1‖ := by
  set x := ζ 1 - 1 with hxdef
  have hx1 : ‖x‖ ≤ 1 := norm_rootSeq_sub_one_le_one ζ h0 hs 1
  have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hz : (x + 1) ^ p = 1 := by rw [hxdef, sub_add_cancel, hs, h0]
  have hb := norm_add_one_pow_sub_linear_sub_pow_le x hx1
  rw [hz, sub_self, zero_sub, sub_eq_add_neg, ← neg_add, norm_neg] at hb
  by_contra hc
  push_neg at hc
  have hp2 := hp.out.two_le
  have hxp : ‖x ^ p‖ ≤ ‖x‖ ^ 2 := by rw [norm_pow]; exact pow_le_pow_of_le_one (norm_nonneg _) hx1 hp2
  have hpx : ‖(p : ℂ_[p]) * x‖ = ‖x‖ * (p : ℝ)⁻¹ := by rw [norm_mul, padicComplex_norm_prime₃, mul_comm]
  have hlt : ‖x ^ p‖ < ‖(p : ℂ_[p]) * x‖ := by
    rw [hpx]; refine lt_of_le_of_lt hxp ?_
    rw [sq]; exact mul_lt_mul_of_pos_left hc hx0
  have heq : ‖(p : ℂ_[p]) * x + x ^ p‖ = ‖(p : ℂ_[p]) * x‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hlt), max_eq_left hlt.le]
  rw [heq, hpx] at hb
  have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
  have : ‖x‖ * (p : ℝ)⁻¹ ≤ ‖x‖ * ‖x‖ * (p : ℝ)⁻¹ := by rw [sq] at hb; exact hb
  have h3 : 1 ≤ ‖x‖ := by
    have := le_of_mul_le_mul_right (by linarith : ‖x‖ * 1 * (p : ℝ)⁻¹ ≤ ‖x‖ * ‖x‖ * (p : ℝ)⁻¹)
      hpi
    exact le_of_mul_le_mul_left this hx0
  have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  linarith

theorem root_grow : ∀ k, (p : ℝ)⁻¹ ≤ ‖ζ (k + 1) - 1‖ ∧
    (p : ℝ)⁻¹ ≤ ‖ζ (k + 1) - 1‖ ^ (p ^ k) := by
  intro k
  induction k with
  | zero => simpa using inv_prime_le_norm_rootSeq_one_sub_one ζ h0 hs h1
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set x := ζ (k + 2) - 1 with hxdef
    have hx1 : ‖x‖ ≤ 1 := norm_rootSeq_sub_one_le_one ζ h0 hs _
    have hxl : ‖x‖ < 1 := norm_rootSeq_sub_one_lt_one ζ h0 hs _
    have hz : ζ (k + 1) - 1 = x ^ p + ((x + 1) ^ p - 1 - x ^ p) := by
      rw [hxdef, sub_add_cancel, hs]; ring
    have hst := norm_add_one_pow_sub_one_sub_pow_le x hx1
    have hle : ‖ζ (k + 1) - 1‖ ≤ max (‖x‖ ^ p) (‖x‖ * (p : ℝ)⁻¹) := by
      rw [hz]; refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_pow]; exact max_le_max le_rfl hst
    have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
    have hcase : ‖ζ (k + 1) - 1‖ ≤ ‖x‖ ^ p := by
      rcases le_total (‖x‖ * (p : ℝ)⁻¹) (‖x‖ ^ p) with h | h
      · exact hle.trans (max_le le_rfl h)
      · rw [max_eq_right h] at hle
        have : ‖x‖ * (p : ℝ)⁻¹ < (p : ℝ)⁻¹ := by nlinarith
        linarith
    have hxpx : ‖x‖ ^ p ≤ ‖x‖ := pow_le_of_le_one (norm_nonneg _) hx1 hp.out.ne_zero
    refine ⟨ih1.trans (hcase.trans hxpx), ?_⟩
    show (p : ℝ)⁻¹ ≤ ‖x‖ ^ (p ^ (k + 1))
    rw [pow_succ', pow_mul]
    exact ih2.trans (pow_le_pow_left₀ (norm_nonneg _) hcase _)

theorem root_big (la k : ℕ) (hk : la < p ^ k) :
    0 < ‖ζ (k + 1) - 1‖ ∧ ‖ζ (k + 1) - 1‖ < 1 ∧ (p : ℝ)⁻¹ < ‖ζ (k + 1) - 1‖ ^ la := by
  obtain ⟨g1, g2⟩ := root_grow ζ h0 hs h1 k
  have hpi : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
  have hpos : 0 < ‖ζ (k + 1) - 1‖ := lt_of_lt_of_le hpi g1
  have hlt := norm_rootSeq_sub_one_lt_one ζ h0 hs (k + 1)
  exact ⟨hpos, hlt, lt_of_le_of_lt g2 (pow_lt_pow_right_of_lt_one₀ hpos hlt hk)⟩

end roots

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
