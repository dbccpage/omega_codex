import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.SimpleZeros

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open Polynomial Finset

theorem valuation_mul_lt_one_of_mem₇ {F : Type*} [Field F] (U : ValuationSubring F) {a b : F} (ha : U.valuation a < 1) (hb : b ∈ U) :
    U.valuation (a * b) < 1 := by
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le ha ((U.valuation_le_one_iff b).2 hb)

theorem exists_mem_one_add_mul_pow_prime_pow_eq {F : Type*} [Field F] (U : ValuationSubring F) {p : ℕ} (hp : p.Prime) {l w : F} (hl : l ∈ U) (hl1 : (1 + l) ^ p = 1)
    (hw : w ∈ U) (m : ℕ) : ∃ q ∈ U, (1 + l * w) ^ p ^ (m + 1) = 1 - p ^ (m + 1) * l * (w ^ p - w + l * q) := by
  obtain ⟨q, h⟩ := exists_one_add_mul_pow_prime_pow_eq₂ (R := U) hp (l := ⟨l, hl⟩) (Subtype.ext (by simpa using hl1)) ⟨w, hw⟩ m
  exact ⟨q, q.2, by simpa using congrArg U.subtype h⟩

theorem kummer_to_artinSchreier_valuation {F : Type*} [Field F] (U : ValuationSubring F) {p : ℕ} (hp : p.Prime) (hp0 : (p : F) ≠ 0) {l Y G t ζ : F} {m : ℕ}
    (hl0 : l ≠ 0) (hl : U.valuation l < 1) (hl1 : (1 + l) ^ p = 1) (hG : G ∈ U) (ht : t ∈ U) (ht1 : t ^ p - t = 1)
    (hζ : IsPrimitiveRoot ζ (p ^ (m + 1))) (hY : Y ^ p ^ (m + 1) = 1 - p ^ (m + 1) * l * G) :
    (∃ a : ℕ, (ζ ^ a * Y - 1) / l ∈ U) ∧ ((Y - 1) / l ∈ U → U.valuation (((Y - 1) / l) ^ p - (Y - 1) / l - G) < 1) := by
  have hlU : l ∈ U := (U.valuation_le_one_iff l).1 hl.le
  have hμ : (p : F) ^ (m + 1) * l ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hl0
  constructor
  · by_contra hn
    push Not at hn
    have hf : ∀ T : F, T ^ p ^ (m + 1) - Y ^ p ^ (m + 1) = ∏ i ∈ range (p ^ (m + 1)), (T - ζ ^ i * Y) := fun T => by
      simpa [eval_prod] using congrArg (eval T) (X_pow_sub_C_eq_prod hζ (pow_pos hp.pos _) (rfl : Y ^ p ^ (m + 1) = _))
    have hne : ∀ a : ℕ, ζ ^ a * Y - 1 ≠ 0 := fun a h => hn a (by rw [h, zero_div]; exact U.zero_mem)
    have hs : ∀ a : ℕ, U.valuation (l / (ζ ^ a * Y - 1)) < 1 := fun a => by
      rw [← inv_div, map_inv₀]
      exact inv_lt_one_of_one_lt₀ (lt_of_not_ge fun h => hn a ((U.valuation_le_one_iff _).1 h))
    have h1 : U.valuation (∏ i ∈ range (p ^ (m + 1)), (1 - l / (ζ ^ i * Y - 1) * t) - 1) < 1 := by
      refine prod_induction _ (fun A => U.valuation (A - 1) < 1) (fun A B hA hB => ?_) (by simp) fun i _ => ?_
      · rw [show A * B - 1 = (A - 1) * (B - 1) + (A - 1) + (B - 1) by ring]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem₇ U hA ((U.valuation_le_one_iff _).1 hB.le)) hA) hB
      · simpa using valuation_mul_lt_one_of_mem₇ U (hs i) ht
    have h2 : (1 + l * t) ^ p ^ (m + 1) - Y ^ p ^ (m + 1) =
        (1 ^ p ^ (m + 1) - Y ^ p ^ (m + 1)) * ∏ i ∈ range (p ^ (m + 1)), (1 - l / (ζ ^ i * Y - 1) * t) := by
      rw [hf, hf, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have := hne i
      field_simp
      ring
    obtain ⟨q, hq, h3⟩ := exists_mem_one_add_mul_pow_prime_pow_eq U hp hlU hl1 ht m
    rw [h3, hY, ht1, one_pow] at h2
    set A := ∏ i ∈ range (p ^ (m + 1)), (1 - l / (ζ ^ i * Y - 1) * t)
    have h4 : (-1 : F) = (A - 1) * G + l * q := mul_left_cancel₀ hμ (by linear_combination h2)
    have h5 := Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem₇ U h1 hG) (valuation_mul_lt_one_of_mem₇ U hl hq)
    rw [← h4] at h5
    simp at h5
  · intro hw
    obtain ⟨q, hq, h3⟩ := exists_mem_one_add_mul_pow_prime_pow_eq U hp hlU hl1 hw m
    rw [show 1 + l * ((Y - 1) / l) = Y by field_simp; ring, hY] at h3
    have h4 : ((Y - 1) / l) ^ p - (Y - 1) / l - G = -(l * q) := mul_left_cancel₀ hμ (by linear_combination h3)
    rw [h4, Valuation.map_neg]
    exact valuation_mul_lt_one_of_mem₇ U hl hq

theorem exists_taylor_expansion_prod_zpow {F ι : Type*} [Field F] [Fintype ι] (U : ValuationSubring F) {r : F} {β : ι → F} (e : ι → ℤ)
    (hr : U.valuation r < 1) (hβ : ∀ i, β i ∈ U) (h0 : ∑ i, e i * β i = 0) :
    ∃ q ∈ U, 2 * ∏ i, (1 + r * β i) ^ e i = 2 - r ^ 2 * ∑ i, e i * β i ^ 2 + 2 * r ^ 3 * q := by
  have hrU : r ∈ U := (U.valuation_le_one_iff r).1 hr.le
  have hu : ∀ i, IsUnit (1 + (⟨r, hrU⟩ : U) * ⟨β i, hβ i⟩) := fun i => by
    rw [U.valuation_eq_one_iff]
    exact Valuation.map_one_add_of_lt _ (valuation_mul_lt_one_of_mem₇ U hr (hβ i))
  choose b hb using hu
  obtain ⟨h, q, h1, h2⟩ := prod_zpow_second_order_expansion univ hb e
  have h3 : U.subtype (∏ i, b i ^ e i : Uˣ) = ∏ i, (1 + r * β i) ^ e i := by
    have := map_prod ((U.subtype : U →* F).comp (Units.coeHom U)) (fun i => b i ^ e i) univ
    refine this.trans (prod_congr rfl fun i _ => ?_)
    rw [map_zpow]
    simp [hb]
  have h4 := congrArg U.subtype h1
  have h5 := congrArg U.subtype h2
  rw [h3] at h4
  simp only [map_add, map_mul, map_pow, map_sum, map_one, map_sub, map_ofNat, map_intCast, ValuationSubring.subtype_apply, h0] at h4 h5
  exact ⟨q, q.2, by linear_combination 2 * h4 + r ^ 2 * h5⟩

theorem norm_lt_one_of_one_add_pow_prime_eq_one {p : ℕ} [hp : Fact p.Prime] {l : PadicAlgCl p} (hl : (1 + l) ^ p = 1) : ‖l‖ < 1 := by
  have h1 : ‖1 + l‖ = 1 := by
    have := congrArg norm hl
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 this
  have h2 : ‖l‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (1 + l) (-1)
    simpa [h1] using this
  obtain ⟨r, h⟩ := exists_add_pow_prime_eq hp.1 (1 : (Valued.v : Valuation (PadicAlgCl p) NNReal).integer) ⟨l, h2⟩
  have h3 := congrArg Subtype.val h
  have hr : ‖(r : PadicAlgCl p)‖ ≤ 1 := r.2
  push_cast at h3
  have h4 : l ^ p = -(p * l * r) := by linear_combination hl - h3
  have h5 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  refine lt_of_le_of_ne h2 fun h6 => ?_
  have h7 := congrArg norm h4
  rw [norm_pow, norm_neg, norm_mul, norm_mul, h6, one_pow, mul_one] at h7
  exact absurd h7 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5 hr).ne'

end ProPGrothendieck.AbsoluteGenusZero.N
