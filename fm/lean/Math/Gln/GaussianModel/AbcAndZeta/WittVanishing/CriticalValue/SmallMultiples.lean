import Gln.ForMathlib.NumberField.Ideal.Generators
import Gln.ForMathlib.NumberField.Presentation.Separation
import Gln.ForMathlib.NumberField.Prime.Counting
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Real Finset MvPolynomial

noncomputable section

namespace WittVanishing

open Polynomial in
theorem eq_zero_of_sum_mul_inv_pow_eq_zero {H m : ℕ} (pos : 0 < H) {c : Fin m → ℤ}
    (lt : ∀ j, |c j| < H) (eq : ∑ i : Fin m, c i * (H : ℚ)⁻¹ ^ (i : ℕ) = 0) : c = 0 := by
  let P := ofFn m c
  have coeff_lt (i) : |P.coeff i| < H := by
    obtain lt_m | le := lt_or_ge i m <;> simp [P, *]
  have root : P.aeval (H : ℚ)⁻¹ = 0 := by simpa [P, ofFn_eq_sum_monomial] using eq
  have dvd := den_dvd_of_is_root root
  rw [← Int.natAbs_dvd, Rat.isFractionRingDen, Rat.inv_natCast_den_of_pos pos] at dvd
  simpa [P, map_eq_zero_iff _ (injective_ofFn m)] using Int.eq_zero_of_abs_lt_dvd dvd (coeff_lt _)

variable {F : Type} [Field F] [NumberField F] {S S' : Finset (𝓞 F)} {a : 𝓞 F} {Y : ℝ} {j k : ℕ}

namespace IntegerVarPolynomial

def smallMultiples (S : Finset (𝓞 F)) (Y : ℝ) (a : F) (k : ℕ) :
    Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {p | IsShort ℤ S Y k p ∧ ∃ q : 𝓞 F, value p = a * q ∧ house (q : F) ≤ Y ^ k}

theorem smallMultiples_mono {a : F} (hY : 1 ≤ Y) (hk : j ≤ k) (hS : S ⊆ S') :
    smallMultiples S Y a j ≤ smallMultiples S' Y a k :=
  Submodule.span_mono fun _ ⟨short, q, eq, le⟩ =>
    ⟨short.mono hY hk hS, q, eq, le.trans (pow_le_pow_right₀ hY hk)⟩

theorem sub_mem_smallMultiples {P P' : IntegerVarPolynomial F} {q : 𝓞 F} {η : F} (hY : 2 ≤ Y)
    (ha : a ≠ 0) (short : IsShort ℤ S Y k P) (short' : IsShort ℤ S Y k P')
    (eq : value P - value P' = a * q) (near : house ((value P - η) / a) ≤ Y ^ k)
    (near' : house ((value P' - η) / a) ≤ Y ^ k) : P - P' ∈ smallMultiples S Y a (k + 1) := by
  refine Submodule.subset_span ⟨short.sub hY short', q, by rwa [map_sub], ?_⟩
  calc house (q : F) = house ((value P - η) / a - (value P' - η) / a) := by simp [← sub_div, eq, ha]
    _ ≤ Y ^ (k + 1) := by
        have := short.pow_nonneg
        grw [house_sub_le, near, near', ← mul_two, pow_succ, hY]

end IntegerVarPolynomial

open IntegerVarPolynomial

structure BoundsResidues (Y : ℝ) (a : 𝓞 F) : Prop where
  ne_zero : a ≠ 0
  mul_le : exp (2 * logDegreeRootDiscr F) * house (a : F) ≤ Y

namespace BoundsResidues

variable (h : BoundsResidues Y a)
include h

theorem one_le_house : 1 ≤ house (a : F) :=
  one_le_house_of_isIntegral a.isIntegral_coe (by simpa using h.ne_zero)

theorem boundsDegreeDiscr : BoundsDegreeDiscr F Y :=
  ⟨(le_mul_of_one_le_right (exp_nonneg _) h.one_le_house).trans h.mul_le⟩

theorem exists_dvd_sub_and_house_le (x : 𝓞 F) {ξ : F} (hξ : house ξ ≤ 1) :
    ∃ t : 𝓞 F, a ∣ t - x ∧ house ((t - ξ) / a : F) ≤ Y ∧ house (t : F) ≤ Y := by
  obtain ⟨q, near⟩ : ∃ q : 𝓞 F, house ((x - ξ) / a - q : F) ≤ exp (logDegreeRootDiscr F) := by
    simpa [house_le_iff_forall_embedding] using
      exists_integer_norm_sub_le (x := fun σ => σ ((x - ξ) / a : F)) (by simp)
  have t_eq : (x - q * a : 𝓞 F) = ξ + ((x - ξ) / a - q) * a := by
    simp [sub_mul, h.ne_zero, ← add_sub_assoc]
  refine ⟨x - q * a, by simp, ?_, ?_⟩
  · simpa [t_eq, h.ne_zero] using near.trans h.boundsDegreeDiscr.coveringConstant_le
  have two_le : 2 ≤ exp (logDegreeRootDiscr F) := by
    linarith [add_one_le_exp (logDegreeRootDiscr F), one_le_logDegreeRootDiscr F]
  have one_le := h.one_le_house
  calc _ ≤ 1 + exp (logDegreeRootDiscr F) * house (a : F) := by
        grw [t_eq, house_add_le, house_mul_le, near, hξ]
    _ ≤ 2 * (exp (logDegreeRootDiscr F) * house (a : F)) := by nlinarith
    _ ≤ Y := by grw [two_le, ← mul_assoc, ← exp_add, ← two_mul, h.mul_le]

theorem exists_isShort_value_near_pow (u : 𝓞 F) {ξ : F} (hξ : house ξ ≤ 1) (l : ℕ) :
    ∃ U : Finset (𝓞 F), #U ≤ l ∧ (∀ t ∈ U, house (t : F) ≤ Y) ∧ ∀ i < 2 ^ l,
      ∃ p, IsShort ℤ U Y l p ∧ (∃ q : 𝓞 F, u ^ i = value p + q * a) ∧
        house ((value p - ξ ^ i) / a) ≤ Y ^ (2 * l) := by
  classical
  have one_le := h.boundsDegreeDiscr.one_le
  have pow_le (i : ℕ) : house (ξ ^ i) ≤ 1 :=
    (GeneralLemmas.house_pow ..).trans_le (pow_le_one₀ (house_nonneg _) hξ)
  induction l with
  | zero => exact ⟨∅, le_rfl, by simp, fun i hi => ⟨1, isShort_one, by simp_all [house]⟩⟩
  | succ l ih =>
    obtain ⟨U, card_le, house_le, powers⟩ := ih
    obtain ⟨t, ⟨r, t_eq⟩, t_near, t_le⟩ :=
      h.exists_dvd_sub_and_house_le (u ^ 2 ^ l) (pow_le (2 ^ l))
    refine ⟨insert t U, by grw [card_insert_le, card_le], by simpa [t_le], fun i hi => ?_⟩
    obtain lt | le := lt_or_ge i (2 ^ l)
    · obtain ⟨p, short, congruent, near⟩ := powers i lt
      exact ⟨p, short.mono one_le l.le_succ (subset_insert t U), congruent,
        near.trans (pow_le_pow_right₀ one_le (by omega))⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨p, short, ⟨q, p_eq⟩, near⟩ := powers i (by omega)
    refine ⟨p * X t, (short.mono one_le le_rfl (subset_insert t U)).mul
      (isShort_X one_le (mem_insert_self t U) t_le), ⟨q * t - u ^ i * r, ?_⟩, ?_⟩
    · have t_eq : (t - u ^ 2 ^ l : F) = a * r := mod_cast t_eq
      push_cast [map_mul, value_X]
      linear_combination t * p_eq - u ^ i * t_eq
    calc _ = house ((value p - ξ ^ i) / a * t + ξ ^ i * ((t - ξ ^ 2 ^ l) / a)) := by
          rw [map_mul, value_X]
          ring_nf
      _ ≤ Y ^ (2 * l) * Y + Y ^ (2 * l) * Y := by
          grw [house_add_le, house_mul_le, house_mul_le, near, t_le, t_near,
            (pow_le i).trans (one_le_pow₀ one_le (n := 2 * l))] <;> exact house_nonneg _
      _ ≤ _ := by grw [← mul_two, h.boundsDegreeDiscr.two_le, mul_add_one, pow_succ, pow_succ]

theorem exists_eq_value_add_mul {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ G : Finset (𝓞 F), #G ≤ (l + 2) * l ∧ (∀ x ∈ G, house (x : F) ≤ Y) ∧
      ∀ x : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ G ((l + 2) * l), ∃ q : 𝓞 F, x = value c + q * a := by
  classical
  obtain ⟨s, card_le, generates⟩ :=
    exists_card_le_generators_mod_ideal hl (I := .span {a}) (by simpa using h.ne_zero)
  choose U card_U house_le powers using fun g =>
    h.exists_isShort_value_near_pow g (ξ := 0) (by simp [house]) l
  let G := s.biUnion U
  refine ⟨G, by grw [card_biUnion_le_card_mul _ _ l fun g _ => card_U g, card_le],
    fun x hx => (mem_biUnion.1 hx).elim fun g hg => house_le g x hg.2, fun x => ?_⟩
  let V (k) : Submodule ℤ (𝓞 F) :=
    { carrier := {x | ∃ c ∈ ofDegreeLE ℤ G k, ∃ q : 𝓞 F, x = value c + q * a}
      zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
      add_mem' := fun ⟨c, hc, q, eq⟩ ⟨c', hc', q', eq'⟩ =>
        ⟨c + c', add_mem hc hc', q + q', by simp [eq, eq', add_mul, add_add_add_comm]⟩
      smul_mem' := fun z _ ⟨c, hc, q, eq⟩ =>
        ⟨z • c, zsmul_mem hc z, z • q, by simp [eq, mul_add, mul_assoc]⟩ }
  have : SetLike.GradedMonoid V :=
    { one_mem := ⟨1, one_mem_ofDegreeLE, 0, by simp⟩
      mul_mem := fun _ _ x y ⟨c, hc, q, eq⟩ ⟨c', hc', q', eq'⟩ =>
        ⟨c * c', SetLike.mul_mem_graded hc hc', q * y + q' * x - q * q' * a, by
          simp [eq, eq']
          ring⟩ }
  have pow_mem (g) (hg : g ∈ s) (i : ℕ) (hi : i < 2 ^ l) : g ^ i ∈ V l :=
    have ⟨p, short, congruent, _⟩ := powers g i hi
    ⟨p, ofDegreeLE_mono le_rfl (subset_biUnion_of_mem U hg) short.mem, by simpa using congruent⟩
  obtain ⟨r, hr, near⟩ := generates x
  obtain ⟨q', eq'⟩ := Ideal.mem_span_singleton'.1 near
  obtain ⟨c, hc, q, eq⟩ := adjoin_le_of_pow_mem hl pow_mem hr
  refine ⟨c, ofDegreeLE_mono (by gcongr) subset_rfl hc, q + q', ?_⟩
  simp [eq_add_of_sub_eq' eq'.symm, eq, add_mul, add_assoc]

theorem exists_nat_mem_Ioc_isCoprime {Z : ℝ} (hZ : Y ^ 3 ≤ Z) :
    ∃ H : ℕ, (H : ℝ) ∈ Set.Ioc Z (Z ^ 2) ∧ IsCoprime (H : 𝓞 F) a := by
  have seven_le : 7 ≤ Y := h.boundsDegreeDiscr.seven_le
  have le_Z : 7 ^ 2 * Y ≤ Z := by grw [← hZ, pow_succ Y, ← seven_le]
  have log_norm_le : finrank ℚ F * meanLogAbs (a : F) ≤ Y := by
    have house_nonneg := house_nonneg (a : F)
    calc _ ≤ finrank ℚ F * house (a : F) := by
          grw [meanLogAbs_le_log_of_house_le h.one_le_house le_rfl, log_le_self house_nonneg]
      _ ≤ Y := by grw [BoundsDegreeDiscr.finrank_le ⟨le_rfl⟩, h.mul_le]
  obtain ⟨H, -, hH⟩ : ∃ H : ℕ, H.Prime ∧ (H : ℝ) ∈ Set.Ioc Z (Z ^ 2) ∧ IsCoprime (H : 𝓞 F) a :=
    (outsideFewPrimes_isCoprime h.ne_zero).exists_prime_mem_Ioc_sq (by linarith : 100 ≤ Z)
      (by linarith : 4 * (finrank ℚ F * meanLogAbs (a : F)) ≤ Z)
  exact ⟨H, hH⟩

theorem exists_isShort_sub_inv_pow_mem_smallMultiples {H : ℕ} (coprime : IsCoprime (H : 𝓞 F) a)
    (pos : 0 < H) (H_le : H ≤ Y ^ k)
    (l : ℕ) : ∃ U : Finset (𝓞 F), #U ≤ l ∧ (∀ t ∈ U, house (t : F) ≤ Y) ∧ ∀ i < 2 ^ l,
      ∃ p, IsShort ℤ U Y l p ∧ p - (H : ℚ)⁻¹ ^ i • 1 ∈ smallMultiples U Y a (k + 2 * l + 1) := by
  have one_le := h.boundsDegreeDiscr.one_le
  have two_le := h.boundsDegreeDiscr.two_le
  obtain ⟨u, v, bezout⟩ := coprime
  replace bezout : (u * H + v * a : F) = 1 := mod_cast bezout
  let ξ := (H : F)⁻¹
  have ξ_le : house ξ ≤ 1 := house_le_iff_forall_embedding.2 fun σ => by
    simp [ξ, inv_le_one_of_one_le₀, pos.nat_succ_le]
  obtain ⟨U, card_le, house_le, powers⟩ := h.exists_isShort_value_near_pow u ξ_le l
  choose! p short congruent near using powers
  refine ⟨U, card_le, house_le, fun i hi => ⟨p i, short i hi, ?_⟩⟩
  have short_le (i) (hi : i < 2 ^ l) : IsShort ℤ U Y (k + 2 * l) (p i) := (short i hi).mono one_le
  have near_le (i : ℕ) (hi : i < 2 ^ l) : house ((value (p i) - ξ ^ i) / a) ≤ Y ^ (k + 2 * l) :=
    (near i hi).trans (pow_le_pow_right₀ one_le le_add_self)
  induction i with
  | zero =>
    obtain ⟨q, eq⟩ := congruent 0 hi
    simpa using sub_mem_smallMultiples (q := -q) two_le h.ne_zero (short_le 0 hi)
      (isShort_one.mono one_le) (by push_cast [map_one]; linear_combination -eq) (near_le 0 hi)
      (by simpa [house] using by positivity)
  | succ i ih =>
    have lt : i < 2 ^ l := by omega
    obtain ⟨q, eq⟩ := congruent i lt
    obtain ⟨q', eq'⟩ := congruent (i + 1) hi
    let P := (H : ℤ) • p (i + 1)
    have P_short : IsShort ℤ U Y (k + l) P := (short _ hi).smul (by simpa [house])
    have P_value : value P = H * value (p (i + 1)) := by simp [P]
    have value_eq : value (p i) - value P = a * (u ^ i * v - q + H * q' : 𝓞 F) := by
      push_cast [P_value]
      linear_combination H * eq' - eq - u ^ i * bezout
    have P_near : house ((value P - ξ ^ i) / a) ≤ Y ^ (k + 2 * l) := by
      have error_eq : value P - ξ ^ i = H * (value (p (i + 1)) - ξ ^ (i + 1)) := by
        simp [P_value, ξ, mul_sub, pow_succ', pos.ne']
      grw [error_eq, mul_div_assoc, house_nat_mul, near _ hi, H_le, pow_add]
    have step : p i - P ∈ smallMultiples U Y a (k + 2 * l + 1) :=
      sub_mem_smallMultiples two_le h.ne_zero (short_le i lt) (P_short.mono one_le) value_eq
        (near_le i lt) P_near
    have split : p (i + 1) - (H : ℚ)⁻¹ ^ (i + 1) • 1 =
        (H : ℚ)⁻¹ • (p i - (H : ℚ)⁻¹ ^ i • 1 - (p i - P)) := by
      unfold P
      match_scalars <;> simp [pow_succ', pos.ne']
    rw [split]
    exact Submodule.smul_mem _ _ (sub_mem (ih lt) step)

theorem exists_one_mem_smallMultiples {r : ℕ} (hr : 2 * finrank ℚ F ≤ 2 ^ r) : ∃ U : Finset (𝓞 F),
    #U ≤ r ∧ (∀ x ∈ U, house (x : F) ≤ Y) ∧ 1 ∈ smallMultiples U Y a ((r + 3) * 2 + 2 * r + 1) := by
  have one_le := h.boundsDegreeDiscr.one_le
  obtain ⟨H, ⟨lt_H, H_le⟩, coprime⟩ :=
    h.exists_nat_mem_Ioc_isCoprime (Z := Y ^ (r + 3)) (pow_le_pow_right₀ one_le (by omega))
  have pos : 0 < H := Nat.cast_pos.1 (lt_H.trans' (by positivity))
  obtain ⟨U, card_le, house_le, powers⟩ :=
    h.exists_isShort_sub_inv_pow_mem_smallMultiples coprime pos (H_le.trans_eq (pow_mul ..).symm) r
  choose p short p_mem using fun i : Fin (2 * finrank ℚ F) => powers i (i.2.trans_le hr)
  refine ⟨U, card_le, house_le, ?_⟩
  set N := smallMultiples U Y a _
  obtain ⟨c, c_ne, c_le, value_eq⟩ := exists_value_sum_zsmul_eq_zero h.boundsDegreeDiscr short
  have relation_mem : ∑ i, c i • p i ∈ N := Submodule.subset_span
    ⟨(isShort_sum_zsmul h.boundsDegreeDiscr short c_le).mono one_le, 0, by simpa using value_eq,
      by simpa [house] using by positivity⟩
  let κ := ∑ i : Fin (2 * finrank ℚ F), c i * (H : ℚ)⁻¹ ^ (i : ℕ)
  have constant_mem : κ • 1 ∈ N := by
    convert sub_mem relation_mem (sum_mem fun i (_ : i ∈ univ) ↦ zsmul_mem (p_mem i) (c i))
    simp only [κ, smul_sub, sum_sub_distrib, Int.cast_smul_eq_zsmul, sub_sub_cancel, sum_smul,
      mul_smul]
  have ne_zero : κ ≠ 0 :=
    mt (eq_zero_of_sum_mul_inv_pow_eq_zero pos fun i => mod_cast (c_le i).trans_lt lt_H) c_ne
  exact (N.smul_mem_iff ne_zero).1 constant_mem

end BoundsResidues

end WittVanishing
