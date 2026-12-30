import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms

namespace Series
open PowerSeries IsUltrametricDist Finset

section Ultrametric
variable {K : Type} [NormedField K] [IsUltrametricDist K]

variable (K) in
def integralBelow (N : ℕ) : Subring K⟦X⟧ where
  carrier := {F | ∀ i < N, ‖coeff i F‖ ≤ 1}
  zero_mem' i _ := by simp
  one_mem' i _ := by rw [coeff_one]; split_ifs <;> simp
  add_mem' hF hG i hi := by
    rw [map_add]
    exact (norm_add_le_max _ _).trans (max_le (hF i hi) (hG i hi))
  neg_mem' hF i hi := by simpa using hF i hi
  mul_mem' hF hG i hi := by
    rw [coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a ha => ?_
    have : a.1 + a.2 = i := by simpa using ha
    exact (norm_mul_le_of_le (hF _ (by omega)) (hG _ (by omega))).trans (one_mul _).le

theorem C_mem_integralBelow {a : K} (ha : ‖a‖ ≤ 1) (N : ℕ) : C a ∈ integralBelow K N := fun i _ => by
  rw [coeff_C]
  split_ifs <;> simp [ha]

theorem norm_add_lt_one {a b : K} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (norm_add_le_max _ _).trans_lt (max_lt ha hb)

theorem norm_coeff_le_one {F : K⟦X⟧} {e i : ℕ} (h : ‖coeff i (F - X ^ e)‖ < 1) : ‖coeff i F‖ ≤ 1 := by
  rw [← sub_add_cancel F (X ^ e), map_add]
  refine (norm_add_le_max _ _).trans (max_le h.le ?_)
  rw [coeff_X_pow]
  split_ifs <;> simp

theorem mem_integralBelow_of_eq {B W V : K⟦X⟧} (h₀ : constantCoeff B = 0) (h : B = B ^ 2 * W - V)
    (hV : ∀ N, V ∈ integralBelow K N) (hW : ∀ N, B ∈ integralBelow K N → W ∈ integralBelow K N)
    (N : ℕ) : B ∈ integralBelow K N := by
  induction N with
  | zero => exact fun i hi => absurd hi i.not_lt_zero
  | succ N ih =>
    rw [h, sq, mul_assoc]
    refine sub_mem (fun i hi => ?_) (hV _)
    rw [coeff_mul]
    refine norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a ha => ?_
    have : a.1 + a.2 = i := by simpa using ha
    by_cases h₁ : a.1 = 0
    · simp [h₁, h₀]
    by_cases h₂ : a.2 = 0
    · simp [h₂, h₀]
    exact (norm_mul_le_of_le (ih _ (by omega))
      ((integralBelow K N).mul_mem ih (hW N ih) _ (by omega))).trans (one_mul _).le

end Ultrametric

theorem X_pow_dvd_sub_sum {K : Type} [Field K] [CharZero K] {U G : K⟦X⟧} (hU : constantCoeff U = 1)
    (hG : constantCoeff G = 0) (h : derivative (R := K) U = derivative (R := K) G * U) (N : ℕ) :
    X ^ N ∣ U - ∑ m ∈ range N, (m.factorial : K)⁻¹ • G ^ m := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hm (m : ℕ) : derivative (R := K) (((m + 1).factorial : K)⁻¹ • G ^ (m + 1)) =
        derivative (R := K) G * (m.factorial : K)⁻¹ • G ^ m := by
      rw [Derivation.map_smul, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul K, smul_smul,
        Nat.factorial_succ, Nat.cast_mul, mul_inv_rev,
        inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 m.succ_ne_zero), mul_smul_comm, mul_comm]
      rfl
    have hd : X ^ N ∣ derivative (R := K) (U - ∑ m ∈ range (N + 1), (m.factorial : K)⁻¹ • G ^ m) := by
      convert ih.mul_left (derivative (R := K) G) using 1
      rw [sum_range_succ', map_sub, map_add, map_sum, h, mul_sub, mul_sum]
      simp only [hm]
      simp
    rw [X_pow_dvd_iff] at hd ⊢
    rintro (_ | i) hi
    · simp [sum_range_succ', hU, hG]
    · have := hd i (by omega)
      rw [coeff_derivative] at this
      exact (mul_eq_zero.1 this).resolve_right (Nat.cast_add_one_ne_zero i)

theorem exists_one_add_pow_eq {R : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (x : R) :
    ∃ q, (∀ T : Subring R, x ∈ T → q ∈ T) ∧ (1 + x) ^ p = 1 + p * x + x ^ p + p * x ^ 2 * q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  refine ⟨∑ k ∈ range m, ((m + 2).choose (k + 2) / (m + 2) : ℕ) * x ^ k,
    fun T hx => sum_mem fun k _ => mul_mem (natCast_mem _ _) (pow_mem hx _), ?_⟩
  have h : ∀ k ∈ range m, (m + 2 : ℕ) * x ^ 2 * (((m + 2).choose (k + 2) / (m + 2) : ℕ) * x ^ k) =
      x ^ (k + 1 + 1) * (m + 2).choose (k + 1 + 1) := fun k hk => by
    conv_rhs => rw [← Nat.mul_div_cancel' (hp.dvd_choose_self (k := k + 1 + 1) (by omega)
      (by have := mem_range.1 hk; omega)), Nat.cast_mul]
    ring
  rw [mul_sum, sum_congr rfl h, add_comm 1 x, add_pow, sum_range_succ, sum_range_succ', sum_range_succ']
  simp only [one_pow, mul_one, zero_add, Nat.choose_self, Nat.choose_one_right, Nat.choose_zero_right]
  push_cast
  ring

variable {p : ℕ} [hp : Fact p.Prime] {ϖ : ℂ_[p]}

theorem norm_natCast_eq {m : ℕ} (hm : m ≠ 0) : ‖(m : ℂ_[p])‖ = ((p : ℝ) ^ padicValNat p m)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',
    Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hm)]
  simp

theorem norm_prime : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by simp [norm_natCast_eq hp.out.ne_zero]

theorem norm_prime_lt_one : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_prime]
  exact inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.out.one_lt)

theorem norm_inv_succ_le (i : ℕ) : ‖((i : ℂ_[p]) + 1)⁻¹‖ ≤ 2 ^ i := by
  rw [← Nat.cast_succ, norm_inv, norm_natCast_eq i.succ_ne_zero, inv_inv]
  exact_mod_cast (Nat.le_of_dvd i.succ_pos pow_padicValNat_dvd).trans i.lt_two_pow_self

theorem norm_pow_div_factorial_le (m : ℕ) : ‖(p : ℂ_[p]) ^ m / (m + 1).factorial‖ ≤ 1 := by
  rw [norm_div, norm_pow, norm_prime, norm_natCast_eq (Nat.factorial_ne_zero _), inv_pow, inv_div_inv]
  exact div_le_one_of_le₀ (pow_le_pow_right₀ (Nat.one_le_cast.2 hp.out.pos)
    (Nat.le_of_lt_succ (padicValNat_factorial_lt_of_ne_zero p m.succ_ne_zero))) (by positivity)

theorem norm_coeff_sub_lt (h₀ : ϖ ≠ 0) (h₁ : ‖ϖ‖ < 1) {U V H : ℂ_[p]⟦X⟧} (hU : constantCoeff U = 1)
    (hH₀ : constantCoeff H = 0) (hH : ∀ i, ‖coeff i H‖ ≤ 1) (hV : U = 1 + (p * ϖ) • V)
    (h : derivative (R := ℂ_[p]) U = derivative (R := ℂ_[p]) ((p * ϖ) • H) * U) (i : ℕ) :
    ‖coeff i (V - H)‖ < 1 := by
  have he := X_pow_dvd_iff.1 (X_pow_dvd_sub_sum hU (by simp [hH₀]) h (i + 1 + 1)) i (by omega)
  rw [sum_range_succ', sum_range_succ', hV] at he
  simp only [map_sub, map_add, map_sum, smul_pow, map_smul, smul_eq_mul, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_mul] at he
  have hs : coeff i (V - H) = ∑ m ∈ range i,
      ϖ ^ (m + 1) * ((p : ℂ_[p]) ^ (m + 1) / (m + 1 + 1).factorial) * coeff i (H ^ (m + 1 + 1)) := by
    apply mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 hp.out.ne_zero) h₀)
    rw [mul_sum, map_sub]
    refine Eq.trans (b := ∑ m ∈ range i, ((m + 1 + 1).factorial : ℂ_[p])⁻¹ *
      ((p * ϖ) ^ (m + 1 + 1) * coeff i (H ^ (m + 1 + 1)))) ?_ (sum_congr rfl fun m _ => by ring)
    linear_combination he
  rw [hs]
  refine (norm_sum_le_of_forall_le_of_nonneg (norm_nonneg ϖ) fun m _ => ?_).trans_lt h₁
  refine (norm_mul_le_of_le (norm_mul_le_of_le (norm_pow _ _).le (norm_pow_div_factorial_le _))
    ((integralBelow _ (i + 1)).pow_mem (x := H) (fun k _ => hH k) _ i i.lt_succ_self)).trans ?_
  simpa using pow_le_of_le_one (norm_nonneg ϖ) h₁.le m.succ_ne_zero

theorem artinSchreier_of_derivative (hϖ : ϖ ^ (p - 1) = -p) (h₀ : ϖ ≠ 0) (h₁ : ‖ϖ‖ < 1)
    {B H : ℂ_[p]⟦X⟧} {e : ℕ} (hB : constantCoeff B = 0) (hH₀ : constantCoeff H = 0)
    (hH : ∀ i, ‖coeff i (H - X ^ e)‖ < 1)
    (h : derivative (R := ℂ_[p]) (1 + C ϖ * B) = C (-ϖ) * derivative (R := ℂ_[p]) H * (1 + C ϖ * B))
    (i : ℕ) : ‖coeff i B‖ ≤ 1 ∧ ‖coeff i (B ^ p - B - X ^ e)‖ < 1 := by
  obtain ⟨q, hq, he⟩ := exists_one_add_pow_eq hp.out (C ϖ * B)
  set V := B ^ p - B - C ϖ * (B ^ 2 * q) with hV
  have hVH : ∀ i, ‖coeff i (V - H)‖ < 1 := by
    refine norm_coeff_sub_lt (neg_ne_zero.2 h₀) (by rwa [norm_neg]) (U := (1 + C ϖ * B) ^ p)
      (by simp [hB]) hH₀ (fun i => norm_coeff_le_one (hH i)) ?_ ?_
    · rw [he, mul_pow, ← map_pow, ← pow_sub_one_mul hp.out.ne_zero ϖ, hϖ, smul_eq_C_mul, hV]
      simp only [map_mul, map_neg, map_natCast]
      ring
    · rw [Derivation.leibniz_pow, h, Derivation.map_smul, ← pow_sub_one_mul hp.out.ne_zero (1 + C ϖ * B),
        smul_eq_C_mul, map_mul, map_natCast, nsmul_eq_mul, smul_eq_mul]
      ring
  have hVX (i : ℕ) : ‖coeff i (V - X ^ e)‖ < 1 := by
    rw [← sub_add_sub_cancel V H, map_add]
    exact norm_add_lt_one (hVH i) (hH i)
  have hC := C_mem_integralBelow h₁.le
  have hint := mem_integralBelow_of_eq (W := B ^ (p - 2) - C ϖ * q) (V := V) hB
    (by rw [hV, ← pow_sub_mul_pow B hp.out.two_le]; ring) (fun N i _ => norm_coeff_le_one (hVX i))
    (fun N hN => sub_mem (pow_mem hN _) (mul_mem (hC N) (hq _ (mul_mem (hC N) hN)))) (i + 1)
  refine ⟨hint i i.lt_succ_self, ?_⟩
  rw [show B ^ p - B - X ^ e = V - X ^ e + C ϖ * (B ^ 2 * q) by rw [hV]; ring, map_add, coeff_C_mul]
  refine norm_add_lt_one (hVX i) ((norm_mul_le_of_le le_rfl ((integralBelow _ _).mul_mem (pow_mem hint 2)
    (hq _ (mul_mem (hC _) hint)) i i.lt_succ_self)).trans_lt (by rwa [mul_one]))

theorem exists_scale {c : ℂ_[p]} (hc : c ≠ 0) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) {K : Set ℂ_[p]} (hK : Dense K) :
    ∃ j : ℕ, ∃ r ∈ K, ‖r‖ < δ ∧ ‖c * r ^ (n + 1) / p ^ j - 1‖ < 1 := by
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (mul_pos (pow_pos hδ (n + 1)) (norm_pos_iff.2 hc))
    (norm_prime_lt_one (p := p))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ j / c) n.add_one_pos
  refine ⟨j, hK.exists_mem_open (U := {r | ‖r‖ < δ ∧ ‖c * r ^ (n + 1) / p ^ j - 1‖ < 1})
    ((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const))
    ⟨r, lt_of_pow_lt_pow_left₀ (n + 1) hδ.le ?_, ?_⟩⟩
  · rwa [← norm_pow, hr, norm_div, norm_pow, div_lt_iff₀ (norm_pos_iff.2 hc)]
  · simp [hr, mul_div_cancel₀ _ hc, hp.out.ne_zero]

theorem exists_primitive_estimate (h₀ : ϖ ≠ 0) {P : ℂ_[p]⟦X⟧} (hP : ∀ i, ‖coeff i P‖ ≤ 1) {n : ℕ}
    (hn : P.order = n) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ_[p]} (hK : Dense K) :
    ∃ j : ℕ, ∃ r ∈ K, r ≠ 0 ∧ ‖r‖ < ε ∧ ∀ (i : ℕ) (L : ℂ_[p]),
      ‖coeff i P - p ^ j * L‖ ≤ ‖(p : ℂ_[p])‖ ^ j →
      ‖r ^ (i + 1) * L / ((i + 1) * ϖ) - if i = n then 1 else 0‖ < 1 := by
  obtain ⟨hc, hlt⟩ := order_eq_nat.1 hn
  have hn₀ := Nat.cast_add_one_ne_zero (R := ℂ_[p]) n
  have hpos := norm_pos_iff.2 (div_ne_zero hc hn₀)
  obtain ⟨j, r, hrK, hr, hκ⟩ := exists_scale (div_ne_zero hc (mul_ne_zero hn₀ h₀)) n
    (δ := min (min ε (1 / 2)) (min ‖ϖ‖ (‖coeff n P / (n + 1)‖ / 2 ^ (n + 1)))) (by positivity) hK
  simp only [lt_min_iff] at hr
  obtain ⟨⟨hrε, hr₂⟩, hrϖ, hrc⟩ := hr
  have hpj : (p : ℂ_[p]) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)
  have hsmall (k m : ℕ) : ‖r ^ m * (((k + m : ℕ) : ℂ_[p]) + 1)⁻¹‖ ≤ 2 ^ k := by
    refine (norm_mul_le_of_le (norm_pow _ _).le (norm_inv_succ_le _)).trans ?_
    rw [pow_add, mul_left_comm, ← mul_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  refine ⟨j, r, hrK, by rintro rfl; simp at hκ, hrε, fun i L hL => ?_⟩
  have hi₀ := Nat.cast_add_one_ne_zero (R := ℂ_[p]) i
  rw [show r ^ (i + 1) * L / ((i + 1) * ϖ) =
    r / ϖ * (r ^ i * (((0 + i : ℕ) : ℂ_[p]) + 1)⁻¹) * ((p ^ j * L - coeff i P) / p ^ j) +
      coeff i P / ((i + 1) * ϖ) * r ^ (i + 1) / p ^ j by rw [zero_add]; field_simp; ring, add_sub_assoc]
  refine norm_add_lt_one ((norm_mul_le_of_le (r₂ := 1)
    (norm_mul_le_of_le le_rfl (hsmall 0 i)) ?_).trans_lt ?_) ?_
  · rw [norm_div, norm_sub_rev, norm_pow]
    exact div_le_one_of_le₀ hL (by positivity)
  · simpa using (div_lt_one (norm_pos_iff.2 h₀)).2 hrϖ
  obtain hi | rfl | hi := lt_trichotomy i n
  · simp [hlt i hi, hi.ne]
  · simpa using hκ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.add_one_le_of_lt hi)
  have hκ' := (norm_add_le_max _ (1 : ℂ_[p])).trans (max_le hκ.le norm_one.le)
  rw [sub_add_cancel] at hκ'
  refine lt_of_le_of_lt (le_of_eq_of_le (congrArg _ ?_) (norm_mul_le_of_le (norm_mul_le_of_le
    (norm_mul_le_of_le hκ' (hP (n + 1 + m))) (norm_div r (coeff n P / (n + 1))).le) (hsmall (n + 1) m))) ?_
  · simp only [hi.ne', ↓reduceIte, sub_zero]
    field_simp
    ring
  · rwa [one_mul, one_mul, div_mul_eq_mul_div, div_lt_one hpos, ← lt_div_iff₀ (by positivity)]

end Series

open PowerSeries in
theorem exists_artinSchreier_series {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {ϖ : ℂ_[p]}
    (hϖ : ϖ ^ (p - 1) = -p) {P : PowerSeries ℂ_[p]} (hP : ∀ i, ‖coeff i P‖ ≤ 1) {n : ℕ}
    (hn : P.order = n) {ε : ℝ} (hε : 0 < ε) {K : Set ℂ_[p]} (hK : Dense K) :
    ∃ j : ℕ, ∃ r ∈ K, r ≠ 0 ∧ ‖r‖ < ε ∧ ∀ S L B : PowerSeries ℂ_[p], S.constantCoeff = 1 →
      PowerSeries.derivative (R := ℂ_[p]) S = L * S →
      (∀ i, ‖coeff i P - p ^ j * coeff i L‖ ≤ ‖(p : ℂ_[p])‖ ^ j) →
      S.rescale r = 1 + .C ϖ * B → ∀ i, ‖coeff i B‖ ≤ 1 ∧ ‖coeff i (B ^ p - B - .X ^ (n + 1))‖ < 1 := by
  have h₀ : ϖ ≠ 0 := ne_zero_pow (n := p - 1) (by omega) (by
    rw [hϖ, neg_ne_zero, Nat.cast_ne_zero]
    omega)
  have h₁ : ‖ϖ‖ < 1 := lt_of_pow_lt_pow_left₀ (p - 1) zero_le_one (by
    rw [← norm_pow, hϖ, norm_neg, one_pow]
    exact Series.norm_prime_lt_one)
  obtain ⟨j, r, hrK, hr₀, hrε, hr⟩ := Series.exists_primitive_estimate (neg_ne_zero.2 h₀) hP hn hε hK
  refine ⟨j, r, hrK, hr₀, hrε, fun S L B hS hSL hL hB => ?_⟩
  set H : ℂ_[p]⟦X⟧ := X * mk fun i => r ^ (i + 1) * coeff i L / ((i + 1) * -ϖ) with hH
  refine Series.artinSchreier_of_derivative hϖ h₀ h₁ (H := H) ?_ (by simp [hH]) ?_ ?_
  · have := congrArg (coeff 0) hB
    rw [coeff_rescale] at this
    simpa [hS, h₀] using this
  · rintro (_ | i)
    · simp [hH]
    · simpa [hH, coeff_X_pow] using hr i _ (hL i)
  · have hd : C (-ϖ) * derivative (R := ℂ_[p]) H = C r * rescale r L := by
      ext i
      have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) i
      rw [coeff_C_mul, coeff_C_mul, coeff_derivative, hH, coeff_succ_X_mul, coeff_mk, coeff_rescale]
      field_simp
      ring
    rw [← hB, hd, mul_assoc, ← map_mul, ← hSL]
    ext i
    simp only [coeff_C_mul, coeff_derivative, coeff_rescale]
    ring

end MainClauses.AnabelianReciprocity.PadicSection.Forms
