import Gln.GaussianModel.AbcAndZeta.WittVanishing.Interpolant.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField DigitHeight WittVanishing Finset Function Matrix ParabolicBundle Real Subring

noncomputable section

open Polynomial in
theorem Polynomial.exists_one_sub_mul_X_pow_dvd (n : ℕ) {q : ℕ} (pos : 0 < q) (r : ℕ) (c : ℤ) :
    ∃ f : ℤ[X], f.natDegree ≤ r + n ∧ (1 - (q : ℤ[X]) * X) ^ n ∣ q ^ r * f - C c ∧
      ∀ l, |(f.coeff l : ℝ)| ≤ |(c : ℝ)| / q ^ r + (1 + q) ^ n := by
  set x := 1 - (q : ℤ[X]) * X
  obtain ⟨a, b, bezout⟩ : IsCoprime ((1 - X) ^ n : ℤ[X]) (X ^ r) := .pow ⟨1, 1, by simp⟩
  let R := ∑ l ∈ range r, monomial l (c * (a.coeff l * q ^ l) % q ^ r)
  have R_eq (l) : R.coeff l = c * (a.coeff l * q ^ l) % q ^ r := by
    simpa [R, Finsupp.single_apply, eq_comm (a := (0 : ℤ))] using
      fun le => ((pow_dvd_pow (q : ℤ) le).mul_left _).mul_left c
  obtain ⟨f, eq⟩ : C ((q : ℤ) ^ r) ∣ C c - R * x ^ n := by
    let θ := a.comp (C (q : ℤ) * X)
    have remainder : C ((q : ℤ) ^ r) ∣ C c * θ - R := (C_dvd_iff_dvd_coeff ..).2 fun l => by
      rw [coeff_sub, coeff_C_mul, comp_C_mul_X_coeff, R_eq]
      exact Int.dvd_self_sub_emod
    have inverse : θ * x ^ n + b.comp (C (q : ℤ) * X) * (C ((q : ℤ) ^ r) * X ^ r) = 1 := by
      have composed := congrArg (·.comp (C (q : ℤ) * X)) bezout
      simp only [add_comp, mul_comp, pow_comp, sub_comp, one_comp, X_comp, mul_pow,
        ← C_pow] at composed
      exact composed
    convert (remainder.mul_right (x ^ n)).add
      (dvd_mul_right _ (C c * b.comp (C (q : ℤ) * X) * X ^ r))
      using 1
    linear_combination -C c * inverse
  have pow_pos : (0 : ℤ) < q ^ r := by positivity
  have small (j l) : |(R * x ^ j).coeff l| ≤ q ^ r * (1 + q) ^ j := by
    induction j generalizing l with
    | zero => simpa [R_eq, abs_of_nonneg, Int.emod_nonneg _ pow_pos.ne'] using
        (Int.emod_lt_of_pos _ pow_pos).le
    | succ j ih =>
      have shifted : |(R * x ^ j * X).coeff l| ≤ (q ^ r * (1 + q) ^ j : ℤ) := by
        cases l <;> simp [ih, pow_pos, pow_nonneg, add_nonneg]
      grw [pow_succ, ← mul_assoc, mul_one_sub, mul_left_comm, coeff_sub, coeff_natCast_mul, abs_sub,
        abs_mul, ih, shifted, Nat.abs_cast]
      exact le_of_eq (by ring)
  have congruent : q ^ r * f - C c = x ^ n * -R := by
    rw [show (q ^ r : ℤ[X]) = C ((q : ℤ) ^ r) by simp]
    linear_combination -eq
  refine ⟨f, ?_, ⟨_, congruent⟩, fun l => ?_⟩
  · have degree_le : R.natDegree ≤ r := natDegree_sum_le_of_forall_le _ _ fun l hl =>
      (natDegree_monomial_le _).trans (mem_range.1 hl).le
    rw [← natDegree_C_mul pow_pos.ne', ← eq]
    unfold x
    compute_degree!
  · have le : q ^ r * |f.coeff l| ≤ |c| + q ^ r * (1 + q) ^ n := by
      grw [← abs_of_pos pow_pos, ← abs_mul, ← coeff_C_mul, ← eq, coeff_sub, abs_sub, small,
        abs_of_pos pow_pos, coeff_C]
      split_ifs <;> simp
    rw [div_add' _ _ _ (by positivity), le_div_iff₀' (by positivity), mul_comm _ (_ ^ r)]
    exact_mod_cast le


namespace FractionHeight

variable {F ι κ μ : Type} [Field F] [CharZero F] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Fintype μ] [DecidableEq μ] {d n m : ℕ} {τ : κ → F} {c : BoxExponent κ d → ℤ}
  {y w : F}

omit [CharZero F] in
theorem Interpolates.subst (hc : Interpolates n τ c y) (ε : κ ⊕ μ ≃ ι) {τ' : μ → F}
    {f : _ → BoxExponent μ d → ℤ} (hf : ∀ e, Interpolates n τ' (f e) (c e / w)) :
    Interpolates n (Sum.elim τ τ' ∘ ε.symm) (fun e => f (e ∘ ε ∘ .inl) (e ∘ ε ∘ .inr)) (y / w) := by
  intro e lt
  let split := (ε.symm.arrowCongr (.refl (Fin (d + 1)))).trans (Equiv.sumArrowEquivProdArrow ..)
  have degrees : degree e = degree (e ∘ ε ∘ .inl) + degree (e ∘ ε ∘ .inr) := by
    simp [degree, ← ε.sum_comp]
  calc _ = (taylorMatrix τ *ᵥ fun a => (taylorMatrix τ' *ᵥ (f a ·)) (e ∘ ε ∘ .inr))
        (e ∘ ε ∘ .inl) := by
        simp [mulVec, dotProduct, ← split.symm.sum_comp, Fintype.sum_prod_type, taylorMatrix,
          ← ε.prod_comp, mul_sum, mul_assoc, split, comp_def]
    _ = (if e ∘ ε ∘ .inr = 0 then w⁻¹ else 0) * (taylorMatrix τ *ᵥ (c ·)) (e ∘ ε ∘ .inl) := by
        simp only [hf _ _ (show degree (e ∘ ε ∘ .inr) < n by omega)]
        split_ifs <;> simp [mulVec, dotProduct, mul_sum, mul_left_comm, div_eq_inv_mul]
    _ = _ := by
        rw [hc _ (by omega)]
        simp [funext_iff, ← ε.forall_congr_right, ← ite_and, div_eq_inv_mul]

omit [CharZero F] in
theorem Interpolates.div (hc : Interpolates n τ c y) {q : κ → ℕ} (ne : ∀ i, (q i : F) ≠ 0) :
    Interpolates n (fun i => τ i / q i) (fun e => (∏ i, q i ^ (e i : ℕ)) * c e) y := by
  intro e lt
  let cofactor (e : BoxExponent κ d) := ∏ i, (q i : F) ^ ((e i).rev : ℕ)
  let c' (e : BoxExponent κ d) : F := ((∏ i, q i ^ (e i : ℕ)) * c e : ℤ)
  have rescaled (e) : cofactor e * c' e = (∏ i, (q i : F) ^ d) * c e := by
    simp [cofactor, c', ← mul_assoc, ← prod_mul_distrib, ← pow_add, Fin.is_le]
  have point : (fun i => (q i : F)) * (fun i => τ i / q i) = τ :=
    funext fun i => mul_div_cancel₀ _ (ne i)
  have cofactor_ne : cofactor e ≠ 0 := prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (ne i)
  apply mul_left_cancel₀ cofactor_ne
  calc cofactor e * (taylorMatrix (fun i => τ i / q i) *ᵥ c') e
      = (taylorMatrix τ *ᵥ fun e' => cofactor e' * c' e') e := by
        rw [← taylorMatrix_mul_mulVec, point]
    _ = (∏ i, (q i : F) ^ d) * (taylorMatrix τ *ᵥ (c ·)) e := by
        simp only [rescaled, mulVec, dotProduct, mul_sum, mul_left_comm]
    _ = cofactor e * if e = 0 then y else 0 := by
        rw [hc e lt]
        split_ifs with zero <;> simp [cofactor, zero]

open Polynomial in
theorem exists_interpolates_div_pow {q r : ℕ} (pos : 0 < q) (le : r + n ≤ d) (b : ℤ) :
    ∃ g : BoxExponent (Fin 1) d → ℤ, Interpolates n (fun _ => (1 / q : F)) g (b / q ^ r) ∧
      (∀ e, |(g e : ℝ)| ≤ |(b : ℝ)| / q ^ r + (1 + q) ^ n) ∧ ∀ e, g e ≠ 0 →
        b ≠ 0 ∧ e 0 ≤ r + n := by
  obtain rfl | hb := eq_or_ne b 0
  · exact ⟨0, by simp [Interpolates, mulVec, dotProduct], by simpa using by positivity, by simp⟩
  obtain ⟨g, degree_le, dvd, g_le⟩ := exists_one_sub_mul_X_pow_dvd n pos r b
  refine ⟨(g.coeff <| · 0), fun e lt => ?_, fun _ => g_le _,
    fun _ ne => ⟨hb, (le_natDegree_of_ne_zero ne).trans degree_le⟩⟩
  let G := g.map (Int.castRingHom F)
  have G_lt : G.natDegree < d + 1 := natDegree_map_le.trans_lt (by omega)
  have order : (X - C (1 / q : F)) ^ n ∣ C (q : F) ^ r * G - C (b : F) :=
    (pow_dvd_pow_of_dvd (dvd_iff_isRoot.2 (by simp [pos.ne'])) n).trans
      (by simpa using map_dvd (mapRingHom (Int.castRingHom F)) dvd :
        (1 - (q : F[X]) * X) ^ n ∣ _)
  have vanishes : (taylor (1 / q : F) (C (q : F) ^ r * G - C (b : F))).coeff (e 0) = 0 :=
    X_pow_dvd_iff.1 (X_sub_C_pow_dvd_iff.1 order) _ (by simpa [degree] using lt)
  rw [map_sub, ← C_pow, taylor_mul, taylor_C, taylor_C, coeff_sub, coeff_C_mul, sub_eq_zero,
    ← eq_inv_mul_iff_mul_eq₀ (by simp [pos.ne'])] at vanishes
  calc _ = (taylor (1 / q : F) G).coeff (e 0) := by
        simp [← jetMatrix_coe_mulVec _ G_lt, mulVec, dotProduct, jetMatrix_coe_apply, taylorMatrix,
          G, ← (Equiv.funUnique (Fin 1) _).symm.sum_comp, mul_comm]
    _ = _ := by simp [vanishes, coeff_C, funext_iff, -one_div, -map_intCast, ← div_eq_inv_mul]

theorem exists_interpolates_div {q r : ℕ → ℕ} (pos : ∀ j, 0 < q j) (le : ∀ j, r j + n ≤ d)
    (step : ∀ j, (1 + q j : ℝ) ^ n ≤ q (j + 1) ^ r (j + 1)) {B : ℝ} (hB : q m ^ r m ≤ B) {a : ℤ}
    (ha : |(a : ℝ)| ≤ (∏ j ∈ range m, q j ^ r j : ℕ) * B) : ∃ f : BoxExponent (Fin m) d → ℤ,
      Interpolates n (fun j : Fin m => (1 / q j : F)) f (a / (∏ j ∈ range m, q j ^ r j : ℕ)) ∧
        (∀ e, |(f e : ℝ)| ≤ (m + 1) * B) ∧ ∀ e, f e ≠ 0 → ∀ j : Fin m, e j ≤ r j + n := by
  induction m generalizing B with
  | zero => exact ⟨fun _ => a, by simp [Interpolates, mulVec, dotProduct, taylorMatrix, funext_iff],
      by simpa using ha, by simp⟩
  | succ m ih =>
  have error : (1 + q m) ^ n ≤ B := (step m).trans hB
  obtain ⟨f, hf, f_le, f_degree⟩ := ih (B := q m ^ r m * B)
    (le_mul_of_one_le_right (by positivity) ((one_le_pow₀ (by simp)).trans error))
    (by simpa [prod_range_succ, mul_assoc] using ha)
  choose g hg g_le g_degree using exists_interpolates_div_pow (F := F) (pos m) (le m)
  refine ⟨fun e => g (f (e ∘ .castSucc)) fun _ => e (.last m), ?_, fun e => ?_, fun e ne j => ?_⟩
  · convert hf.subst finSumFinEquiv fun e => hg (f e) using 1
    · exact funext (Fin.lastCases (by simp) (by simp))
    · exact funext fun e => congrArg _ (funext (by simp [Fin.last, Fin.natAdd]))
    · simp [prod_range_succ, div_div]
  · grw [g_le, f_le, error]
    push_cast
    exact le_of_eq (by field [(pos _).ne'])
  · exact j.lastCases (g_degree _ _ ne).2 (f_degree _ (g_degree _ _ ne).1)

end FractionHeight

def Nat.powAbove (ℓ : ℕ) (Y : ℝ) : ℕ := ℓ ^ ⌈Y / Real.log ℓ⌉₊

theorem Nat.dvd_powAbove {ℓ : ℕ} (lt : 1 < ℓ) {Y : ℝ} (hY : 0 < Y) : ℓ ∣ ℓ.powAbove Y :=
  have pos : 0 < Real.log ℓ := Real.log_pos (mod_cast lt)
  dvd_pow_self ℓ (ceil_pos.2 (by positivity)).ne'

theorem Nat.log_powAbove_mem {ℓ : ℕ} (lt : 1 < ℓ) {Y : ℝ} (hY : 0 ≤ Y) :
    Real.log (ℓ.powAbove Y) ∈ Set.Icc Y (Y + Real.log ℓ) := by
  have pos : 0 < Real.log ℓ := Real.log_pos (mod_cast lt)
  rw [powAbove, cast_pow, Real.log_pow, Set.mem_Icc, ← div_le_iff₀ pos]
  refine ⟨le_ceil _, ?_⟩
  grw [ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ pos.ne', one_mul]

namespace DigitHeight.HeightScales

open FractionHeight

variable {F ι : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n)

theorem exists_forall_isCoprime [Fintype ι] (few : (Fintype.card ι : ℝ) ≤ S.U ^ 40) {w : ι → 𝓞 F}
    (le : ∀ i, logHouse (w i) ≤ S.U * S.J) :
    ∃ ℓ : ℕ, 1 < ℓ ∧ log ℓ ≤ S.U ∧ ∀ i, w i ≠ 0 → IsCoprime (w i) ℓ := by
  classical
  have J_pos := S.J_pos
  have prod_le : 4 * meanLogAbs ((∏ i : {i // w i ≠ 0}, w i : 𝓞 F) : F) ≤ S.J ^ 2 := by
    grw [meanLogAbs_le_logHouse, (prod_mem_logHouseBall (Λ := ⊤) fun i => ⟨trivial, le _⟩).2,
      sum_const, card_univ, nsmul_eq_mul, Fintype.card_subtype_le, few]
    exact S.scales.le_monomial
  obtain ⟨ℓ, coprime, lt_log, log_le⟩ := S.exists_isCoprime_log_mem_Ioc
    (prod_ne_zero_iff.2 fun i _ => i.2) prod_le S.U.cast_nonneg
  have one_lt : (1 : ℝ) < ℓ := by linarith [log_le_self ℓ.cast_nonneg, S.thousand_le_U]
  exact ⟨ℓ, mod_cast one_lt, log_le, fun i ne => coprime.of_prod_left ⟨i, ne⟩ (mem_univ _)⟩

def base (u ℓ : ℕ) : ℕ → ℕ
  | 0 => u
  | j + 1 => ℓ.powAbove (S.J / 2 ^ (j + 1) + S.U)

section

variable {S} {u ℓ : ℕ} (log_eq : log u = S.J) (one_lt : 1 < ℓ) (log_le : log ℓ ≤ S.U)
include one_lt

theorem exp_le_base_pow (j : ℕ) :
    exp (S.W ^ 2 * (S.J / 2 ^ j + S.U)) ≤ S.base u ℓ (j + 1) ^ (2 * S.W ^ 2) := by
  have J_pos := S.J_pos
  have halves : S.J / 2 ^ j + S.U ≤ 2 * (S.J / 2 ^ (j + 1) + S.U) :=
    (le_add_of_nonneg_right S.U.cast_nonneg).trans_eq (by ring)
  have le : exp (S.J / 2 ^ (j + 1) + S.U) ≤ S.base u ℓ (j + 1) := (le_log_iff_exp_le
    (Nat.cast_pos.2 (pow_pos one_lt.le _))).1 (ℓ.log_powAbove_mem one_lt (by positivity)).1
  grw [halves, ← le, ← exp_nat_mul]
  exact le_of_eq (by push_cast; ring_nf)

include log_eq

theorem base_pos : ∀ j, 0 < S.base u ℓ j
  | 0 => Nat.cast_pos.1 (S.J_pos.trans_le (log_eq.ge.trans (log_le_self (by simp))))
  | _ + 1 => pow_pos one_lt.le _

include log_le

theorem base_le : ∀ j : ℕ, S.base u ℓ j ≤ exp (S.J / 2 ^ j + S.U + S.U)
  | 0 => le_exp_of_log_le (by simp [base, log_eq, add_assoc])
  | _ + 1 => le_exp_of_log_le <| (ℓ.log_powAbove_mem one_lt
      (by positivity [S.J_pos])).2.trans (add_le_add_right log_le _)

theorem one_add_base_pow_le (j : ℕ) :
    (1 + S.base u ℓ j : ℝ) ^ n ≤ S.base u ℓ (j + 1) ^ (2 * S.W ^ 2) := by
  set y := S.J / 2 ^ j + S.U with y_eq
  have U_le : S.U ≤ y := le_add_of_nonneg_left (by positivity [S.J_pos])
  have base_le : (S.base u ℓ j : ℝ) ≤ exp (y + S.U) := base_le log_eq one_lt log_le j
  have one_add_le := calc (1 + S.base u ℓ j : ℝ)
    _ ≤ 2 * exp (y + S.U) := by linarith [one_le_exp (show 0 ≤ y + S.U by positivity [S.J_pos])]
    _ ≤ exp (1 + (y + S.U)) := by grw [exp_one_gt_two, ← exp_add]
    _ ≤ exp (3 * y) := exp_le_exp.2 (by linarith [S.thousand_le_U])
  calc _ ≤ exp (n * 3 * y) := by grw [one_add_le, mul_assoc, exp_nat_mul]
    _ ≤ exp (S.W ^ 2 * y) := by
        grw [(S.scales.le_monomial : (n * 3 : ℝ) ≤ S.W ^ 2)]
        exact S.U.cast_nonneg.trans U_le
    _ ≤ _ := exp_le_base_pow one_lt j

end

structure SmallInterpolants (Λ : Subring (𝓞 F)) where
  k : ℕ
  g : Fin k → 𝓞 F
  m : 𝓞 F
  k_le : (k : ℝ) ≤ S.L ^ 4
  logHouse_le i : logHouse (g i) ≤ S.W * S.J
  m_ne : m ≠ 0
  interpolates : ∀ z ≥ S.W ^ 2 * S.J, ∀ x ∈ Λ.logHouseBall z,
    ∃ c : BoxExponent (Fin k) (S.W ^ 3) → ℤ,
    Interpolates n (g · : _ → F) c (m * x) ∧
      ∀ e, |(c e : ℝ)| * exp (∑ i, (e i : ℕ) * logHouse (g i)) ≤ exp (z + S.J)

namespace SmallInterpolants

variable {S} {Λ : Subring (𝓞 F)} (P : S.SmallInterpolants Λ)

abbrev Variable : Type := Fin (2 * S.L + 1) ⊕ₗ Fin P.k

theorem card_variable_le : (Fintype.card P.Variable : ℝ) ≤ S.L ^ 5 := by
  have k_bounded := S.scales.boundedBy_of_nonneg_of_le P.k_le
  simpa using S.scales.le_monomial

def numerator : P.Variable → 𝓞 F := Sum.elim 1 P.g

open Classical in
def denominator (u ℓ : ℕ) : P.Variable → ℕ := Sum.elim (S.base u ℓ ·) fun i =>
  if P.g i = 0 then 1 else ℓ.powAbove (logHouse (P.g i) + S.U)

variable {u ℓ : ℕ} (log_eq : log u = S.J) (one_lt : 1 < ℓ) (log_le : log ℓ ≤ S.U)

local notation "q" => P.denominator u ℓ

theorem isCoprime_denominator {x : 𝓞 F} (h : IsCoprime x ℓ) : ∀ i ≠ ⊥, IsCoprime x (q i)
  | .inl ⟨0, _⟩, ne => absurd rfl ne
  | .inl ⟨_ + 1, _⟩, _ => mod_cast h.pow_right
  | .inr _, _ => by simp [denominator, Nat.powAbove, apply_ite, isCoprime_one_right, h.pow_right]

include one_lt log_le

theorem exists_interpolates_abs_le {z} (hz : S.W ^ 2 * S.J ≤ z) {x} (hx : x ∈ Λ.logHouseBall z) :
    ∃ c : BoxExponent (Fin P.k) (S.W ^ 3) → ℤ, Interpolates n (fun i => (P.g i / q (.inr i) : F)) c
      (P.m * x) ∧ ∀ e, |(c e : ℝ)| ≤ exp (z + S.J) * exp S.J := by
  obtain ⟨c, hc, c_le⟩ := P.interpolates z hz x hx
  have mem (i) : (q (.inr i) : ℝ) ∈ Set.Ioc 0 (exp (logHouse (P.g i) + (S.U + S.U))) := by
    have nonneg := logHouse_nonneg (P.g i)
    rw [denominator, Sum.elim_inr, ← add_assoc]
    split_ifs
    · simpa using by positivity
    · exact ⟨mod_cast pow_pos one_lt.le _, le_exp_of_log_le <|
        (ℓ.log_powAbove_mem one_lt (by positivity)).2.trans (add_le_add_right log_le _)⟩
  refine ⟨fun e => (∏ i, q (.inr i) ^ (e i : ℕ)) * c e, hc.div fun i => mod_cast (mem i).1.ne',
    fun e => ?_⟩
  have loss : ∑ i, (e i : ℕ) * (S.U + S.U : ℝ) ≤ S.J := by
    have k_bounded := S.scales.boundedBy_of_nonneg_of_le P.k_le
    grw [Fin.is_le, Fin.sum_const, nsmul_eq_mul, Nat.cast_pow]
    exact S.scales.le_monomial
  calc _ = |(c e : ℝ)| * ∏ i, (q (.inr i) : ℝ) ^ (e i : ℕ) := by simp [abs_prod, mul_comm]
    _ ≤ |(c e : ℝ)| * ∏ i, exp (logHouse (P.g i) + (S.U + S.U)) ^ (e i : ℕ) := by grw [(mem _).2]
    _ = |(c e : ℝ)| * exp (∑ i, (e i : ℕ) * logHouse (P.g i)) *
          exp (∑ i, (e i : ℕ) * (S.U + S.U : ℝ)) := by
        simp only [exp_sum, exp_nat_mul, exp_add (logHouse _), mul_pow, prod_mul_distrib, mul_assoc]
    _ ≤ _ := by grw [c_le, loss]

include log_eq

theorem exists_interpolates_div {μ : ℕ} (hμ : μ ≤ S.W) {x}
    (hx : x ∈ Λ.logHouseBall ((μ + 1) * S.J)) : ∃ Ψ : BoxExponent P.Variable (S.W ^ 3) → ℤ,
      Interpolates n (fun i => (P.numerator i / q i : F)) Ψ (P.m * x / u ^ (μ + 3)) ∧
        (∀ e, |(Ψ e : ℝ)| ≤ exp (S.U ^ 2)) ∧ ∀ e, Ψ e ≠ 0 → e ⊥ ≤ μ + 3 + n := by
  let b := S.base u ℓ
  let r : ℕ → ℕ := fun | 0 => μ + 3 | _ + 1 => 2 * S.W ^ 2
  let D := ∏ j ∈ range (2 * S.L), b (j + 1) ^ r (j + 1)
  have pos : ∀ j, 0 < b j := base_pos log_eq one_lt
  have J_pos := S.J_pos
  have D_pos : (0 : ℝ) < D := mod_cast prod_pos fun _ _ => pow_pos (pos _) _
  have le_D : S.W ^ 2 * S.J ≤ log D + (μ + 1) * S.J := by
    have mem : 0 ∈ range (2 * S.L) := mem_range.2 (by linarith [S.le_L, S.depth_pos])
    have first := single_le_prod (f := fun j => b (j + 1) ^ r (j + 1))
      (fun _ _ => Nat.one_le_pow _ _ (pos _)) mem
    grw [← (le_log_iff_exp_le D_pos).2 ((exp_le_base_pow one_lt 0).trans (mod_cast first))]
    simp [mul_add, add_assoc]
    positivity
  obtain ⟨c, hc, c_le⟩ := P.exists_interpolates_abs_le one_lt log_le le_D
    (Λ.mul_mem_logHouseBall ⟨natCast_mem _ D, (logHouse_natCast _).le⟩ hx)
  have prod_eq : ∏ j ∈ range (2 * S.L + 1), b j ^ r j = D * u ^ (μ + 3) := prod_range_succ' ..
  let B : ℝ := b (2 * S.L + 1) ^ (2 * S.W ^ 2)
  replace c_le (e) : |(c e : ℝ)| ≤ (∏ j ∈ range (2 * S.L + 1), b j ^ r j : ℕ) * B :=
    calc _ ≤ exp (log D + (μ + 1) * S.J + S.J) * exp S.J := c_le e
      _ = (D * u ^ (μ + 3) : ℕ) := by
          simp only [exp_add, ← Nat.cast_add_one, exp_nat_mul, ← log_eq, exp_log D_pos,
            exp_log (show (0 : ℝ) < u from mod_cast pos 0)]
          push_cast
          ring
      _ ≤ _ := by grw [prod_eq, ← show 1 ≤ B from one_le_pow₀ (mod_cast pos _), mul_one]
  have degree_le : ∀ j, r j + n ≤ S.W ^ 3
    | 0 => (show μ + 3 + n ≤ S.W + 3 + n by omega).trans
        (mod_cast (S.scales.le_monomial : (S.W + 3 + n : ℝ) ≤ S.W ^ 3))
    | _ + 1 => mod_cast (S.scales.le_monomial : (2 * S.W ^ 2 + n : ℝ) ≤ S.W ^ 3)
  choose f hf f_le f_degree using fun e => FractionHeight.exists_interpolates_div
    (F := F) pos degree_le
    (one_add_base_pow_le log_eq one_lt log_le) (B := B) le_rfl (c_le e)
  refine ⟨fun e => f (e ∘ .inr) (e ∘ .inl), ?_, fun e => ?_, fun e ne => f_degree _ _ ne 0⟩
  · let ε : Fin P.k ⊕ Fin (2 * S.L + 1) ≃ P.Variable := (Equiv.sumComm ..).trans toLex
    have point : (fun i => (P.numerator i / q i : F)) =
        Sum.elim (fun i => (P.g i / q (.inr i) : F)) (fun j : Fin _ => (1 / b j : F)) ∘ ε.symm := by
      funext i
      obtain j | i := i <;> rfl
    have value : (P.m * x / u ^ (μ + 3) : F) = P.m * (D * x : 𝓞 F) / (D * u ^ (μ + 3) : ℕ) := by
      have ne : (D : F) ≠ 0 := mod_cast D_pos.ne'
      simp [field]
    rw [point, value, ← prod_eq]
    exact hc.subst ε hf
  ·
    have le : S.J / 2 ^ (2 * S.L + 1) ≤ 1 := by
      grw [div_le_one (by positivity), S.J_le_exp, ← exp_one_pow, exp_one_lt_three,
        ← (2 * S.L).le_add_right 1, pow_mul, show (3 : ℝ) ≤ 2 ^ 2 by norm_num]
      norm_num
    have B_le : B ≤ exp (1 + S.U + S.U) ^ (2 * S.W ^ 2) := by
      grw [← le, ← base_le log_eq one_lt log_le]
    grw [f_le, B_le, add_one_le_exp, ← exp_nat_mul, ← exp_add]
    push_cast
    exact exp_le_exp.2 S.scales.le_monomial

theorem isFarChain (coprime : ∀ i, P.g i ≠ 0 → IsCoprime (P.g i) ℓ)
    (prime_to : ∀ v : Fin (S.U ^ 38 + 1), IsCoprime ((v + 1 : ℕ) * (1 + (v + 1 : ℕ) * u) : 𝓞 F) ℓ) :
    S.IsFarChain P.numerator q := by
  let Far (t : 𝓞 F) (Q : ℕ) := HasDominantDenominator t Q ∧ log Q ≤ S.W * S.J + S.U + S.U ∧
    ∀ v : Fin (S.U ^ 38 + 1), IsCoprime (t + (v + 1 : ℕ) * Q) ℓ
  have ⟨J_pos, J_le⟩ : 0 < S.J ∧ S.J ≤ S.W * S.J := ⟨S.J_pos, S.scales.le_monomial⟩
  have power {t : 𝓞 F} {y} (h : IsCoprime t ℓ) (hy : y ∈ Set.Icc (logHouse t) (S.W * S.J)) :
      Far t (ℓ.powAbove (y + S.U)) := by
    have pos : 0 < y + S.U := by linarith [logHouse_nonneg t, hy.1, S.thousand_le_U]
    have ⟨lower, upper⟩ := ℓ.log_powAbove_mem one_lt pos.le
    obtain ⟨Q, eq⟩ := ℓ.dvd_powAbove one_lt pos
    refine ⟨⟨mod_cast h.pow_right, pow_pos one_lt.le _, ?_⟩, by linarith [hy.2], fun v => ?_⟩
    · grw [house_le_exp_logHouse, exp_one_gt_two, ← exp_add,
        ← le_log_iff_exp_le (mod_cast pow_pos one_lt.le _)]
      linarith [hy.1, S.thousand_le_U]
    · simpa only [eq, Nat.cast_mul, mul_comm (ℓ : 𝓞 F), ← mul_assoc] using h.add_mul_right_left _
  have first : Far 1 u := by
    have dominant : 2 * house ((1 : 𝓞 F) : F) ≤ u := by
      grw [← log_le_self u.cast_nonneg, log_eq]
      simpa [house] using S.scales.le_monomial
    refine ⟨⟨isCoprime_one_left, base_pos log_eq one_lt 0, dominant⟩, ?_, fun v => ?_⟩
    · linarith [S.thousand_le_U]
    · exact (prime_to v).of_mul_left_right
  have zero : Far 0 1 := by
    refine ⟨⟨by simp [isCoprime_one_right], one_pos, by simp [house]⟩, ?_, fun v => ?_⟩
    · simpa using by positivity
    · simpa using (prime_to v).of_mul_left_left
  have far : ∀ i, Far (P.numerator i) (q i) := by
    rintro (⟨_ | j, _⟩ | i)
    · exact first
    · exact power isCoprime_one_left ⟨logHouse_one.trans_le (by positivity),
        (div_le_self J_pos.le (one_le_pow₀ one_le_two)).trans J_le⟩
    · by_cases eq : P.g i = 0
      · simpa [numerator, denominator, eq] using zero
      · simpa [numerator, denominator, eq] using power (coprime i eq) ⟨le_rfl, P.logHouse_le i⟩
  choose far log_le apart using far
  refine ⟨far, fun i j lt v => (P.isCoprime_denominator (apart i v) j lt.ne_bot).symm, ?_⟩
  grw [log_le, sum_const, card_univ, nsmul_eq_mul, P.card_variable_le]
  exact S.scales.le_monomial

omit one_lt log_le in
theorem exists_isFarChain {a : ℕ} (a_pos : 0 < a) (a_le : log a ≤ S.U) : ∃ ℓ : ℕ, 1 < ℓ ∧
    log ℓ ≤ S.U ∧ IsCoprime (u * a : 𝓞 F) ℓ ∧ S.IsFarChain P.numerator (P.denominator u ℓ) := by
  have u_pos : 0 < u := base_pos log_eq one_lt_two 0
  let N (v : Fin (S.U ^ 38 + 1)) : 𝓞 F := u * a * ((v + 1 : ℕ) * (1 + (v + 1 : ℕ) * u))
  have N_le (v) : logHouse (N v) ≤ S.U * S.J := by
    have v_le : log (v + 1 : ℕ) ≤ S.U ^ 38 + 1 := (log_le_self (by positivity)).trans (mod_cast v.2)
    grw [logHouse_mul_le, logHouse_mul_le, logHouse_mul_le, logHouse_add_le, logHouse_one,
      max_eq_right (logHouse_nonneg _), logHouse_mul_le, log_le_self zero_le_two]
    simp only [logHouse_natCast, log_eq]
    grw [a_le, v_le]
    exact S.scales.le_monomial
  have k_bounded := S.scales.boundedBy_of_nonneg_of_le P.k_le
  obtain ⟨ℓ, one_lt, log_le, coprime⟩ := S.exists_forall_isCoprime (w := Sum.elim N P.g)
    (by simpa using S.scales.le_monomial)
    (Sum.rec N_le fun i => (P.logHouse_le i).trans S.scales.le_monomial)
  have prime_to (v) : IsCoprime (N v) ℓ :=
    coprime (.inl v) (show _ * _ * (_ * _) ≠ _ from mod_cast by positivity)
  exact ⟨ℓ, one_lt, log_le, (prime_to 0).of_mul_left_left, P.isFarChain log_eq one_lt log_le
    (coprime <| .inr ·) (prime_to · |>.of_mul_left_right)⟩

end SmallInterpolants

end DigitHeight.HeightScales
