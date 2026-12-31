import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.ThetaFunctions
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.SigmaFunctions

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG

variable {τ : ℂ}
def thC (τ : ℂ) : Fin 4 → ℂ := ![tH τ 3 0 0 / (tH τ 1 0 0 * tH τ 2 0 0), (tH τ 1 0 0)⁻¹, (tH τ 2 0 0)⁻¹, (tH τ 3 0 0)⁻¹]
def thW (τ : ℂ) : ℂ := tH τ 3 0 0 / (tH τ 1 0 0 * tH τ 2 0 0) * tH τ 0 1 0
def thK (τ : ℂ) : ℂ := -tH τ 1 2 0 / (2 * tH τ 1 0 0)
def thT (τ : ℂ) : ℂ := -tH τ 2 0 0 ^ 4 / tH τ 3 0 0 ^ 4
def thS (τ : ℂ) (i : Fin 4) (z : ℂ) : ℂ := thC τ i * exp (thK τ * (z / thW τ) ^ 2) * tH τ i 0 (z / thW τ)
def thP (τ : ℂ) : Fin 2 → ℂ := ![thW τ, thW τ * τ]
def thE (τ : ℂ) : Fin 2 → ℂ := ![2 * thK τ / thW τ, (2 * thK τ * τ - 2 * π * I) / thW τ]

theorem IsThetaFunctionSequence.gauss {F} (h : IsThetaFunctionSequence F) (c κ ω : ℂ) : ∃ s₁ : ℂ → ℂ,
    (∀ z, HasDerivAt (fun z => c * exp (κ * (z / ω) ^ 2) * F 0 (z / ω)) (s₁ z) z) ∧
    (∀ z, s₁ z = c / ω * exp (κ * (z / ω) ^ 2) * (2 * κ * (z / ω) * F 0 (z / ω) + F 1 (z / ω))) ∧
    ∀ z, HasDerivAt s₁ (c / ω ^ 2 * exp (κ * (z / ω) ^ 2) *
      ((2 * κ + 4 * κ ^ 2 * (z / ω) ^ 2) * F 0 (z / ω) + 4 * κ * (z / ω) * F 1 (z / ω) + F 2 (z / ω))) z := by
  have u := fun z : ℂ => (hasDerivAt_id' z).div_const ω
  have f := fun k z => (h k (z / ω)).comp z (u z)
  have e := fun z => (((u z).fun_pow 2).const_mul κ).cexp
  refine ⟨_, fun z => ?_, fun _ => rfl, fun z => ?_⟩
  · convert ((e z).const_mul c).fun_mul (f 0 z) using 1
    · rfl
    · simp; ring
  · convert ((e z).const_mul (c / ω)).fun_mul ((((u z).const_mul (2 * κ)).fun_mul (f 0 z)).fun_add (f 1 z)) using 1
    · rfl
    · simp; ring
theorem jacobiTheta_quasi_periodic (i u) : tH τ i 0 (u + 1) = ![-1, 1, -1, 1] i * tH τ i 0 u ∧
    tH τ i 0 (u + τ) = ![-1, 1, 1, -1] i * exp (-(2 * π * I * u + π * I * τ)) * tH τ i 0 u := by
  have a := theta_characteristic_add (a := thA i) (u := u + thB i) (τ := τ) ((1 : ℤ) : ℂ)
  rw [thetaCharDeriv_add_intCast] at a
  have b : ![-1, 1, 1, -1] i = exp (-(2 * π * I * thB i)) := by
    have : exp (-(2 * π * I * (1 / 2))) = -1 := by
      rw [exp_neg, show 2 * π * I * (1 / 2) = π * I by ring, exp_pi_mul_I]; norm_num
    fin_cases i <;> simp only [thB, Fin.reduceFinMk, Matrix.cons_val, this] <;> simp
  constructor
  · rw [tH, add_right_comm]
    fin_cases i <;> simp only [tH, thA, thB, Fin.reduceFinMk, Matrix.cons_val, (th_half _ _).1, (th_half _ _).2.1] <;> ring
  · rw [tH, tH, a, b, ← mul_assoc, ← exp_add, ← exp_add]
    push_cast
    ring_nf; simp
theorem jacobiTheta_neg_half_ne_zero (h : 0 < τ.im) : tH τ 0 0 (-(1 / 2)) ≠ 0 := by
  rw [(jacobiTheta_add_half _ _).1, neg_add_cancel]; exact (jacobiTheta_null_ne_zero h).2.1
theorem jacobiTheta_deriv_zero_ne_zero (h : 0 < τ.im) : tH τ 0 1 0 ≠ 0 := fun e => by
  obtain ⟨a, b, c⟩ := jacobiTheta_null_ne_zero h
  obtain ⟨k, hk⟩ := exists_eq_const_mul_of_wronskian_eq_zero ((jacobiTheta_derivative_chain h 2).diff 0) ((jacobiTheta_derivative_chain h 0).diff 0) ⟨0, b⟩ fun z => by
    have := (jacobiTheta_legendreThetaProperties h).w2 z
    rw [e] at this
    rw [(jacobiTheta_derivative_chain h 2).der, (jacobiTheta_derivative_chain h 0).der]
    apply mul_left_cancel₀ (mul_ne_zero a c)
    linear_combination -this
  have := hk 0
  rw [jacobiTheta_vanishing_at_zero.1, eq_comm, mul_eq_zero, or_iff_left b] at this
  exact jacobiTheta_neg_half_ne_zero h (by rw [hk, this, zero_mul])
theorem mem_lattice_of_jacobiTheta_eq_zero (h : 0 < τ.im) {w : ℂ} (e : tH τ 0 0 w = 0) : ∃ m n : ℤ, w = m + n * τ := by
  have c := jacobiTheta_derivative_chain h 0
  have c' : IsThetaFunctionSequence fun k u => tH τ 0 k (u + w) := fun k u => (c k _).comp_add_const u w
  have n := jacobiTheta_neg_half_ne_zero h
  obtain ⟨k, α, hk⟩ := ent_exp (c.diff 0) (c'.diff 0) ⟨_, n⟩ ⟨-(1 / 2) - w, by simpa using n⟩ fun z => by
    rw [c.der, c.der, c'.der, c'.der]; exact (jacobiTheta_legendreThetaProperties h).sh w e z
  have k0 : k ≠ 0 := fun k0 => n (by simpa [k0] using hk (-(1 / 2) - w))
  generalize (-(1 / 2) : ℂ) = u at n
  have a := hk (u + 1)
  have b := hk (u + τ)
  rw [add_right_comm, (jacobiTheta_quasi_periodic _ _).1, (jacobiTheta_quasi_periodic _ _).1, hk, mul_add, exp_add] at a
  rw [add_right_comm, (jacobiTheta_quasi_periodic _ _).2, (jacobiTheta_quasi_periodic _ _).2, hk, mul_add α, exp_add,
    show -(2 * π * I * (u + w) + π * I * τ) = -(2 * π * I * u + π * I * τ) + -(2 * π * I * w) by ring, exp_add] at b
  simp only [Matrix.cons_val] at a b
  have n' := mul_ne_zero (mul_ne_zero k0 (exp_ne_zero (α * u))) n
  obtain ⟨p, hp⟩ := exp_eq_one_iff.1 (show exp (α * 1) = 1 from mul_left_cancel₀ n' (by linear_combination a))
  obtain ⟨q, hq⟩ := exp_eq_exp_iff_exists_int.1 (show exp (α * τ) = exp (-(2 * π * I * w)) from
    mul_left_cancel₀ (mul_ne_zero n' (exp_ne_zero (-(2 * π * I * u + π * I * τ)))) (by linear_combination b))
  refine ⟨q, -p, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
  push_cast
  linear_combination hq - τ * hp
theorem jacobiTheta_wronskian (h : 0 < τ.im) (u) :
    tH τ 2 0 0 * tH τ 3 0 0 * (tH τ 1 1 u * tH τ 0 0 u - tH τ 1 0 u * tH τ 0 1 u) = -(tH τ 0 1 0 * tH τ 1 0 0) * (tH τ 2 0 u * tH τ 3 0 u) ∧
    tH τ 1 0 0 * tH τ 2 0 0 * (tH τ 3 1 u * tH τ 0 0 u - tH τ 3 0 u * tH τ 0 1 u) = -(tH τ 0 1 0 * tH τ 3 0 0) * (tH τ 1 0 u * tH τ 2 0 u) := by
  obtain ⟨a, b, c⟩ := jacobiTheta_null_ne_zero h
  have t := jacobiTheta_legendreThetaProperties h
  have ch := jacobiTheta_derivative_chain h
  generalize tH τ = f at *
  have d := fun i k => (ch i).diff k
  have s := fun i (x : ℂ) v => ((ch i 0 v).fun_pow 2).const_mul x
  have e2 := deriv_eq_of_hasDerivAt_of_eq (fun v => (s 1 _ v).fun_sub (s 2 _ v)) (s 0 _) t.r2
  have e3 := deriv_eq_of_hasDerivAt_of_eq (fun v => (s 1 _ v).fun_sub (s 3 _ v)) (s 0 _) t.r3
  simp only [Nat.add_one_sub_one, pow_one, zero_add, Nat.cast_ofNat] at e2 e3
  have w1 := ent_cancel (g := fun u => f 2 0 0 * f 3 0 0 * (f 1 1 u * f 0 0 u - f 1 0 u * f 0 1 u) +
      f 0 1 0 * f 1 0 0 * (f 2 0 u * f 3 0 u)) (d 1 0) (by fun_prop) ⟨0, a⟩ fun z => mul_left_cancel₀ b (by
    linear_combination f 3 0 0 * (f 0 0 z / 2 * e2 z - f 0 1 z * t.r2 z) + f 1 0 0 * f 2 0 z * t.w2 z)
  have w3 := ent_cancel (g := fun u => f 1 0 0 * f 2 0 0 * (f 3 1 u * f 0 0 u - f 3 0 u * f 0 1 u) +
      f 0 1 0 * f 3 0 0 * (f 1 0 u * f 2 0 u)) (d 3 0) (by fun_prop) ⟨0, c⟩ fun z => mul_left_cancel₀ a (by
    linear_combination -f 2 0 0 * (f 0 0 z / 2 * e3 z - f 0 1 z * t.r3 z) + f 3 0 0 * f 1 0 z * w1 z)
  exact ⟨by linear_combination w1 u, by linear_combination w3 u⟩
theorem thetaPeriod_ne_zero (h : 0 < τ.im) : thW τ ≠ 0 := by
  obtain ⟨a, b, c⟩ := jacobiTheta_null_ne_zero h
  simp [thW, a, b, c, jacobiTheta_deriv_zero_ne_zero h]

theorem th_sig (h : 0 < τ.im) : IsSig (thT τ) (thS τ) (thP τ) (thE τ) := by
  obtain ⟨a, b, c⟩ := jacobiTheta_null_ne_zero h
  have D := jacobiTheta_deriv_zero_ne_zero h
  have ω := thetaPeriod_ne_zero h
  have t := jacobiTheta_legendreThetaProperties h
  choose s hs e hs' using fun i => (jacobiTheta_derivative_chain h i).gauss (thC τ i) (thK τ) (thW τ)
  have ds : ∀ i, deriv (thS τ i) = s i := fun i => funext fun z => (hs i z).deriv
  refine ⟨⟨by simp [thT, b, c], fun e => pow_ne_zero 4 a ?_⟩, fun i z => (hs i z).differentiableAt, ?_, ?_, fun i p => ?_, fun z => ?_,
    fun i z => ?_, ⟨?_, fun i => ?_⟩, fun z e => ?_, fun i z => ?_, fun i z => ?_⟩
  · rw [thT, div_eq_one_iff_eq (pow_ne_zero 4 c)] at e
    linear_combination t.jac - e
  · refine LinearIndependent.pair_iff.2 fun x y e => ?_
    have : (x : ℂ) + y * τ = 0 := mul_left_cancel₀ ω (by simp only [real_smul] at e; linear_combination e)
    have y0 : y = 0 := by simpa [h.ne'] using congrArg im this
    exact ⟨by simpa [y0] using this, y0⟩
  · simp only [thE, thP, Matrix.cons_val]; field_simp; ring
  · fin_cases p
    · refine ⟨![-1, 1, -1, 1] i, by fin_cases i <;> simp, fun z => ?_⟩
      simp only [thS, thP, thE, Fin.zero_eta, Matrix.cons_val]
      rw [add_div, div_self ω, (jacobiTheta_quasi_periodic _ _).1, show thK τ * (z / thW τ + 1) ^ 2 = 2 * thK τ / thW τ * (z + thW τ / 2) + thK τ * (z / thW τ) ^ 2 by
        field_simp; ring, exp_add]
      ring
    · refine ⟨![-1, 1, 1, -1] i, by fin_cases i <;> simp, fun z => ?_⟩
      simp only [thS, thP, thE, Fin.mk_one, Matrix.cons_val]
      have : exp (thK τ * (z / thW τ + τ) ^ 2) * exp (-(2 * π * I * (z / thW τ) + π * I * τ)) =
          exp ((2 * thK τ * τ - 2 * π * I) / thW τ * (z + thW τ * τ / 2)) * exp (thK τ * (z / thW τ) ^ 2) := by
        rw [← exp_add, ← exp_add]; congr 1; field_simp; ring
      rw [add_div, mul_div_cancel_left₀ _ ω, (jacobiTheta_quasi_periodic _ _).2]
      linear_combination thC τ i * ![-1, 1, 1, -1] i * tH τ i 0 (z / thW τ) * this
  · simp [thS, neg_div, jacobiTheta_neg]
  · fin_cases i <;> simp [thS, neg_div, jacobiTheta_neg]
  · rw [ds, e]; simp [thC, thW]; field_simp
  · fin_cases i <;> simp [thS, thC, a, b, c]
  · obtain ⟨m, n, e'⟩ := mem_lattice_of_jacobiTheta_eq_zero h (w := z / thW τ) (by simpa [thS, thC, a, b, c] using e)
    refine ⟨m, n, ?_⟩
    rw [div_eq_iff ω] at e'
    simp only [thP, Matrix.cons_val]; linear_combination e'
  · rw [ds, (hs' 0 z).deriv, e, thS, thS]
    generalize z / thW τ = u
    generalize exp (thK τ * u ^ 2) = x
    have r1 := t.r1 u
    have r2 := t.r2 u
    have r3 := t.r3 u
    fin_cases i <;> simp [thC, thW, thK, thT] <;> field_simp <;> grind
  · rw [ds, ds, e, e, thS, thS, thS, thS]
    generalize z / thW τ = u
    generalize exp (thK τ * u ^ 2) = x
    generalize thK τ = κ
    obtain ⟨w1, w3⟩ := jacobiTheta_wronskian h u
    have w2 := t.w2 u
    fin_cases i <;> simp [thC, thW] <;> field_simp <;> grind

end MumfordTateTateForms.LG
