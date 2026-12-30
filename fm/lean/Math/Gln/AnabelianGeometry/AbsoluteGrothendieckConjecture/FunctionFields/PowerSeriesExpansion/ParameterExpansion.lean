import Mathlib

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open Polynomial
variable {k A : Type} [Field k] [CommRing A] [IsDomain A] (c : k →+* A) (τ : A)

theorem exists_eq_polynomial_eval_add_parameter_pow_mul (h1 : ∀ z : A, ∃ (a : k) (w : A), z = c a + τ * w) (N : ℕ) (z : A) :
    ∃ (P : k[X]) (w : A), z = eval₂ c τ P + τ ^ N * w := by
  induction N with
  | zero => exact ⟨0, z, by simp⟩
  | succ N ih =>
    obtain ⟨P, w, h⟩ := ih
    obtain ⟨a, w', h'⟩ := h1 w
    refine ⟨P + C a * X ^ N, w', ?_⟩
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X_pow, h, h']
    ring

theorem X_pow_dvd_of_eval_eq_parameter_pow_mul (hτ : τ ≠ 0) (h2 : ∀ (a : k) (w : A), c a = τ * w → a = 0) (N : ℕ) :
    ∀ (P : k[X]) (w : A), eval₂ c τ P = τ ^ N * w → X ^ N ∣ P := by
  induction N with
  | zero => intro P _ _; simp
  | succ N ih =>
    intro P w h
    obtain ⟨Q, rfl⟩ := ih P (τ * w) (by rw [h]; ring)
    rw [eval₂_mul, eval₂_X_pow, pow_succ, mul_assoc] at h
    have h3 := mul_left_cancel₀ (pow_ne_zero N hτ) h
    have h4 : Q.coeff 0 = 0 := h2 _ (w - eval₂ c τ Q.divX) (by
      rw [← X_mul_divX_add Q, eval₂_add, eval₂_mul, eval₂_X, eval₂_C] at h3
      linear_combination h3)
    rw [pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.mpr h4)

theorem powerSeries_eq_of_forall_X_pow_dvd_sub {φ ψ : PowerSeries k} (h : ∀ N : ℕ, PowerSeries.X ^ N ∣ φ - ψ) : φ = ψ := by
  ext n
  have := PowerSeries.X_pow_dvd_iff.mp (h (n + 1)) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

theorem ringHom_eval_parameter_eq_coe_polynomial (j : A →+* PowerSeries k) (hc : ∀ a, j (c a) = PowerSeries.C a) (hX : j τ = PowerSeries.X)
    (P : k[X]) : j (eval₂ c τ P) = P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, Polynomial.coe_add]
  | monomial n a =>
    rw [eval₂_monomial, map_mul, map_pow, hc, hX, ← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_X]

theorem existsUnique_parameter_expansion_ringHom (hτ : τ ≠ 0) (h1 : ∀ z : A, ∃ (a : k) (w : A), z = c a + τ * w)
    (h2 : ∀ (a : k) (w : A), c a = τ * w → a = 0) :
    ∃! j : A →+* PowerSeries k, (∀ a, j (c a) = PowerSeries.C a) ∧ j τ = PowerSeries.X := by
  choose P w hP using exists_eq_polynomial_eval_add_parameter_pow_mul c τ h1
  let j0 : A → PowerSeries k := fun z => PowerSeries.mk fun n => (P (n + 1) z).coeff n
  have H : ∀ (N : ℕ) (z : A) (Q : k[X]) (u : A), z = eval₂ c τ Q + τ ^ N * u →
      PowerSeries.X ^ N ∣ j0 z - (Q : PowerSeries k) := by
    intro N z Q u h
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have h3 := X_pow_dvd_of_eval_eq_parameter_pow_mul c τ hτ h2 (n + 1) (P (n + 1) z - Q) (τ ^ d * u - w (n + 1) z) (by
      rw [eval₂_sub]
      linear_combination h - hP (n + 1) z)
    have h4 := X_pow_dvd_iff.mp h3 n (Nat.lt_succ_self n)
    rw [map_sub, PowerSeries.coeff_mk, Polynomial.coeff_coe, ← coeff_sub, h4]
  have hc : ∀ a, j0 (c a) = PowerSeries.C a := fun a => powerSeries_eq_of_forall_X_pow_dvd_sub fun N => by
    simpa using H N (c a) (C a) 0 (by simp)
  let j : A →+* PowerSeries k :=
    { toFun := j0
      map_one' := by simpa using hc 1
      map_zero' := by simpa using hc 0
      map_add' := fun y z => powerSeries_eq_of_forall_X_pow_dvd_sub fun N => by
        have h3 := H N (y + z) (P N y + P N z) (w N y + w N z) (by
          rw [eval₂_add]; linear_combination hP N y + hP N z)
        have h4 := dvd_sub (dvd_sub h3 (H N y _ _ (hP N y))) (H N z _ _ (hP N z))
        rw [Polynomial.coe_add] at h4
        convert h4 using 1
        ring
      map_mul' := fun y z => powerSeries_eq_of_forall_X_pow_dvd_sub fun N => by
        have h3 := H N (y * z) (P N y * P N z) (w N y * z + eval₂ c τ (P N y) * w N z) (by
          rw [eval₂_mul]; linear_combination z * hP N y + eval₂ c τ (P N y) * hP N z)
        have h4 := dvd_sub (dvd_sub h3 ((H N y _ _ (hP N y)).mul_right (j0 z)))
          ((H N z _ _ (hP N z)).mul_left (P N y : PowerSeries k))
        rw [Polynomial.coe_mul] at h4
        convert h4 using 1
        ring }
  have hu : ∀ i : A →+* PowerSeries k, ((∀ a, i (c a) = PowerSeries.C a) ∧ i τ = PowerSeries.X) → i = j := by
    intro i hi
    refine RingHom.ext fun z => powerSeries_eq_of_forall_X_pow_dvd_sub fun N => ?_
    have h3 : i z - (P N z : PowerSeries k) = PowerSeries.X ^ N * i (w N z) := by
      conv_lhs => rw [hP N z]
      rw [map_add, ringHom_eval_parameter_eq_coe_polynomial c τ i hi.1 hi.2, map_mul, map_pow, hi.2, ← hP N z]
      ring
    have h4 := dvd_sub (Dvd.intro _ h3.symm) (H N z _ _ (hP N z))
    convert h4 using 1
    show i z - j0 z = _
    ring
  exact ⟨j, ⟨hc, powerSeries_eq_of_forall_X_pow_dvd_sub fun N => by
    have h := H N τ X 0 (by simp)
    rwa [Polynomial.coe_X] at h⟩, hu⟩
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
