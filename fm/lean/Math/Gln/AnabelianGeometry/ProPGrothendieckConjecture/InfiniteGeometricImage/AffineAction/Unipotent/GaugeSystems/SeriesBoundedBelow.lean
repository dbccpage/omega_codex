import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (κ : k) (w : Ω)
def scaledShift : Module.End k (k → Polynomial Ω) where
  toFun f := fun ξ => w • f (ξ + κ)
  map_add' f g := funext fun ξ => smul_add _ _ _
  map_smul' c f := funext fun ξ => show w • c • f (ξ + κ) = c • w • f (ξ + κ) from smul_comm _ _ _
def mgH : Module.End k (k → Polynomial Ω) where
  toFun f := fun ξ => ξ • f ξ + Polynomial.derivative (f ξ)
  map_add' f g := funext fun ξ => by simp only [Pi.add_apply, smul_add, map_add]; abel
  map_smul' c f := funext fun ξ => by simp only [Pi.smul_apply, RingHom.id_apply, Polynomial.derivative_smul, smul_add, smul_comm c ξ]
theorem scaledShift_apply (f : k → Polynomial Ω) (ξ : k) : scaledShift κ w f ξ = w • f (ξ + κ) := rfl
theorem mgH_apply_eq_smul_add_derivative (f : k → Polynomial Ω) (ξ : k) : mgH f ξ = ξ • f ξ + Polynomial.derivative (f ξ) := rfl
theorem scaledShift_pow_apply (n : ℕ) (f : k → Polynomial Ω) (ξ : k) : (scaledShift κ w ^ n) f ξ = w ^ n • f (ξ + n * κ) := by
  induction n generalizing ξ with
  | zero => simp
  | succ n I =>
    rw [pow_succ', Module.End.mul_apply, scaledShift_apply, I, smul_smul, ← pow_succ']
    congr 2
    push_cast
    ring
theorem aeval_scaledShift_monomial (n : ℕ) (a : k) (f : k → Polynomial Ω) (ξ : k) : Polynomial.aeval (scaledShift κ w) (Polynomial.monomial n a) f ξ = a • w ^ n • f (ξ + n * κ) := by
  rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Pi.smul_apply, scaledShift_pow_apply]
theorem X_mul_derivative_monomial (n : ℕ) (a : k) : Polynomial.X * Polynomial.derivative (Polynomial.monomial n a) = Polynomial.monomial n (a * n) := by
  rcases n with _ | n
  · simp
  · rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.X_mul_monomial]
theorem aeval_scaledShift_commutation (q : Polynomial k) (f : k → Polynomial Ω) :
    mgH (Polynomial.aeval (scaledShift κ w) q f) = Polynomial.aeval (scaledShift κ w) q (mgH f) - κ • Polynomial.aeval (scaledShift κ w) (Polynomial.X * Polynomial.derivative q) f := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, mul_add, hp, hq, smul_add]
    abel
  | monomial n a =>
    funext ξ
    have hk (x : k) (P : Polynomial Ω) : x • P = Polynomial.C (algebraMap k Ω x) * P := by rw [Algebra.smul_def, Polynomial.algebraMap_apply]
    rw [X_mul_derivative_monomial]
    simp only [Pi.sub_apply, Pi.smul_apply, aeval_scaledShift_monomial, mgH_apply_eq_smul_add_derivative, hk, Polynomial.smul_eq_C_mul, Polynomial.derivative_mul, Polynomial.derivative_C, map_add, map_mul, map_natCast]
    ring
theorem aeval_scaledShift_mem (W : Submodule k (k → Polynomial Ω)) (hT : ∀ g ∈ W, scaledShift κ w g ∈ W) (q : Polynomial k) {g : k → Polynomial Ω} (m : g ∈ W) : Polynomial.aeval (scaledShift κ w) q g ∈ W := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    refine W.smul_mem _ ?_
    induction n with
    | zero => simpa
    | succ n I =>
      rw [pow_succ', Module.End.mul_apply]
      exact hT _ I
variable (Ω) in
def mgB : Submodule k (k → Polynomial Ω) where
  carrier := {f | ∀ ξ, ∃ M : ℕ, ∀ t ≥ M, f (ξ - t * κ) = 0}
  add_mem' {f g} a b ξ := by
    obtain ⟨M, hM⟩ := a ξ
    obtain ⟨N, hN⟩ := b ξ
    exact ⟨max M N, fun t l => by rw [Pi.add_apply, hM t (le_of_max_le_left l), hN t (le_of_max_le_right l), add_zero]⟩
  zero_mem' ξ := ⟨0, fun _ _ => rfl⟩
  smul_mem' c f a ξ := (a ξ).imp fun M h t l => by rw [Pi.smul_apply, h t l, smul_zero]
theorem scaledShift_mem_boundedBelow {f : k → Polynomial Ω} (a : f ∈ mgB Ω κ) : scaledShift κ w f ∈ mgB Ω κ := fun ξ => (a (ξ + κ)).imp fun M h t l => by
  rw [scaledShift_apply, show ξ - t * κ + κ = ξ + κ - t * κ by ring, h t l, smul_zero]
variable (Ω) in
def mgS : Submodule k (k → Polynomial Ω) where
  carrier := {f | ∀ ξ, f ξ ≠ 0 → ∃ s : ℕ, ξ + s * κ = 0}
  add_mem' {f g} a b ξ h := by
    by_cases o : f ξ = 0
    · exact b ξ fun e => h (by rw [Pi.add_apply, o, e, add_zero])
    · exact a ξ o
  zero_mem' ξ h := absurd rfl h
  smul_mem' c f a ξ h := a ξ fun e => h (by rw [Pi.smul_apply, e, smul_zero])
theorem scaledShift_mem_stable_space {f : k → Polynomial Ω} (a : f ∈ mgS Ω κ) : scaledShift κ w f ∈ mgS Ω κ := fun ξ h => by
  obtain ⟨s, e⟩ := a (ξ + κ) fun e => h (by rw [scaledShift_apply, e, smul_zero])
  exact ⟨s + 1, by push_cast; linear_combination e⟩
theorem eq_zero_of_smul_add_derivative_eq_zero {P : Polynomial Ω} {a : k} (h : a • P + Polynomial.derivative P = 0) (P0 : P ≠ 0) : a = 0 := by
  have := congrArg (Polynomial.coeff · P.natDegree) h
  simp only [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_derivative, Polynomial.coeff_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, add_zero] at this
  rw [Algebra.smul_def] at this
  exact (map_eq_zero (algebraMap k Ω)).1 ((mul_eq_zero.1 this).resolve_right (Polynomial.leadingCoeff_ne_zero.2 P0))
theorem eq_zero_of_scalar_shift_equation {f : k → Polynomial Ω} (b : f ∈ mgB Ω κ) {p₁ p₂ : Ω} (e : ∀ ξ, ξ • f ξ + Polynomial.derivative (f ξ) = p₁ • f (ξ + κ) + p₂ • f (ξ + 2 * κ)) {ξ : k} (h : f ξ ≠ 0) : ξ = 0 := by
  classical
  obtain ⟨M, hM⟩ := b ξ
  let P : ℕ → Prop := fun t => f (ξ - t * κ) ≠ 0
  have P0 : P 0 := by simpa [P] using h
  have pt : P (Nat.findGreatest P M) := Nat.findGreatest_spec (Nat.zero_le M) P0
  generalize ht : Nat.findGreatest P M = t at pt
  have gt (s : ℕ) (l : t < s) : f (ξ - s * κ) = 0 := by
    rcases le_or_gt s M with q | q
    · exact not_not.1 (Nat.findGreatest_is_greatest (ht ▸ l) q)
    · exact hM s q.le
  have z1 := gt (t + 1) (Nat.lt_succ_self t)
  have z2 := gt (t + 2) (by omega)
  have e2 := e (ξ - (t + 2 : ℕ) * κ)
  rw [z2, smul_zero, map_zero, add_zero, show ξ - ((t + 2 : ℕ) : k) * κ + κ = ξ - ((t + 1 : ℕ) : k) * κ by push_cast; ring, z1, smul_zero, zero_add,
    show ξ - ((t + 2 : ℕ) : k) * κ + 2 * κ = ξ - t * κ by push_cast; ring] at e2
  have q2 : p₂ = 0 := (smul_eq_zero.1 e2.symm).resolve_right pt
  have e1 := e (ξ - (t + 1 : ℕ) * κ)
  rw [z1, smul_zero, map_zero, add_zero, q2, zero_smul, add_zero, show ξ - ((t + 1 : ℕ) : k) * κ + κ = ξ - t * κ by push_cast; ring] at e1
  have q1 : p₁ = 0 := (smul_eq_zero.1 e1.symm).resolve_right pt
  have e0 := e ξ
  rw [q1, q2, zero_smul, zero_smul, add_zero] at e0
  exact eq_zero_of_smul_add_derivative_eq_zero e0 h
section
variable [CharZero k]
def placedSeries (f : PolynomialPowerSeries Ω) : k → Polynomial Ω := Function.extend (fun j : ℕ => 2 * κ * (j : k)) (fun j => PowerSeries.coeff j f) 0
variable {κ} (κ0 : κ ≠ 0)
include κ0
theorem injective_two_mul_natCast : Function.Injective fun j : ℕ => 2 * κ * (j : k) := fun _ _ e => Nat.cast_injective (mul_left_cancel₀ (mul_ne_zero two_ne_zero κ0) e)
theorem placedSeries_apply_multiple (f : PolynomialPowerSeries Ω) (j : ℕ) : placedSeries κ f (2 * κ * j) = PowerSeries.coeff j f := (injective_two_mul_natCast κ0).extend_apply _ _ j
omit κ0 in
theorem placedSeries_eq_zero_of_not_multiple (f : PolynomialPowerSeries Ω) {ξ : k} (h : ¬∃ j : ℕ, 2 * κ * (j : k) = ξ) : placedSeries κ f ξ = 0 := Function.extend_apply' _ _ _ h
theorem placedSeries_eq_coeff_or_eq_zero (ξ : k) : (∃ j : ℕ, ξ = 2 * κ * j ∧ ∀ f : PolynomialPowerSeries Ω, placedSeries κ f ξ = PowerSeries.coeff j f) ∨ ((¬∃ j : ℕ, 2 * κ * (j : k) = ξ) ∧ ∀ f : PolynomialPowerSeries Ω, placedSeries κ f ξ = 0) := by
  by_cases h : ∃ j : ℕ, 2 * κ * (j : k) = ξ
  · obtain ⟨j, rfl⟩ := h
    exact .inl ⟨j, rfl, fun f => placedSeries_apply_multiple κ0 f j⟩
  · exact .inr ⟨h, fun f => placedSeries_eq_zero_of_not_multiple f h⟩
theorem placedSeries_add (f g : PolynomialPowerSeries Ω) (ξ : k) : placedSeries κ (f + g) ξ = placedSeries κ f ξ + placedSeries κ g ξ := by
  rcases placedSeries_eq_coeff_or_eq_zero (Ω := Ω) κ0 ξ with ⟨j, -, h⟩ | ⟨-, h⟩ <;> simp [h]
theorem placedSeries_sum {I : Type} (s : Finset I) (f : I → PolynomialPowerSeries Ω) (ξ : k) : placedSeries κ (∑ a ∈ s, f a) ξ = ∑ a ∈ s, placedSeries κ (f a) ξ := by
  rcases placedSeries_eq_coeff_or_eq_zero (Ω := Ω) κ0 ξ with ⟨j, -, h⟩ | ⟨-, h⟩ <;> simp [h]
theorem placedSeries_C_mul (s : Polynomial Ω) (f : PolynomialPowerSeries Ω) (ξ : k) : placedSeries κ (PowerSeries.C s * f) ξ = s * placedSeries κ f ξ := by
  rcases placedSeries_eq_coeff_or_eq_zero (Ω := Ω) κ0 ξ with ⟨j, -, h⟩ | ⟨-, h⟩ <;> simp [h]
theorem placedSeries_X_mul (f : PolynomialPowerSeries Ω) (ξ : k) : placedSeries κ (PowerSeries.X * f) ξ = placedSeries κ f (ξ - 2 * κ) := by
  rcases placedSeries_eq_coeff_or_eq_zero (Ω := Ω) κ0 ξ with ⟨j, rfl, h⟩ | ⟨n, h⟩
  · rw [h]
    rcases j with _ | j
    · rw [PowerSeries.coeff_zero_X_mul, placedSeries_eq_zero_of_not_multiple]
      rintro ⟨j', e⟩
      have : 2 * κ * ((j' + 1 : ℕ) : k) = 0 := by push_cast at e ⊢; linear_combination e
      exact (mul_eq_zero.1 this).elim (mul_ne_zero two_ne_zero κ0) (Nat.cast_ne_zero.2 j'.succ_ne_zero)
    · rw [PowerSeries.coeff_succ_X_mul, show 2 * κ * ((j + 1 : ℕ) : k) - 2 * κ = 2 * κ * j by push_cast; ring, placedSeries_apply_multiple κ0]
  · rw [h, placedSeries_eq_zero_of_not_multiple]
    rintro ⟨j', e⟩
    exact n ⟨j' + 1, by push_cast; linear_combination e⟩
theorem placedSeries_X_pow_mul (n : ℕ) (f : PolynomialPowerSeries Ω) (ξ : k) : placedSeries κ (PowerSeries.X ^ n * f) ξ = placedSeries κ f (ξ - 2 * κ * n) := by
  induction n generalizing ξ with
  | zero => simp
  | succ n I =>
    rw [pow_succ', mul_assoc, placedSeries_X_mul κ0, I]
    congr 1
    push_cast
    ring
theorem placedSeries_Dv (f : PolynomialPowerSeries Ω) (ξ : k) : placedSeries κ (WeightedDerivative (algebraMap k Ω (2 * κ)) f) ξ = ξ • placedSeries κ f ξ + Polynomial.derivative (placedSeries κ f ξ) := by
  rcases placedSeries_eq_coeff_or_eq_zero (Ω := Ω) κ0 ξ with ⟨j, rfl, h⟩ | ⟨-, h⟩
  · rw [h, h, WeightedDerivative, PowerSeries.coeff_mk, ← algebraMap_smul Ω (2 * κ * (j : k)), map_mul _ (2 * κ) (j : k), map_natCast, mul_comm]
  · simp [h]
theorem placedSeries_translate_mem_boundedBelow (f : PolynomialPowerSeries Ω) (θ : k) : (fun ξ => placedSeries κ f (ξ - θ)) ∈ mgB Ω κ := fun ξ => by
  by_cases q : ∃ t j : ℕ, 2 * κ * (j : k) = ξ - t * κ - θ
  · obtain ⟨t₀, j₀, e₀⟩ := q
    refine ⟨t₀ + 2 * j₀ + 1, fun t l => placedSeries_eq_zero_of_not_multiple f ?_⟩
    rintro ⟨j, e⟩
    have : ((t + 2 * j : ℕ) : k) = ((t₀ + 2 * j₀ : ℕ) : k) := mul_right_cancel₀ κ0 (by push_cast; linear_combination e - e₀)
    have := Nat.cast_injective this
    omega
  · exact ⟨0, fun t _ => placedSeries_eq_zero_of_not_multiple f fun ⟨j, e⟩ => q ⟨t, j, e⟩⟩
end
end ProPGrothendieck.SO.A.U
