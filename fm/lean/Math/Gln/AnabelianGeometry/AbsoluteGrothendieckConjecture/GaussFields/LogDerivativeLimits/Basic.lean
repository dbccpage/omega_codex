import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

section ultra

variable {R : Type*} [NormedRing R] [IsUltrametricDist R]

theorem nonarch_norm_add_le_bound {x y : R} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x + y‖ ≤ e :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem nonarch_norm_sub_le_bound {x y : R} {e : ℝ} (hx : ‖x‖ ≤ e) (hy : ‖y‖ ≤ e) : ‖x - y‖ ≤ e := by
  rw [sub_eq_add_neg]; exact nonarch_norm_add_le_bound hx (by rwa [norm_neg])

theorem nonarch_norm_sum_le_bound {ι : Type*} (s : Finset ι) (f : ι → R) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i ∈ s, ‖f i‖ ≤ e) : ‖∑ i ∈ s, f i‖ ≤ e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using he
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact nonarch_norm_add_le_bound (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_mul_le_bound_of_le_one {x y : R} {e : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ e) (he : 0 ≤ e) :
    ‖x * y‖ ≤ e :=
  (norm_mul_le x y).trans (by nlinarith [norm_nonneg x, norm_nonneg y])

end ultra

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]

theorem zero_le_prime_rpow_neg (k : ℕ) : (0 : ℝ) ≤ (p : ℝ) ^ (-(k : ℝ)) :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem norm_prime_pow_eq_rpow_neg₂ (S : gaussFieldSetting p CC) (k : ℕ) :
    ‖(p : CC) ^ k‖ = (p : ℝ) ^ (-(k : ℝ)) := by
  rw [norm_pow, S.norm_p, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_pow]

theorem toZModPow_mono {a b : ℤ_[p]} {k k' : ℕ} (hk : k ≤ k')
    (h : PadicInt.toZModPow k' a = PadicInt.toZModPow k' b) :
    PadicInt.toZModPow k a = PadicInt.toZModPow k b := by
  rw [← PadicInt.cast_toZModPow k k' hk, h, PadicInt.cast_toZModPow k k' hk]

variable [IsUltrametricDist CC]

theorem norm_zp_apply_le_one (S : gaussFieldSetting p CC) (a : ℤ_[p]) : ‖S.zp a‖ ≤ 1 := by
  have hcl : IsClosed {b : ℤ_[p] | ‖S.zp b‖ ≤ 1} :=
    isClosed_le (continuous_norm.comp S.zp_cont) continuous_const
  refine PadicInt.denseRange_natCast.induction_on a hcl ?_
  intro n
  simp only [map_natCast]
  exact IsUltrametricDist.norm_natCast_le_one CC n

theorem norm_zp_sub_le_of_toZModPow_eq (S : gaussFieldSetting p CC) (k : ℕ) {a b : ℤ_[p]}
    (h : PadicInt.toZModPow k a = PadicInt.toZModPow k b) :
    ‖S.zp a - S.zp b‖ ≤ (p : ℝ) ^ (-(k : ℝ)) := by
  have hmem : a - b ∈ RingHom.ker (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  have h2 : S.zp a - S.zp b = (p : CC) ^ k * S.zp t := by
    rw [← map_sub, ht, map_mul, map_pow, map_natCast]
  rw [h2, norm_mul, norm_prime_pow_eq_rpow_neg₂ S k]
  exact mul_le_of_le_one_right (zero_le_prime_rpow_neg k) (norm_zp_apply_le_one S t)

theorem isometricAutFixing_continuous {K : Subfield CC} (σ : isometricAutFixing K) : Continuous σ.1 := by
  have : Isometry σ.1 := by
    refine AddMonoidHomClass.isometry_of_norm σ.1 ?_
    intro a; exact isometricAutFixing_norm σ a
  exact this.continuous

theorem isometricAut_fixes_zp (S : gaussFieldSetting p CC) (σ : isometricAutFixing S.FF) (a : ℤ_[p]) :
    σ.1 (S.zp a) = S.zp a := by
  have hcl : IsClosed {b : ℤ_[p] | σ.1 (S.zp b) = S.zp b} :=
    isClosed_eq ((isometricAutFixing_continuous σ).comp S.zp_cont) S.zp_cont
  refine PadicInt.denseRange_natCast.induction_on a hcl ?_
  intro n
  simp only [map_natCast]

section D

variable {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC}

theorem isLogDerivations_mem (hD : isLogDerivations S D) (j : Fin S.g) {a : CC} (ha : a ∈ S.FF) : D j a ∈ S.FF :=
  (hD j).1 a ha

theorem isLogDerivations_sub (hD : isLogDerivations S D) (j : Fin S.g) {a b : CC} (ha : a ∈ S.FF)
    (hb : b ∈ S.FF) : D j (a - b) = D j a - D j b := by
  have h := (hD j).2.1 (a - b) (S.FF.sub_mem ha hb) b hb
  rw [sub_add_cancel] at h
  rw [h]; ring

theorem logDerivation_apply_one (hD : isLogDerivations S D) (j : Fin S.g) : D j 1 = 0 := by
  have h := (hD j).2.2.1 1 S.FF.one_mem 1 S.FF.one_mem
  rw [mul_one, one_mul] at h
  linear_combination -h

theorem isLogDerivations_mul (hD : isLogDerivations S D) (j : Fin S.g) {a b : CC} (ha : a ∈ S.FF)
    (hb : b ∈ S.FF) : D j (a * b) = a * D j b + b * D j a :=
  (hD j).2.2.1 a ha b hb

theorem isLogDerivations_inv (hD : isLogDerivations S D) (j : Fin S.g) {a : CC} (ha : a ∈ S.FF) (h0 : a ≠ 0) :
    D j a⁻¹ = -(D j a / a ^ 2) := by
  have h := isLogDerivations_mul hD j ha (S.FF.inv_mem ha)
  rw [mul_inv_cancel₀ h0, logDerivation_apply_one hD j] at h
  have h' : a * D j a⁻¹ = -(a⁻¹ * D j a) := by linear_combination -h
  have h2 : D j a⁻¹ = a⁻¹ * (a * D j a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  rw [h2, h']
  ring

theorem isLogDerivations_div (hD : isLogDerivations S D) (j : Fin S.g) {a b : CC} (ha : a ∈ S.FF)
    (hb : b ∈ S.FF) (h0 : b ≠ 0) : D j (a / b) = D j a / b - a * D j b / b ^ 2 := by
  rw [div_eq_mul_inv, isLogDerivations_mul hD j ha (S.FF.inv_mem hb), isLogDerivations_inv hD j hb h0]
  ring

theorem D_C'mul (hD : isLogDerivations S D) (j : Fin S.g) {c a : CC} (hc : c ∈ S.C')
    (ha : a ∈ S.FF) : D j (c * a) = c * D j a := by
  rw [isLogDerivations_mul hD j (constants_mem_FF S c hc) ha, (hD j).2.2.2.1 c hc, mul_zero, add_zero]

theorem norm_derivation_le_inv_pow_three_mul (hde : S.de ≠ 0) (hbd : ∀ j, ∀ a ∈ S.FF, ‖S.de ^ 3 * D j a‖ ≤ ‖a‖)
    (j : Fin S.g) {a : CC} (ha : a ∈ S.FF) : ‖D j a‖ ≤ ‖S.de‖⁻¹ ^ 3 * ‖a‖ := by
  have h := hbd j a ha
  rw [norm_mul, norm_pow] at h
  have hp : 0 < ‖S.de‖ ^ 3 := pow_pos (norm_pos_iff.2 hde) 3
  rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hp]
  linarith [mul_comm (‖S.de‖ ^ 3) ‖D j a‖]

end D

theorem logDerivApproximant_mem {S : gaussFieldSetting p CC} {D : Fin S.g → CC → CC} (hD : isLogDerivations S D) {h : ℕ}
    {f : Fin h → ℕ → CC} (hf : ∀ i k, f i k ∈ S.FF) (i : Fin h) (k : ℕ) (j : Fin S.g) :
    logDerivApproximant D f i k j ∈ S.FF :=
  S.FF.div_mem (isLogDerivations_mem hD j (hf i k)) (hf i k)

theorem mem_gaussField_of_tendsto {S : gaussFieldSetting p CC} (hcl : IsClosed (S.FF : Set CC)) {u : ℕ → CC}
    {a : CC} (hu : ∀ k, u k ∈ S.FF) (ha : Filter.Tendsto u Filter.atTop (nhds a)) : a ∈ S.FF :=
  hcl.mem_of_tendsto ha (Filter.Eventually.of_forall hu)

theorem gaussLinearCombination_mem (S : gaussFieldSetting p CC) {h : ℕ} {w : Fin S.g → Fin h → CC}
    (hw : ∀ a i, w a i ∈ S.C') (i : Fin h) : gaussLinearCombination S w i ∈ S.FF :=
  S.FF.sum_mem fun a _ => S.FF.mul_mem (gaussVariable_mem_FF S a) (constants_mem_FF S _ (hw a i))

theorem norm_gaussVariable (S : gaussFieldSetting p CC) (a : Fin S.g) : ‖S.y a‖ = 1 := by
  have h := S.gauss (MvPolynomial.X a)
  rw [MvPolynomial.eval₂_X] at h
  rw [h]
  simp [mvPolynomialGaussNorm, MvPolynomial.support_X, MvPolynomial.coeff_X]

theorem gaussLinearCombination_le (S : gaussFieldSetting p CC) {h : ℕ} {w : Fin S.g → Fin h → CC}
    (hw : ∀ a i, ‖w a i‖ ≤ 1) (i : Fin h) : ‖gaussLinearCombination S w i‖ ≤ 1 :=
  nonarch_norm_sum_le_bound _ _ zero_le_one fun a _ => norm_mul_le_bound_of_le_one (norm_gaussVariable S a).le (hw a i) zero_le_one

end AbsoluteGrothendieck.GaussFields.LogDerivativeLimits

end
