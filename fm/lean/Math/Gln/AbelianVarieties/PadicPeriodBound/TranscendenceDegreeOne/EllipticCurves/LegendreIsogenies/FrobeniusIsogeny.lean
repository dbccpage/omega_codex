import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreIsogenies.TwoLifts

open Polynomial Finset Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.Sd.I
open K
variable {p : ℕ} [hp : Fact p.Prime]
theorem lift {P : ℂ_[p][X]} (s : Sml P) : ∃ E, K.HasSmallCoefficients E ∧ up E = P := by
  obtain ⟨E, e⟩ := (mem_lifts (f := (O p).subtype) P).1 ((lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, (s n).le⟩, rfl⟩)
  exact ⟨E, small_iff_norm_coeff_lt_one.2 fun i => by simpa [← e] using s i, e⟩
theorem lift_legendreCubic_eq {y : ℂ_[p]} (h : ‖y‖ ≤ 1) : up (LegendreCubic₂ y) = lq y := by simp [up, LegendreCubic₂, lq, toO_eq h]
theorem int_of {x : ℂ_[p]} {u v : O p} (h : ‖(u : ℂ_[p])‖ < 1) (e : x * (1 + u) = v) : ∃ t : O p, (t : ℂ_[p]) = x := by
  refine ⟨⟨x, ?_⟩, rfl⟩
  have := O.le v
  rwa [← e, norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne'), norm_one, max_eq_left h.le, mul_one] at this

theorem _root_.MumfordTateTateForms.LG.Sd.K.isogeny_compatible_frobenius : Isog CubicTransportElement := fun p _ y y' μ κ a b c h2 g n μ0 F => by
  have cq := cubic_condition_legendre_cubic h2 g
  have y1 : ‖y'‖ ≤ 1 := by
    rw [← sub_add_cancel y' (y ^ p)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le n.le (by rw [norm_pow, g.1, one_pow]))
  obtain ⟨⟨s1, s2, s3⟩, curveCondition, der, snd⟩ := F
  obtain ⟨a₁, a1, a2⟩ := lift s1
  obtain ⟨b₁, b1, b2⟩ := lift s2
  obtain ⟨c₁, c1, c2⟩ := lift s3
  rw [← lift_legendreCubic_eq g.1.le] at c2 curveCondition snd
  obtain rfl : a = up (X ^ p + a₁) := by simp [up, a2]
  obtain rfl : b = up (1 + b₁) := by simp [up, b2]
  obtain rfl : c = up (LegendreCubic₂ y ^ (p / 2) + c₁) := by simp [up, c2]
  clear a2 b2 c2 s1 s2 s3
  obtain ⟨ϖ, l, d⟩ := exists_common_divisor_of_small_list [a₁, b₁, c₁] (by simp [a1, b1, c1])
  have cc : (LegendreCubic₂ y ^ (p / 2) + c₁).coeff (LegendreCubic₂ y ^ (p / 2)).natDegree = 1 + c₁.coeff (LegendreCubic₂ y ^ (p / 2)).natDegree := by rw [coeff_add, (cq.mon.pow _).coeff_natDegree]
  have bb : (1 + b₁).eval 0 ^ 2 = 1 + b₁.coeff 0 * (2 + b₁.coeff 0) := by rw [eval_add, eval_one, ← coeff_zero_eq_eval_zero]; ring
  have d1 : C ϖ ∣ X ^ p + a₁ - X ^ p := by simpa using d a₁ (by simp)
  have d2 : C ϖ ∣ 1 + b₁ - 1 := by simpa using d b₁ (by simp)
  have d3 : C ϖ ∣ LegendreCubic₂ y ^ (p / 2) + c₁ - LegendreCubic₂ y ^ (p / 2) := by simpa using d c₁ (by simp)
  generalize X ^ p + a₁ = a at *
  generalize 1 + b₁ = b at *
  generalize LegendreCubic₂ y ^ (p / 2) + c₁ = c at *
  obtain ⟨μ, rfl⟩ := int_of (x := μ) (small_iff_norm_coeff_lt_one.1 c1 _) (v := (derivative a * b - 2 * a * derivative b).coeff (LegendreCubic₂ y ^ (p / 2)).natDegree) (by
    have : up (derivative a * b - 2 * a * derivative b) = C μ * up c := by rw [← der]; simp [up, derivative_map]
    have := congrArg (coeff · (LegendreCubic₂ y ^ (p / 2)).natDegree) this
    simp only [coeff_C_mul, coeff_map, cc] at this
    exact this.symm)
  obtain ⟨k, hk⟩ := int_of (x := κ * (μ : ℂ_[p])) (u := b₁.coeff 0 * (2 + b₁.coeff 0)) (by
      rw [Subring.coe_mul, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (O.le _)).trans_lt (small_iff_norm_coeff_lt_one.1 b1 0))
    (v := (C (p : O p) * X * b ^ 2 - C μ ^ 2 * a - 4 * LegendreCubic₂ y * (derivative (derivative b) * b - derivative b ^ 2) - 2 * derivative (LegendreCubic₂ y) * derivative b * b).eval 0) (by
    have : up (C (p : O p) * X * b ^ 2 - C μ ^ 2 * a - 4 * LegendreCubic₂ y * (derivative (derivative b) * b - derivative b ^ 2) - 2 * derivative (LegendreCubic₂ y) * derivative b * b) =
        C (κ * (μ : ℂ_[p])) * up (b ^ 2) := by
      simp only [up, derivative_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, Polynomial.map_ofNat, map_pow, map_natCast, Polynomial.map_natCast,
        Subring.coe_subtype] at snd ⊢
      linear_combination -snd
    have := congrArg (eval 0) this
    rw [eval_zero_map, eval_mul, eval_C, eval_zero_map, eval_pow, bb] at this
    exact this.symm)
  have inj : Function.Injective (up (p := p)) := map_injective _ Subtype.val_injective
  have H := fun j => main (cq.fn j) cq l (y := toO y') (μ := μ) (L := C (p : O p) * X - C k * 1) d1 d2 d3
    (inj (by simpa [up, toO_eq y1] using curveCondition)) (inj (by simpa [up, derivative_map] using der))
    (inj (by
      rw [← hk] at snd
      simp only [up, derivative_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, Polynomial.map_ofNat, map_pow, map_natCast,
        Polynomial.map_natCast, Subring.coe_subtype, mul_one] at snd ⊢
      exact snd))
  have e : (LegendreCubic₂ y').comp (X ^ p) = gq (C (toO y')) (X ^ p) := by simp [LegendreCubic₂, gq]
  have B := cq.base
  simp only [(cq.fn _).sub, (cq.fn _).smul, Fin.forall_fin_two] at H B
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one] at B
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := H
  rw [B.1.1] at h1 h2
  rw [B.1.2] at h3 h4
  rw [B.2.1] at h2
  rw [B.2.2] at h4
  have T : ∀ i j : Fin 2, CubicTransportElement p y y' i j = sg i j * sh (gq (C (toO y')) (X ^ p) - LegendreCubic₂ y ^ (2 * (p / 2) + 1)) (pw (p / 2) (red (LegendreCubic₂ y) j)) 0
    (derivative (X ^ p) * (X ^ p) ^ i.1) := fun i j => by simp only [CubicTransportElement, PullbackMatrix₂, pull, e, X_pow_comp]
  ext i j
  refine (T i j).trans ?_
  fin_cases i <;> fin_cases j
  · simpa [sg] using h1
  · simpa [sg] using h3
  · refine mul_left_cancel₀ μ0 ?_
    simp [sg, hk] at h2 ⊢
    linear_combination -h2
  · simp [sg] at h4 ⊢
    rw [eq_div_iff μ0, mul_comm, h4]

end MumfordTateTateForms.LG.Sd.I
