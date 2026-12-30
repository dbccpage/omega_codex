import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.FourierTransform.HadamardLemma

open Filter Complex MeasureTheory
open scoped Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity

theorem smooth_const_mul_pow (c : ℂ) (j : ℕ) : Sm fun y : ℝ => c * (y : ℂ) ^ j := contDiff_const.mul (Complex.ofRealCLM.contDiff.pow j)

theorem hasDerivAt_const_mul_ofReal_pow (c : ℂ) (j : ℕ) (y : ℝ) : HasDerivAt (fun y : ℝ => c * (y : ℂ) ^ (j + 1)) (c * ((j : ℂ) + 1) * (y : ℂ) ^ j) y := by
  have h := ((hasDerivAt_pow (j + 1) (y : ℂ)).const_mul c).comp_ofReal
  convert h using 1
  simp only [Nat.add_sub_cancel]; push_cast; ring

theorem iteratedDeriv_monomial_eq_zero (k : ℕ) : ∀ (j : ℕ) (c : ℂ), j < k → ∀ y, iteratedDeriv k (fun y : ℝ => c * (y : ℂ) ^ j) y = 0 := by
  induction k with
  | zero => intro j c hj; omega
  | succ k ih =>
    intro j c hj y
    rw [iteratedDeriv_succ']
    cases j with
    | zero =>
      have : deriv (fun y : ℝ => c * (y : ℂ) ^ 0) = fun _ => 0 := by funext y; simp
      rw [this]; exact iteratedDeriv_fun_const_zero
    | succ j =>
      rw [show deriv (fun y : ℝ => c * (y : ℂ) ^ (j + 1)) = fun y : ℝ => c * ((j : ℂ) + 1) * (y : ℂ) ^ j from
        funext fun y => (hasDerivAt_const_mul_ofReal_pow c j y).deriv]
      exact ih j _ (by omega) y

theorem red (m : ℕ) : ∃ K : ℝ, ∀ (φ h : ℝ → ℂ) (A B : ℝ), Sm φ → Sm h → (∀ y : ℝ, 1 ≤ |y| → φ y = y ^ m * h y⁻¹) →
    (∀ x : ℝ, |x| ≤ 1 → ‖deriv φ x‖ ≤ B) → (∀ j ≤ m + 1, ∀ x : ℝ, |x| ≤ 1 → ‖iteratedDeriv j h x‖ ≤ A) →
    ∃ φ₀ H : ℝ → ℂ, Sm φ₀ ∧ Sm H ∧ (∀ y : ℝ, 1 ≤ |y| → φ₀ y = H y⁻¹) ∧ iteratedDeriv (m + 1) φ₀ = iteratedDeriv (m + 1) φ ∧
      (∀ x : ℝ, |x| ≤ 1 → ‖deriv φ₀ x‖ ≤ B + K * A) ∧ ∀ x : ℝ, |x| ≤ 1 → ‖deriv H x‖ ≤ A := by
  induction m with
  | zero =>
    refine ⟨0, fun φ h A B hφ hh he hB hA => ⟨φ, h, hφ, hh, fun y hy => by simpa using he y hy, rfl, fun x hx => by simpa using hB x hx,
      fun x hx => by simpa using hA 1 le_rfl x hx⟩⟩
  | succ m ih =>
    obtain ⟨K, hK⟩ := ih
    refine ⟨K + (m + 1), fun φ h A B hφ hh he hB hA => ?_⟩
    obtain ⟨h₁, hs, h1, h2⟩ := had hh
    have h0 : ‖h 0‖ ≤ A := by simpa using hA 0 (by omega) 0 (by simp)
    have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => φ y - h 0 * (y : ℂ) ^ (m + 1)) (deriv φ x - h 0 * ((m : ℂ) + 1) * (x : ℂ) ^ m) x :=
      fun x => (differentiable_of_smooth hφ x).hasDerivAt.sub (hasDerivAt_const_mul_ofReal_pow _ _ _)
    obtain ⟨φ₀, H, a1, a2, a3, a4, a5, a6⟩ := hK (fun y => φ y - h 0 * (y : ℂ) ^ (m + 1)) h₁ A (B + (m + 1) * A) (hφ.sub (smooth_const_mul_pow _ _)) hs
      (fun y hy => by
        have hy0 : (y : ℂ) ≠ 0 := by
          rw [Ne, Complex.ofReal_eq_zero]; rintro rfl; simp at hy; linarith
        rw [he y hy, h1 y⁻¹]; push_cast; field_simp; ring)
      (fun x hx => by
        rw [(hd x).deriv]
        have e1 : ‖h 0 * ((m : ℂ) + 1) * (x : ℂ) ^ m‖ ≤ (m + 1) * A := by
          rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          have e2 : ‖(m : ℂ) + 1‖ = m + 1 := by
            rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]; push_cast; ring
          rw [e2]
          have e3 : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
          have e4 : (0 : ℝ) ≤ m + 1 := by positivity
          calc ‖h 0‖ * (m + 1) * |x| ^ m ≤ A * (m + 1) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right h0 e4) e3 (by positivity) (mul_nonneg ((norm_nonneg _).trans h0) e4)
            _ = _ := by ring
        exact (norm_sub_le _ _).trans (add_le_add (hB x hx) e1))
      (fun j hj x hx => h2 j A (hA (j + 1) (by omega)) x hx)
    refine ⟨φ₀, H, a1, a2, a3, ?_, fun x hx => (a5 x hx).trans (le_of_eq (by ring)), a6⟩
    rw [iteratedDeriv_succ, a4, ← iteratedDeriv_succ]
    funext y
    rw [iteratedDeriv_fun_sub (hφ.contDiffAt.of_le (by exact_mod_cast le_top)) ((smooth_const_mul_pow _ _).contDiffAt.of_le (by exact_mod_cast le_top)),
      iteratedDeriv_monomial_eq_zero _ _ _ (by omega), sub_zero]

theorem dinv {ψ G : ℝ → ℂ} (hG : Differentiable ℝ G) (h : ∀ y : ℝ, 1 < |y| → ψ y = G y⁻¹) (y : ℝ) (hy : 1 < |y|) :
    deriv ψ y = -((y⁻¹ : ℝ) : ℂ) ^ 2 * deriv G y⁻¹ := by
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
  have e : ψ =ᶠ[𝓝 y] fun y => G y⁻¹ :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hy) h
  rw [e.deriv_eq]
  have h2 : HasDerivAt (fun y : ℝ => G y⁻¹) ((-(y ^ 2)⁻¹) • deriv G y⁻¹) y := (hG y⁻¹).hasDerivAt.scomp y (hasDerivAt_inv hy0)
  rw [h2.deriv, Complex.real_smul]; push_cast; ring

theorem exists_iteratedDeriv_eq_comp_inv {φ₀ H : ℝ → ℂ} (hH : Sm H) (h : ∀ y : ℝ, 1 < |y| → φ₀ y = H y⁻¹) (n : ℕ) :
    ∃ G : ℝ → ℂ, Sm G ∧ ∀ y : ℝ, 1 < |y| → iteratedDeriv n φ₀ y = G y⁻¹ := by
  induction n with
  | zero => exact ⟨H, hH, by simpa using h⟩
  | succ n ih =>
    obtain ⟨G, hG, hh⟩ := ih
    refine ⟨fun x => (-1 : ℂ) * (x : ℂ) ^ 2 * deriv G x, (smooth_const_mul_pow _ _).mul (smooth_deriv₂ hG), fun y hy => ?_⟩
    rw [iteratedDeriv_succ, dinv (differentiable_of_smooth hG) hh y hy]; ring

theorem norm_iteratedDeriv_succ_le_inv_sq {φ₀ H : ℝ → ℂ} (hH : Sm H) (h : ∀ y : ℝ, 1 < |y| → φ₀ y = H y⁻¹) (n : ℕ) :
    ∃ B : ℝ, ∀ y : ℝ, 1 < |y| → ‖iteratedDeriv (n + 1) φ₀ y‖ ≤ B * (y⁻¹) ^ 2 := by
  obtain ⟨G, hG, hh⟩ := exists_iteratedDeriv_eq_comp_inv hH h n
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn (smooth_deriv₂ hG).continuous.continuousOn
  refine ⟨M, fun y hy => ?_⟩
  have hy1 : |y⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ hy.le
  rw [iteratedDeriv_succ, dinv (differentiable_of_smooth hG) hh y hy, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM _ (abs_le.1 hy1)) (sq_nonneg _)

end GeneralLinearForms.Proofs₂.FourierTransformSmoothAtInfinity
