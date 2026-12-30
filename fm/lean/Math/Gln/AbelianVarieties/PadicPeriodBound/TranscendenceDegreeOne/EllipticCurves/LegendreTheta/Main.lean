import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.FamilyAnalytic

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG

open Matrix
variable {τ τ' R β ω : ℂ} {l : ℕ}
theorem th_jet {F G} (hF : IsThetaFunctionSequence F) (hG : IsThetaFunctionSequence G) (e : ∀ u, G 0 u = R * exp (β * (u / ω) ^ 2) * F 0 (u / ω)) :
    G 0 0 = R * F 0 0 ∧ G 1 0 = R / ω * F 1 0 ∧ G 2 0 = R / ω ^ 2 * (2 * β * F 0 0 + F 2 0) := by
  obtain ⟨s, a, b, c⟩ := hF.gauss R β ω
  have e1 := deriv_eq_of_hasDerivAt_of_eq (hG 0) a e
  exact ⟨by simpa using e 0, by simpa [b] using e1 0, by simpa using deriv_eq_of_hasDerivAt_of_eq (hG 1) c e1 0⟩
theorem th_move (h : 0 < τ.im) (h' : 0 < τ'.im) (hR : R ≠ 0) (hω : ω ≠ 0)
    (e : ∀ i u, tH τ' i 0 u = R * exp (β * (u / ω) ^ 2) * tH τ i 0 (u / ω)) :
    thT τ' = thT τ ∧ thS τ' = thS τ ∧ thW τ' = thW τ / ω ∧ thK τ' = (thK τ - β) / ω ^ 2 := by
  obtain ⟨a, b, c⟩ := jacobiTheta_null_ne_zero h
  have j := fun i => th_jet (jacobiTheta_derivative_chain h i) (jacobiTheta_derivative_chain h' i) (e i)
  have w : thW τ' = thW τ / ω := by simp only [thW, j]; field_simp
  have k : thK τ' = (thK τ - β) / ω ^ 2 := by simp only [thK, j]; field_simp; ring
  have n := thetaPeriod_ne_zero h
  refine ⟨by simp only [thT, j]; field_simp, funext₂ fun i z => ?_, w, k⟩
  have : thC τ i = thC τ' i * R := by fin_cases i <;> simp [thC, j] <;> field_simp
  rw [thS, thS, e, w, k, this, show z / (thW τ / ω) / ω = z / thW τ by field_simp,
    show thK τ * (z / thW τ) ^ 2 = (thK τ - β) / ω ^ 2 * (z / (thW τ / ω)) ^ 2 + β * (z / thW τ) ^ 2 by field_simp; ring, exp_add]
  ring
theorem mobius_im_div_one_add_mul_pos (h : 0 < τ.im) (r : ℝ) : 1 + r * τ ≠ 0 ∧ 0 < (τ / (1 + r * τ)).im := by
  have n : 1 + r * τ ≠ 0 := fun e => by
    have : r = 0 := by simpa [h.ne'] using congrArg im e
    simp [this] at e
  refine ⟨n, ?_⟩
  rw [div_im, ← sub_div]
  refine div_pos ?_ (normSq_pos.2 n)
  simp; nlinarith
theorem th_low (h : 0 < τ.im) : ∃ R : ℂ, R ≠ 0 ∧ ∀ i u, tH (τ / (1 + 8 * τ)) i 0 u =
    R * exp (8 * π * I / (1 + 8 * τ) * (u / (1 + 8 * τ)⁻¹) ^ 2) * tH τ i 0 (u / (1 + 8 * τ)⁻¹) := by
  obtain ⟨R, hR, e⟩ := exists_theta_div_one_add_eight_mul h
  have c : 1 + 8 * τ ≠ 0 := by simpa using (mobius_im_div_one_add_mul_pos h 8).1
  refine ⟨R, hR, fun i u => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, thB i = m / 2 := ⟨![1, 0, 0, 1] i, by fin_cases i <;> simp [thB]⟩
  rw [tH, tH, e, hm, ← thetaCharDeriv_add_intCast (u := _ + _) (4 * m), theta_characteristic_add, ← mul_assoc, mul_assoc R (exp _) (exp _), ← exp_add]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg (ThetaCharDeriv 0 (thA i) · τ) ?_)
  · refine exp_eq_exp_iff_exists_int.2 ⟨-m ^ 2, ?_⟩
    push_cast; field_simp; ring
  · push_cast; field_simp; ring
theorem th_deck {φ ψ : ℂ → ℂ} {γ : Mx 1 ℤ} (m : ∀ τ : ℂ, 0 < τ.im → 0 < (φ τ).im ∧ 0 < (ψ τ).im ∧ ψ (φ τ) = τ ∧ φ (ψ τ) = τ ∧
    thT (φ τ) = thT τ ∧ thS (φ τ) = thS τ ∧ ∀ j, thP (φ τ) j = thP τ 0 * γ 0 j + thP τ 1 * γ 1 j ∧
      thE (φ τ) j = thE τ 0 * γ 0 j + thE τ 1 * γ 1 j) : (thFam.raw l).Deck γ := by
  refine ⟨fun y _ => φ (y 0), Set.InvOn.bijOn (f' := fun y _ => ψ (y 0)) ⟨fun y h => funext fun k => ?_, fun y h => funext fun k => ?_⟩
    (fun y h => (m _ h).1) fun y h => (m _ h).2.1, fun y h => ?_⟩
  · rw [Subsingleton.elim k 0]; exact (m _ h).2.2.1
  · rw [Subsingleton.elim k 0]; exact (m _ h).2.2.2.1
  · obtain ⟨-, -, -, -, a, b, c⟩ := m _ h
    refine ⟨funext fun _ => a, rfl, fun i => funext fun z => congrFun₂ b _ _, ?_, ?_⟩ <;> refine Matrix.ext fun i j => ?_
    · exact (c j).1.trans (th_sum fun k => thP (y 0) k * γ k j).symm
    · exact (c j).2.trans (th_sum fun k => thE (y 0) k * γ k j).symm
theorem th_I : thT I = -1 ∧ thK I = π / 2 := by
  have h : 0 < I.im := by simp
  obtain ⟨a, -, c⟩ := jacobiTheta_null_ne_zero h
  constructor
  · have := (MumfordTateTateForms.Q.Le.th_S I h).1
    rw [show -1 / I = I by simp, I_sq, MumfordTateTateForms.Q.Le.tA, MumfordTateTateForms.Q.Le.tB, ← jacobiTheta_null_values.2.1, ← jacobiTheta_null_values.2.2] at this
    rw [thT, this]; field_simp
  · have := (th_jet (R := 1) (β := π) (ω := I) (jacobiTheta_derivative_chain h 1) (jacobiTheta_derivative_chain h 1) fun u => by
      simp only [tH, thA, thB, Matrix.cons_val, add_zero]
      rw [theta_inversion_at_I, one_mul, div_pow, I_sq, div_I]
      congr 2 <;> ring).2.2
    rw [I_sq] at this
    rw [thK]; field_simp; linear_combination -this / 2
theorem th_leg (f : (thFam.raw l).Fam l) : Leg l (thFam.raw l) fun _ => I := by
  have h : 0 < I.im := by simp
  refine ⟨f, rfl, rfl, rfl, fun y h i j => ?_, h, th_I.1, ⟨-I, by simp, fun s => ?_⟩, 8, by norm_num,
    th_deck (φ := (· + 8)) (ψ := (· - 8)) fun τ h => ?_,
    th_deck (φ := fun τ => τ / (1 + 8 * τ)) (ψ := fun τ => τ / (1 - 8 * τ)) fun τ h => ?_⟩
  · rw [th_conn h]
    exact mul_inv_cancel_left₀ (mul_ne_zero (mul_ne_zero two_ne_zero (th_sig h).ne.1) (sub_ne_zero.2 (th_sig h).ne.2)) _
  · have ω := thetaPeriod_ne_zero h
    have := ofReal_ne_zero.2 Real.pi_ne_zero
    have e : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ s : Fin 2 → Fin 2, slotwiseTensorAction (fun _ => M) (fun t => ((if t 0 = t 1 then 1 else 0 : ℤ) : ℂ)) s =
        M (s 0) 0 * M (s 1) 0 + M (s 0) 1 * M (s 1) 1 := fun M s => by
      rw [slotwiseTensorAction, ← (finTwoArrowEquiv _).symm.sum_comp, Fintype.sum_prod_type]
      simp
    have k : ∀ a b : Fin 2, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (∀ j, M 0 j = (2 * π * I)⁻¹ * thP I j ∧ M 1 j = (2 * π * I)⁻¹ * thE I j) →
        (2 * π * I) ^ 1 * (M a 0 * M b 0 + M a 1 * M b 1) = if a = b then 0 else -I := fun a b M hM => by
      have := I_sq
      fin_cases a <;> fin_cases b <;> simp [hM, thP, thE, th_I.2] <;> field_simp <;> grind
    exact (congrArg _ (e _ s)).trans (k _ _ _ (thFam.per_eq _))
  · have e : tH (τ + 8) = tH τ := funext₃ fun i k u => by
      obtain ⟨m, hm⟩ : ∃ m : ℤ, thA i = m / 2 := ⟨![1, 0, 1, 0] i, by fin_cases i <;> simp [thA]⟩
      rw [tH, tH, hm, thetaDeriv_half_tau_add_eight]
    have w : thW (τ + 8) = thW τ := by rw [thW, e, thW]
    have k : thK (τ + 8) = thK τ := by rw [thK, e, thK]
    refine ⟨by simpa using h, by simpa using h, by simp, by simp, by rw [thT, e, thT],
      funext₂ fun i z => by rw [thS, w, k, thC, e, thS, thC], fun j => ?_⟩
    fin_cases j <;> simp [thP, thE, w, k]
    constructor <;> ring
  · obtain ⟨c, h'⟩ := mobius_im_div_one_add_mul_pos h 8
    obtain ⟨c', h''⟩ := mobius_im_div_one_add_mul_pos h (-8)
    simp only [ofReal_neg, ofReal_ofNat, neg_mul, ← sub_eq_add_neg] at c h' c' h''
    obtain ⟨R, hR, e⟩ := th_low h
    obtain ⟨a, b, w, k⟩ := th_move h h' hR (inv_ne_zero c) e
    have ω := thetaPeriod_ne_zero h
    refine ⟨h', h'', ?_, ?_, a, b, fun j => ?_⟩
    · rw [div_div, show (1 + 8 * τ) * (1 - 8 * (τ / (1 + 8 * τ))) = 1 by field_simp; ring, div_one]
    · rw [div_div, show (1 - 8 * τ) * (1 + 8 * (τ / (1 - 8 * τ))) = 1 by field_simp; ring, div_one]
    · fin_cases j <;> simp [thP, thE, w, k] <;> constructor <;> field_simp <;> ring

theorem legendre_theta : LegendreThetaStatement := ⟨thFam, fun _ => I, mul_comm _ _, fun _ hl => ⟨thetaFamily_raw_moving hl, th_leg⟩⟩
theorem legendreSharpConditions_of_sigmaFibre (h : SigmaFibreStatement) : LegendreSharpConditions := fun l hl o => ⟨_, _, th_leg (h _ l hl o (thetaFamily_raw_moving hl.ne_zero))⟩

end MumfordTateTateForms.LG
