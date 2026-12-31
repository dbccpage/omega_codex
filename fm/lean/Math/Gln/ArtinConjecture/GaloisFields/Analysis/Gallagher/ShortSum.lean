import Gln.ArtinConjecture.GaloisFields.Analysis.Gallagher.ShiftPastPole
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
noncomputable section
namespace ArtinGaloisProofs.GallagherWindowSum

def ker (T x : ℝ) (z : ℂ) : ℂ := cexp (z ^ 2 / (4 * (T : ℂ) ^ 2) + z * Real.log x)

theorem ker_norm (T x : ℝ) (z : ℂ) :
    ‖ker T x z‖ = Real.exp ((z.re ^ 2 - z.im ^ 2) / (4 * T ^ 2) + z.re * Real.log x) := by
  rw [ker, Complex.norm_exp]
  congr 1
  rw [show (4 * (T : ℂ) ^ 2) = ((4 * T ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  rw [Complex.add_re, Complex.div_ofReal_re]
  simp [sq]

theorem win {T : ℝ} (hT : 0 < T) (x σ l : ℝ) :
    ∫ t : ℝ, ker T x (σ + t * I) * cexp (-((σ + t * I) * l)) =
      ((2 * Real.sqrt Real.pi * T * Real.exp (-(T * (Real.log x - l)) ^ 2) : ℝ) : ℂ) := by
  have h0 : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  set L : ℝ := Real.log x - l with hL
  have e : ∀ t : ℝ, ker T x (σ + t * I) * cexp (-((σ + t * I) * l)) =
      cexp (((-(1 / (4 * T ^ 2)) : ℝ) : ℂ) * (t : ℂ) ^ 2 + ((σ : ℂ) / (2 * (T : ℂ) ^ 2) + L) * I * t +
        ((σ : ℂ) ^ 2 / (4 * (T : ℂ) ^ 2) + σ * L)) := by
    intro t
    rw [ker, ← Complex.exp_add]
    congr 1
    rw [hL]
    push_cast
    field_simp
    ring_nf
    simp [I_sq]
    ring
  simp only [e]
  rw [integral_cexp_quadratic (by rw [ofReal_re]; exact neg_neg_of_pos (by positivity))]
  have e1 : (Real.pi : ℂ) / -((-(1 / (4 * T ^ 2)) : ℝ) : ℂ) = ((Real.pi * (2 * T) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp; ring
  have e2 : (σ : ℂ) ^ 2 / (4 * (T : ℂ) ^ 2) + σ * L -
      (((σ : ℂ) / (2 * (T : ℂ) ^ 2) + L) * I) ^ 2 / (4 * ((-(1 / (4 * T ^ 2)) : ℝ) : ℂ)) =
      ((-(T * L) ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp; ring_nf; simp [I_sq]
  rw [e1, e2, ← ofReal_exp, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← ofReal_cpow (by positivity),
    ← ofReal_mul, ofReal_inj, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)]
  ring

theorem window_sum (d : ℕ+ → ℝ) (hd : ∀ m, 0 ≤ d m) (H : ℂ → ℂ) {T x b : ℝ} (hT : 0 < T)
    (hH : ∀ z : ℂ, z.re = b → HasSum (fun m : ℕ+ => (d m : ℂ) * ((m : ℕ) : ℂ) ^ (-z)) (H z)) :
    (Summable fun m : ℕ+ => d m * Real.exp (-(T * (Real.log x - Real.log (m : ℕ))) ^ 2)) ∧
    (((2 * Real.sqrt Real.pi * T * ∑' m : ℕ+, d m * Real.exp (-(T * (Real.log x - Real.log (m : ℕ))) ^ 2)) : ℝ) : ℂ) =
      ∫ t : ℝ, ker T x (b + t * I) * H (b + t * I) := by
  set C := Real.exp (b ^ 2 / (4 * T ^ 2) + b * Real.log x)
  have hm : ∀ (m : ℕ+) (z : ℂ), ((m : ℕ) : ℂ) ^ (-z) = cexp (-(z * (Real.log (m : ℕ) : ℝ))) := by
    intro m z
    rw [cpow_def_of_ne_zero (by exact_mod_cast m.pos.ne'), ← natCast_log]
    congr 1; ring
  let f : ℕ+ → ℝ → ℂ := fun m t => (d m : ℂ) * (ker T x (b + t * I) * cexp (-((b + t * I) * (Real.log (m : ℕ) : ℝ))))
  have hn : ∀ m t, ‖f m t‖ = d m * Real.exp (-(b * Real.log (m : ℕ))) * C * Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) := by
    intro m t
    simp only [f, norm_mul, ker_norm, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd m), C,
      mul_assoc, ← Real.exp_add]
    congr 2
    simp [-Complex.natCast_log]
    ring
  have hg : Integrable fun t : ℝ => Real.exp (-(1 / (4 * T ^ 2)) * t ^ 2) := integrable_exp_neg_mul_sq (by positivity)
  have hfi : ∀ m, Integrable (f m) := fun m =>
    (hg.const_mul (d m * Real.exp (-(b * Real.log (m : ℕ))) * C)).mono' (by unfold f ker; fun_prop)
      (Eventually.of_forall fun t => (hn m t).le)
  have hs : Summable fun m : ℕ+ => d m * Real.exp (-(b * Real.log (m : ℕ))) := by
    have := (hH (b : ℂ) (by simp)).summable.norm
    refine this.congr fun m => ?_
    rw [hm, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd m)]
    simp [-Complex.natCast_log]
  have hsum : Summable fun m => ∫ t, ‖f m t‖ := by
    simp only [hn, integral_const_mul]
    exact (hs.mul_right _).mul_right _
  have key := hasSum_integral_of_summable_integral_norm hfi hsum
  have e1 : ∀ m, ∫ t, f m t =
      (((2 * Real.sqrt Real.pi * T) * (d m * Real.exp (-(T * (Real.log x - Real.log (m : ℕ))) ^ 2)) : ℝ) : ℂ) := by
    intro m
    simp only [f]
    rw [integral_const_mul, win hT x b, ← ofReal_mul]
    congr 1; ring
  have e2 : ∀ t : ℝ, ∑' m, f m t = ker T x (b + t * I) * H (b + t * I) := by
    intro t
    have := (hH (b + t * I) (by simp)).mul_left (ker T x (b + t * I))
    refine (this.congr_fun fun m => ?_).tsum_eq
    simp only [f, hm]; ring
  simp only [e1, e2] at key
  have h3 : Summable fun m : ℕ+ => (2 * Real.sqrt Real.pi * T) * (d m * Real.exp (-(T * (Real.log x - Real.log (m : ℕ))) ^ 2)) :=
    Complex.summable_ofReal.1 key.summable
  refine ⟨(summable_mul_left_iff (by positivity)).1 h3, ?_⟩
  rw [← key.tsum_eq, ← Complex.ofReal_tsum, tsum_mul_left]

theorem short_sum : ArtinGalois.A9.ShortSum := by
  intro ϑ C r hϑ hϑ1 hC
  set K₁ := Real.exp 1 / (2 * Real.sqrt Real.pi)
  set c₁ := Real.exp 1 * (2 : ℝ) ^ C * Real.exp (2 * C ^ 2) / ϑ ^ r * Real.sqrt (8 * Real.pi)
  set c₂ := 8 * Real.exp 1 * (2 : ℝ) ^ r
  refine ⟨K₁ * (c₁ + c₂), ?_⟩
  intro d G κ Q T x hd hT hx hG hH hQ hκ
  have hT0 : 0 < T := by linarith
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  set L := Real.log x
  have hL : 2 / ϑ ≤ L := (Real.le_log_iff_exp_le hx0).2 hx
  have hL2 : 2 ≤ L := le_trans ((le_div_iff₀ hϑ).2 (by nlinarith)) hL
  set ρ := 1 / (2 * L)
  have hρ : 0 < ρ := by positivity
  have hρ4 : ρ ≤ 1 / 4 := by
    simp only [ρ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hρϑ : ρ < ϑ := by
    simp only [ρ]; rw [div_lt_iff₀ (by positivity)]
    rw [div_le_iff₀ hϑ] at hL
    nlinarith
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans (hκ 0 (by rw [norm_zero]; positivity))
  have hQ0 : 0 ≤ Q := by
    have := (norm_nonneg _).trans (hQ 0 (by simp [hϑ.le]))
    simpa using this
  set F : ℂ → ℂ := fun z => ker T x z * (G z / z ^ r)
  obtain ⟨hs, he⟩ := window_sum d hd (fun z => G z / z ^ r) (x := x) (b := ρ) hT0
    fun z hz => hH z (by rw [hz]; exact hρ)
  set E := fun t : ℝ => Real.exp (-(1 / (8 * T ^ 2)) * t ^ 2)
  set M₁ := Real.exp 1 * Q * ((2 : ℝ) ^ C * Real.exp (2 * C ^ 2)) * T ^ C
  have hpow : ∀ t : ℝ, (2 + |t|) ^ C * Real.exp (-t ^ 2 / (4 * T ^ 2)) ≤ (2 : ℝ) ^ C * Real.exp (2 * C ^ 2) * T ^ C * E t := by
    intro t
    have h1 : (2 + |t|) ^ C ≤ (2 * T * Real.exp (|t| / T)) ^ C := by
      refine Real.rpow_le_rpow (by positivity) ?_ hC
      have := Real.add_one_le_exp (|t| / T)
      have : 2 * T * (|t| / T + 1) ≤ 2 * T * Real.exp (|t| / T) := by gcongr
      have e : 2 * T * (|t| / T + 1) = 2 * |t| + 2 * T := by field_simp
      linarith [abs_nonneg t]
    refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (by norm_num) hT0.le, ← Real.exp_mul]
    simp only [E, mul_assoc]
    rw [← Real.exp_add, mul_left_comm (Real.exp _) (T ^ C), ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (by positivity)
    have := sq_nonneg (|t| / T - 4 * C)
    have e : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    rw [e]
    field_simp at this ⊢
    nlinarith
  have hline : ∀ (z : ℂ) (δ : ℝ), -ϑ ≤ z.re → z.re ≤ ρ → 0 < δ → δ ≤ ‖z‖ →
      ‖F z‖ ≤ M₁ * Real.exp (z.re * L) / δ ^ r * E z.im := by
    intro z δ h1 h2 h3 h4
    simp only [F, norm_mul, norm_div, norm_pow, ker_norm]
    have g1 : ‖G z‖ / ‖z‖ ^ r ≤ Q * (2 + |z.im|) ^ C / δ ^ r := by
      refine div_le_div₀ (by positivity) ((hQ z h1).trans ?_) (by positivity) (by gcongr)
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hC) hQ0
      have := Complex.norm_le_abs_re_add_abs_im z
      have : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
    have g2 : Real.exp ((z.re ^ 2 - z.im ^ 2) / (4 * T ^ 2) + z.re * L) ≤
        Real.exp 1 * Real.exp (z.re * L) * Real.exp (-z.im ^ 2 / (4 * T ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, sub_div, neg_div]
      have : z.re ^ 2 / (4 * T ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    refine (mul_le_mul g2 g1 (by positivity) (by positivity)).trans ?_
    calc _ = Real.exp 1 * Real.exp (z.re * L) * Q / δ ^ r * ((2 + |z.im|) ^ C * Real.exp (-z.im ^ 2 / (4 * T ^ 2))) := by ring
      _ ≤ Real.exp 1 * Real.exp (z.re * L) * Q / δ ^ r * ((2 : ℝ) ^ C * Real.exp (2 * C ^ 2) * T ^ C * E z.im) :=
          mul_le_mul_of_nonneg_left (hpow _) (by positivity)
      _ = _ := by simp only [M₁]; ring
  have hE : Integrable E := integrable_exp_neg_mul_sq (by positivity)
  have hE0 : Tendsto E (cocompact ℝ) (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    refine Filter.Tendsto.const_mul_atTop_of_neg (by simp; positivity) ?_
    have := (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))
    simpa [Function.comp_def] using this
  have hd' : DifferentiableOn ℂ F {z | -ϑ ≤ z.re ∧ z ≠ 0} := by
    intro z hz
    exact ((by unfold ker; fun_prop : DifferentiableAt ℂ (ker T x) z).mul
      ((hG z hz.1).differentiableAt.div (differentiableAt_id.pow r) (pow_ne_zero _ hz.2))).differentiableWithinAt
  have hM : ∀ z : ℂ, |z.re| ≤ ρ → |z.im| ≤ ρ → (|z.re| = ρ ∨ |z.im| = ρ) →
      ‖F z‖ ≤ Real.exp 1 * κ * (2 : ℝ) ^ r * L ^ r := by
    intro z h1 h2 h3
    have hz : ρ ≤ ‖z‖ := by
      rcases h3 with h | h
      · exact h ▸ Complex.abs_re_le_norm z
      · exact h ▸ Complex.abs_im_le_norm z
    have hz' : ‖z‖ ≤ 1 / L := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have : 1 / L = 2 * ρ := by simp only [ρ]; field_simp
      linarith
    simp only [F, norm_mul, norm_div, norm_pow, ker_norm]
    have g1 : ‖G z‖ / ‖z‖ ^ r ≤ κ / ρ ^ r := div_le_div₀ hκ0 (hκ z hz') (by positivity) (by gcongr)
    have g2 : Real.exp ((z.re ^ 2 - z.im ^ 2) / (4 * T ^ 2) + z.re * L) ≤ Real.exp 1 := by
      rw [Real.exp_le_exp]
      have a1 : z.re * L ≤ ρ * L := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1) (by linarith)
      have a2 : ρ * L = 1 / 2 := by simp only [ρ]; field_simp
      have a3 : (z.re ^ 2 - z.im ^ 2) / (4 * T ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [sq_abs z.re, abs_nonneg z.re]
      linarith
    refine (mul_le_mul g2 g1 (by positivity) (by positivity)).trans (le_of_eq ?_)
    simp only [ρ]
    rw [div_pow, one_pow, mul_pow]
    field_simp
  set w : ℝ → ℝ := fun t => M₁ * Real.exp (-ϑ * L) / ϑ ^ r * E t
  set Mr := M₁ * Real.exp (ρ * L) / (min ρ 1) ^ r + M₁ * Real.exp (-ϑ * L) / ϑ ^ r
  have hIr : ‖∫ t : ℝ, F (ρ + t * I)‖ ≤ (∫ t : ℝ, w t) + 8 * ρ * (Real.exp 1 * κ * (2 : ℝ) ^ r * L ^ r) := by
    refine shift_sq' (a := -ϑ) (w := fun t => Mr * E t) (by linarith) hρ hd' ?_ (hE.const_mul _)
      (by simpa using hE0.const_mul Mr) hM (v := w) (hE.const_mul _) fun t => ?_
    · intro z h1 h2 h3
      have hδ : min (min ρ 1) ϑ ≤ ‖z‖ := by
        rcases h3 with h | h | h
        · exact (min_le_right _ _).trans (by have := Complex.abs_re_le_norm z; rw [h, abs_neg, abs_of_pos hϑ] at this; exact this)
        · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (h ▸ Complex.re_le_norm z)
        · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (h.trans (Complex.abs_im_le_norm z))
      have hM₁ : 0 ≤ M₁ := by positivity
      refine (hline z _ h1 h2 (lt_min (lt_min hρ one_pos) hϑ) hδ).trans
        (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have : min (min ρ 1) ϑ = min ρ 1 := min_eq_left ((min_le_left _ _).trans hρϑ.le)
      rw [this]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      gcongr
    · have := hline ((-ϑ : ℝ) + t * I) ϑ (by simp) (by simp; linarith) hϑ
        (by have := Complex.abs_re_le_norm ((-ϑ : ℝ) + t * I); simpa [abs_of_pos hϑ] using this)
      simpa [w] using this
  have hw : ∫ t : ℝ, w t = M₁ * Real.exp (-ϑ * L) / ϑ ^ r * (Real.sqrt (8 * Real.pi) * T) := by
    rw [integral_const_mul, integral_gaussian]
    congr 1
    rw [show Real.pi / (1 / (8 * T ^ 2)) = 8 * Real.pi * T ^ 2 by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
  set Sw := ∑' m : ℕ+, d m * Real.exp (-(T * (L - Real.log (m : ℕ))) ^ 2)
  have hS0 : 0 ≤ Sw := tsum_nonneg fun m => mul_nonneg (hd m) (Real.exp_pos _).le
  have hSw : 2 * Real.sqrt Real.pi * T * Sw ≤ c₁ * (Q * T ^ (C + 1) * x ^ (-ϑ)) + c₂ * (κ * L ^ r) := by
    calc _ = ‖((2 * Real.sqrt Real.pi * T * Sw : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ (∫ t : ℝ, w t) + 8 * ρ * (Real.exp 1 * κ * (2 : ℝ) ^ r * L ^ r) := by rw [he]; exact hIr
      _ ≤ _ := by
          rw [hw, Real.rpow_add hT0, Real.rpow_one, Real.rpow_def_of_pos hx0]
          refine add_le_add (le_of_eq ?_) ?_
          · simp only [M₁, c₁, L]; rw [mul_comm (Real.log x)]; ring
          · calc 8 * ρ * (Real.exp 1 * κ * (2 : ℝ) ^ r * L ^ r) ≤ 8 * 1 * (Real.exp 1 * κ * (2 : ℝ) ^ r * L ^ r) := by
                  gcongr; linarith
              _ = _ := by simp only [c₂]; ring
  have hl : ∀ m : ℕ+, (if x < (m : ℕ) ∧ ((m : ℕ) : ℝ) ≤ x + x / T then d m else 0) ≤
      Real.exp 1 * (d m * Real.exp (-(T * (L - Real.log (m : ℕ))) ^ 2)) := by
    intro m
    split_ifs with h
    · rw [mul_left_comm, ← Real.exp_add]
      refine le_mul_of_one_le_right (hd m) (Real.one_le_exp ?_)
      have hm0 : (0 : ℝ) < (m : ℕ) := hx0.trans h.1
      have a1 : 0 ≤ Real.log (m : ℕ) - L := by
        have := Real.log_le_log hx0 h.1.le; linarith
      have a2 : Real.log (m : ℕ) - L ≤ 1 / T := by
        rw [← Real.log_div hm0.ne' hx0.ne']
        refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
        rw [sub_le_iff_le_add, div_le_iff₀ hx0]
        refine h.2.trans (le_of_eq ?_); field_simp; ring
      have a3 : T * (Real.log (m : ℕ) - L) ≤ 1 := by
        calc _ ≤ T * (1 / T) := mul_le_mul_of_nonneg_left a2 hT0.le
          _ = 1 := by field_simp
      nlinarith [mul_nonneg hT0.le a1]
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hd m) (Real.exp_pos _).le)
  calc _ ≤ ∑' m : ℕ+, Real.exp 1 * (d m * Real.exp (-(T * (L - Real.log (m : ℕ))) ^ 2)) :=
        Summable.tsum_le_tsum hl ((hs.mul_left _).of_nonneg_of_le (fun m => by split_ifs; exacts [hd m, le_rfl]) hl)
          (hs.mul_left _)
    _ = K₁ * (2 * Real.sqrt Real.pi * T * Sw) / T := by
        rw [tsum_mul_left]; simp only [K₁, Sw]; field_simp
    _ ≤ K₁ * (c₁ * (Q * T ^ (C + 1) * x ^ (-ϑ)) + c₂ * (κ * L ^ r)) / T := by gcongr
    _ ≤ _ := by
        have k1 : 0 ≤ K₁ := by positivity
        have k2 : 0 ≤ c₁ := by positivity
        have k3 : 0 ≤ c₂ := by positivity
        have a : 0 ≤ Q * T ^ (C + 1) * x ^ (-ϑ) := by positivity
        have b : 0 ≤ κ * L ^ r := by positivity
        have a' : Q * T ^ (C + 1) * x ^ (-ϑ) / T ≤ Q * T ^ (C + 1) * x ^ (-ϑ) := div_le_self a hT
        have b' : 0 ≤ κ * L ^ r / T := by positivity
        have : K₁ * (c₁ * (Q * T ^ (C + 1) * x ^ (-ϑ)) + c₂ * (κ * L ^ r)) / T =
            K₁ * c₁ * (Q * T ^ (C + 1) * x ^ (-ϑ) / T) + K₁ * c₂ * (κ * L ^ r / T) := by ring
        rw [this]
        nlinarith [mul_le_mul_of_nonneg_left a' (mul_nonneg k1 k2), mul_nonneg (mul_nonneg k1 k3) a,
          mul_nonneg (mul_nonneg k1 k2) b']

end ArtinGaloisProofs.GallagherWindowSum
