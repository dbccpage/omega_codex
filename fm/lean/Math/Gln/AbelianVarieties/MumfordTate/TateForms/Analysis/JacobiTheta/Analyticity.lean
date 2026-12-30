import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.JacobiTheta.HeatEquation

open Complex
open scoped Real
noncomputable section
namespace MumfordTateTateForms.LG
variable {a u v τ : ℂ} {k : ℕ}

theorem hasSum_complex_exp_series (z : ℂ) : HasSum (fun m : ℕ => z ^ m / (m.factorial : ℂ)) (exp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z

theorem hasSum_real_exp_series (x : ℝ) : HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

theorem analyticAt_tsum_mul_exp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℤ → ℂ) (L : ℤ → E →L[ℂ] ℂ) {r : ℝ} (hr : 0 < r)
    (h : Summable fun n => ‖c n‖ * Real.exp (‖L n‖ * r)) : AnalyticAt ℂ (fun x => ∑' n, c n * exp (L n x)) 0 := by
  classical
  let q : ∀ n : ℤ, ∀ m : ℕ, ContinuousMultilinearMap ℂ (fun _ : Fin m => E) ℂ :=
    fun n m => (ContinuousMultilinearMap.mkPiAlgebraFin ℂ m ℂ).compContinuousLinearMap (fun _ => L n)
  have hq_apply : ∀ n m (y : E), q n m (fun _ => y) = (L n y) ^ m := by
    intro n m y; simp [q, ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]
  have hq_norm : ∀ n m, ‖q n m‖ ≤ ‖L n‖ ^ m := by
    intro n m
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ 1 * ‖L n‖ ^ m := by
          gcongr
          exact (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le).trans (by simp)
      _ = _ := one_mul _
  have hb : ∀ n (m : ℕ), ‖c n‖ * ‖L n‖ ^ m / m.factorial * r ^ m ≤ ‖c n‖ * Real.exp (‖L n‖ * r) := by
    intro n m
    have := Real.pow_div_factorial_le_exp (x := ‖L n‖ * r) (mul_nonneg (norm_nonneg (L n)) hr.le) m
    calc ‖c n‖ * ‖L n‖ ^ m / m.factorial * r ^ m = ‖c n‖ * ((‖L n‖ * r) ^ m / m.factorial) := by ring
      _ ≤ _ := by gcongr
  have hsm : ∀ m : ℕ, Summable fun n => ‖c n‖ * ‖L n‖ ^ m / m.factorial := by
    intro m
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.div_const (r ^ m))
    rw [le_div_iff₀ (by positivity)]; exact hb n m
  have hbd : ∀ m n, ‖(c n / m.factorial) • q n m‖ ≤ ‖c n‖ * ‖L n‖ ^ m / m.factorial := by
    intro m n
    rw [norm_smul, norm_div, Complex.norm_natCast]
    calc ‖c n‖ / m.factorial * ‖q n m‖ ≤ ‖c n‖ / m.factorial * ‖L n‖ ^ m := by gcongr; exact hq_norm n m
      _ = _ := by ring
  have hps : ∀ m, Summable fun n => (c n / m.factorial) • q n m := fun m =>
    (hsm m).of_norm_bounded (hbd m)
  let R : NNReal := ⟨r, hr.le⟩
  have hRr : (R : ℝ) = r := rfl
  let p : FormalMultilinearSeries ℂ E ℂ := fun m => ∑' n, (c n / m.factorial) • q n m
  have hC : ∀ m : ℕ, ‖p m‖ * (R : ℝ) ^ m ≤ ∑' n, ‖c n‖ * Real.exp (‖L n‖ * r) := by
    intro m
    rw [hRr]
    have h1 : ‖p m‖ ≤ ∑' n, ‖c n‖ * ‖L n‖ ^ m / m.factorial :=
      tsum_of_norm_bounded (hsm m).hasSum (hbd m)
    calc ‖p m‖ * r ^ m ≤ (∑' n, ‖c n‖ * ‖L n‖ ^ m / m.factorial) * r ^ m := by gcongr
      _ = ∑' n, ‖c n‖ * ‖L n‖ ^ m / m.factorial * r ^ m := tsum_mul_right.symm
      _ ≤ _ := Summable.tsum_le_tsum (fun n => hb n m) ((hsm m).mul_right _) h
  refine ⟨p, (R : ENNReal), ⟨p.le_radius_of_bound _ hC, ENNReal.coe_pos.2 hr, fun {y} hy => ?_⟩⟩
  rw [mem_eball_zero_iff] at hy
  have hy' : ‖y‖ < r := by
    have := ENNReal.coe_lt_coe.1 hy
    exact this
  let g : ℤ × ℕ → ℂ := fun s => c s.1 / s.2.factorial * (L s.1 y) ^ s.2
  have hgn : ∀ s, ‖g s‖ ≤ ‖c s.1‖ * (‖L s.1‖ * r) ^ s.2 / s.2.factorial := by
    rintro ⟨n, m⟩
    simp only [g, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have : ‖L n y‖ ≤ ‖L n‖ * r := ((L n).le_opNorm y).trans (by gcongr)
    calc ‖c n‖ / m.factorial * ‖L n y‖ ^ m ≤ ‖c n‖ / m.factorial * (‖L n‖ * r) ^ m := by gcongr
      _ = _ := by ring
  have hG : Summable fun s : ℤ × ℕ => ‖c s.1‖ * (‖L s.1‖ * r) ^ s.2 / s.2.factorial := by
    refine (summable_prod_of_nonneg (fun s => by simp only [Pi.zero_apply]; positivity)).2 ⟨fun n => ?_, ?_⟩
    · simp only [mul_div_assoc]; exact (hasSum_real_exp_series _).summable.mul_left _
    · convert h using 1; funext n; simp only [mul_div_assoc]; rw [tsum_mul_left, (hasSum_real_exp_series _).tsum_eq]
  have hgs : Summable g := hG.of_norm_bounded hgn
  have hfib1 : ∀ n, HasSum (fun m => g (n, m)) (c n * exp (L n y)) := by
    intro n
    have := (hasSum_complex_exp_series (L n y)).mul_left (c n)
    convert this using 1; funext m; simp only [g]; ring
  have hS := hgs.hasSum.prod_fiberwise hfib1
  have hgs' : Summable fun s : ℕ × ℤ => g s.swap := hgs.prod_symm
  have hfib2 : ∀ m, HasSum (fun n => g (n, m)) (p m fun _ => y) := by
    intro m
    have e : p m (fun _ => y) = ∑' n, g (n, m) := by
      simp only [p]
      rw [ContinuousMultilinearMap.tsum_eval (hps m)]
      refine tsum_congr fun n => ?_
      simp only [ContinuousMultilinearMap.smul_apply, hq_apply, smul_eq_mul, g]
    rw [e]; exact (hgs'.prod_factor m).hasSum
  have hT := hgs'.hasSum.prod_fiberwise hfib2
  have hg2 : HasSum g (∑' s : ℕ × ℤ, g s.swap) := (Equiv.prodComm ℕ ℤ).hasSum_iff.1 hgs'.hasSum
  have hS' := hg2.prod_fiberwise hfib1
  show HasSum _ (∑' n, c n * exp (L n (0 + y)))
  rw [zero_add, hS'.tsum_eq]; exact hT

theorem analyticAt_thetaDeriv (h : 0 < τ.im) : AnalyticAt ℂ (fun p : ℂ × ℂ => ThetaCharDeriv k a p.1 p.2) (u, τ) := by
  let L : ℤ → ℂ × ℂ →L[ℂ] ℂ := fun n => (2 * π * I * (n + a)) • ContinuousLinearMap.fst ℂ ℂ ℂ +
    (π * I * (n + a) ^ 2) • ContinuousLinearMap.snd ℂ ℂ ℂ
  let c : ℤ → ℂ := fun n => (2 * π * I * (n + a)) ^ k * jt a u τ n
  have hL_apply_eq_heck : ∀ n (x : ℂ × ℂ), L n x = 2 * π * I * (n + a) * x.1 + π * I * (n + a) ^ 2 * x.2 := by
    intro n x; simp [L]
  set r : ℝ := τ.im / 4 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hLn : ∀ n : ℤ, ‖L n‖ ≤ 2 * π * ‖(n : ℂ) + a‖ + π * ‖(n : ℂ) + a‖ ^ 2 := by
    intro n
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_smul_le _ _).trans ?_
      calc _ ≤ ‖2 * π * I * ((n : ℂ) + a)‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_fst_le ..
        _ = _ := by simp [abs_of_pos Real.pi_pos]
    · refine (norm_smul_le _ _).trans ?_
      calc _ ≤ ‖π * I * ((n : ℂ) + a) ^ 2‖ * 1 := by gcongr; exact ContinuousLinearMap.norm_snd_le ..
        _ = _ := by simp [abs_of_pos Real.pi_pos]
  set K : ℝ := π * r + 4 * π * r * a.im ^ 2 with hK
  have key : ∀ n : ℤ, ‖c n‖ * Real.exp (‖L n‖ * r) ≤
      Real.exp K * ‖(2 * π * I * (n + a)) ^ k * jt a u (τ - 2 * r * I) n‖ := by
    intro n
    have hjt : jt a u (τ - 2 * r * I) n = jt a u τ n * exp (((2 * π * r : ℝ) : ℂ) * ((n : ℂ) + a) ^ 2) := by
      simp only [jt]; rw [← exp_add]; congr 1; push_cast
      linear_combination (-2 * π * r * ((n : ℂ) + a) ^ 2) * I_sq
    have hz : ‖(n : ℂ) + a‖ ^ 2 = (((n : ℂ) + a) ^ 2).re + 2 * a.im ^ 2 := by
      have h1 := Complex.sq_norm_sub_sq_re ((n : ℂ) + a)
      have h2 : (((n : ℂ) + a) ^ 2).re = ((n : ℂ) + a).re ^ 2 - ((n : ℂ) + a).im ^ 2 := by
        simp [sq, Complex.mul_re]
      have h3 : ((n : ℂ) + a).im = a.im := by simp
      rw [h2, h3]; rw [h3] at h1; linarith
    have hx : ‖L n‖ * r ≤ K + 2 * π * r * (((n : ℂ) + a) ^ 2).re := by
      have e1 := mul_le_mul_of_nonneg_right (hLn n) hr0.le
      have e2 := mul_nonneg (mul_nonneg Real.pi_pos.le hr0.le) (sq_nonneg (‖(n : ℂ) + a‖ - 1))
      have e3 : π * r * ‖(n : ℂ) + a‖ ^ 2 = π * r * ((((n : ℂ) + a) ^ 2).re + 2 * a.im ^ 2) := by rw [hz]
      rw [hK]; nlinarith [e1, e2, e3]
    have hexp : Real.exp (‖L n‖ * r) ≤ Real.exp K * Real.exp (2 * π * r * (((n : ℂ) + a) ^ 2).re) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 hx
    have hn : ‖(2 * π * I * (n + a)) ^ k * jt a u (τ - 2 * r * I) n‖ =
        ‖(2 * π * I * ((n : ℂ) + a)) ^ k‖ * (‖jt a u τ n‖ * Real.exp (2 * π * r * (((n : ℂ) + a) ^ 2).re)) := by
      rw [hjt, norm_mul, norm_mul, Complex.norm_exp, Complex.re_ofReal_mul]
    rw [hn]
    calc ‖c n‖ * Real.exp (‖L n‖ * r) ≤ ‖c n‖ * (Real.exp K * Real.exp (2 * π * r * (((n : ℂ) + a) ^ 2).re)) := by
          gcongr
      _ = _ := by simp only [c, norm_mul]; ring
  have him : 0 < (τ - 2 * (r : ℂ) * I).im := by
    have : (τ - 2 * (r : ℂ) * I).im = τ.im - 2 * r := by simp
    rw [this, hr]; linarith
  have hsum : Summable fun n => ‖c n‖ * Real.exp (‖L n‖ * r) :=
    Summable.of_nonneg_of_le (fun n => by positivity) key
      ((summable_norm_thetaDeriv_term (a := a) (u := u) (k := k) him).mul_left (Real.exp K))
  have an := analyticAt_tsum_mul_exp c L hr0 hsum
  have hcomp : AnalyticAt ℂ (fun p : ℂ × ℂ => p - (u, τ)) (u, τ) := analyticAt_id.sub analyticAt_const
  have := an.comp_of_eq hcomp (by simp)
  convert this using 1
  funext p
  simp only [Function.comp_apply, ThetaCharDeriv]
  refine tsum_congr fun n => ?_
  simp only [c, hL_apply_eq_heck, jt, Prod.fst_sub, Prod.snd_sub]
  rw [mul_assoc _ (exp _) (exp _), ← exp_add]
  congr 2
  ring

end MumfordTateTateForms.LG
