import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.SeriesRationality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.RationalityComposition

theorem q_gt {k : Type} [Field k] [NumberField k] (v : Pl k) : 1 < q v := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  have : 1 < Ideal.absNorm v.asIdeal := by omega
  unfold q
  exact_mod_cast this

lemma an {f : ℂ → ℂ} (hf : Differentiable ℂ f) : AnalyticOnNhd ℂ f Set.univ :=
  (hf.differentiableOn).analyticOnNhd isOpen_univ

lemma dX {q : ℝ} (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) := by
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  exact (differentiable_id.neg).const_cpow (Or.inl this)

lemma dP {q : ℝ} (hq : 1 < q) (D : ℂ[X]) (ζ : ℂ) :
    Differentiable ℂ (fun s : ℂ => D.eval (ζ * (q : ℂ) ^ (-s))) :=
  D.differentiable.comp ((dX hq).const_mul ζ)

lemma differentiable_ofReal_cpow_of_one_lt₂ {q : ℝ} (hq : 1 < q) : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ s) := by
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  exact differentiable_id.const_cpow (Or.inl this)

lemma comp_ne {Q : ℂ[X]} (hQ : Q ≠ 0) {a : ℂ} (ha : a ≠ 0) : Q.comp (C a * X) ≠ 0 := by
  intro h
  apply hQ
  have : (Q.comp (C a * X)).comp (C a⁻¹ * X) = Q := by
    rw [comp_assoc]
    simp [← mul_assoc, ← C_mul, ha]
  rw [← this, h, zero_comp]

theorem main : St_rat → SeriesRationalityNearZero := by
  intro hrat k _ _ v S' a' e ζ Γ Γ' bR bL E₁ E₂ E₃ op j j' σ Pg Qg A B Z c b σ' K K' ρ f f' hEv hGJ hζ n1 n3 hρ df df' hff
  obtain ⟨dE1, dE2, dE3, dop, dj, dj', hop, C₁, C₂, C₃, C₄, C₅, C₆, hC1, hC2, hC3, hC4, hC5, hC6, hev⟩ := hEv
  obtain ⟨dZ, hZ, hc, hgj⟩ := hGJ
  have hq := q_gt v
  set Q₀ : ℝ := q v with hQ₀
  have hq0 : (0 : ℝ) < Q₀ := by linarith
  have hqc : (Q₀ : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hζ0 : ζ ≠ 0 := by
    intro h; rw [h, norm_zero] at hζ; exact zero_ne_one hζ
  set M := max σ σ' with hM
  set c₀ : ℝ := min (Real.logb Q₀ ρ - 1 / 2) (-M) with hc₀
  have hc1 : c₀ ≤ Real.logb Q₀ ρ - 1 / 2 := min_le_left _ _
  have hc2 : c₀ ≤ -M := min_le_right _ _
  have hρq : Q₀ ^ Real.logb Q₀ ρ = ρ := Real.rpow_logb hq0 hq.ne' hρ
  have nrm : ∀ s : ℂ, ‖(Q₀ : ℂ) ^ s‖ = Q₀ ^ s.re := fun s => Complex.norm_cpow_eq_rpow_re_of_pos hq0 s
  have lt_iff : ∀ a b : ℝ, Q₀ ^ a < Q₀ ^ b ↔ a < b := fun a b => Real.rpow_lt_rpow_left_iff hq
  set lam : ℂ := ζ⁻¹ * (Q₀ : ℂ) ^ (-(1 / 2) : ℂ) with hlam
  set lam' : ℂ := ζ * (Q₀ : ℂ) ^ ((1 / 2) : ℂ) with hlam'
  have hp0 : ∀ w : ℂ, (Q₀ : ℂ) ^ w ≠ 0 := fun w => by
    rw [Complex.cpow_def_of_ne_zero hqc]; exact exp_ne_zero _
  have hlam0 : lam ≠ 0 := mul_ne_zero (inv_ne_zero hζ0) (hp0 _)
  have hlam0' : lam' ≠ 0 := mul_ne_zero hζ0 (hp0 _)
  have nlam : ‖lam‖ = Q₀ ^ (-(1 / 2) : ℝ) := by
    rw [hlam, norm_mul, norm_inv, hζ, inv_one, one_mul, nrm]; congr 1; simp
  have nlam' : ‖lam'‖ = Q₀ ^ ((1 / 2) : ℝ) := by
    rw [hlam', norm_mul, hζ, one_mul, nrm]; congr 1; simp
  have sm : ∀ y : ℂ, ‖y‖ < Q₀ ^ c₀ → ‖lam * y‖ < ρ ∧ ‖lam' * y‖ < ρ := by
    intro y hy
    have h1 : Q₀ ^ ((1 / 2) : ℝ) * Q₀ ^ c₀ ≤ ρ := by
      rw [← Real.rpow_add hq0, ← hρq]
      exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    have h2 : Q₀ ^ (-(1 / 2) : ℝ) ≤ Q₀ ^ ((1 / 2) : ℝ) := Real.rpow_le_rpow_of_exponent_le hq.le (by norm_num)
    have p1 : (0 : ℝ) < Q₀ ^ ((1 / 2) : ℝ) := Real.rpow_pos_of_pos hq0 _
    have p2 : (0 : ℝ) < Q₀ ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hq0 _
    constructor
    · rw [norm_mul, nlam]
      calc Q₀ ^ (-(1 / 2) : ℝ) * ‖y‖ ≤ Q₀ ^ ((1 / 2) : ℝ) * ‖y‖ := by gcongr
        _ < Q₀ ^ ((1 / 2) : ℝ) * Q₀ ^ c₀ := by gcongr
        _ ≤ ρ := h1
    · rw [norm_mul, nlam']
      calc Q₀ ^ ((1 / 2) : ℝ) * ‖y‖ < Q₀ ^ ((1 / 2) : ℝ) * Q₀ ^ c₀ := by gcongr
        _ ≤ ρ := h1
  have left : ∀ s : ℂ, ‖(Q₀ : ℂ) ^ s‖ < Q₀ ^ c₀ → C₆ * E₁ s = C₄ * Γ (lam * (Q₀ : ℂ) ^ s) * E₃ s := by
    intro s hs
    rw [nrm, lt_iff] at hs
    have hre : M < (1 - s).re := by simp only [sub_re, one_re]; linarith
    obtain ⟨L, L', hL, hL', -, -⟩ := hgj (1 - s) (lt_of_le_of_lt (le_max_right _ _) hre)
    obtain ⟨-, -, -, e4, -, e6⟩ := hev (1 - s) (lt_of_le_of_lt (le_max_left _ _) hre) L L' hL hL'
    have hss : 1 - (1 - s) = s := by ring
    have hx : ζ⁻¹ * (Q₀ : ℂ) ^ (-((1 - s) - 1 / 2)) = lam * (Q₀ : ℂ) ^ s := by
      rw [hlam, mul_assoc, ← Complex.cpow_add _ _ hqc]; congr 2; ring
    rw [hss, hx] at e4
    rw [hss] at e6
    rw [e4, e6]; ring
  have right : ∀ s : ℂ, ‖(Q₀ : ℂ) ^ (-s)‖ < Q₀ ^ c₀ → C₁ * E₃ s = C₃ * Γ' (lam' * (Q₀ : ℂ) ^ (-s)) * E₁ s := by
    intro s hs
    rw [nrm, lt_iff] at hs
    have hre : M < s.re := by simp only [neg_re] at hs; linarith
    obtain ⟨L, L', hL, hL', -, -⟩ := hgj s (lt_of_le_of_lt (le_max_right _ _) hre)
    obtain ⟨e1, -, e3, -, -, -⟩ := hev s (lt_of_le_of_lt (le_max_left _ _) hre) L L' hL hL'
    have hx : ζ * (Q₀ : ℂ) ^ (-(s - 1 / 2)) = lam' * (Q₀ : ℂ) ^ (-s) := by
      rw [hlam', mul_assoc, ← Complex.cpow_add _ _ hqc]; congr 2; ring
    rw [hx] at e3
    rw [e1, e3]; ring
  have hr : (0 : ℝ) < Q₀ ^ c₀ := Real.rpow_pos_of_pos hq0 _
  have dfl : DifferentiableOn ℂ (fun y => f (lam * y)) (Metric.ball 0 (Q₀ ^ c₀)) :=
    df.comp ((differentiable_id.const_mul lam).differentiableOn) (fun y hy => by
      rw [mem_ball_zero_iff] at hy ⊢; exact (sm y hy).1)
  have dfl' : DifferentiableOn ℂ (fun y => f' (lam' * y)) (Metric.ball 0 (Q₀ ^ c₀)) :=
    df'.comp ((differentiable_id.const_mul lam').differentiableOn) (fun y hy => by
      rw [mem_ball_zero_iff] at hy ⊢; exact (sm y hy).2)
  have hR2 : QuotientLaurentOnBothSides Q₀ E₁ E₃ := by
    refine ⟨hq, dE1, dE3, n1, n3, fun y => C₄ / C₆ * (lam ^ K)⁻¹ * f (lam * y), fun y => C₃ / C₁ * (lam' ^ K')⁻¹ * f' (lam' * y), K, K', Q₀ ^ c₀, hr,
      dfl.const_mul _, dfl'.const_mul _, ?_, ?_⟩
    · intro s hs
      have h1 := left s hs
      have h2 := (hff _ (mul_ne_zero hlam0 (hp0 s)) (sm _ hs).1).1
      simp only
      rw [h2, mul_pow]
      have hk : (lam ^ K)⁻¹ * lam ^ K = 1 := inv_mul_cancel₀ (pow_ne_zero _ hlam0)
      have hE : E₁ s = C₆⁻¹ * (C₄ * Γ (lam * (Q₀ : ℂ) ^ s) * E₃ s) := by rw [← h1, ← mul_assoc, inv_mul_cancel₀ hC6, one_mul]
      rw [hE, div_eq_mul_inv]
      linear_combination (C₄ * C₆⁻¹ * ((Q₀ : ℂ) ^ s) ^ K * Γ (lam * (Q₀ : ℂ) ^ s) * E₃ s) * hk
    · intro s hs
      have h1 := right s hs
      have h2 := (hff _ (mul_ne_zero hlam0' (hp0 (-s))) (sm _ hs).2).2
      simp only
      rw [h2, mul_pow]
      have hk : (lam' ^ K')⁻¹ * lam' ^ K' = 1 := inv_mul_cancel₀ (pow_ne_zero _ hlam0')
      have hE : E₃ s = C₁⁻¹ * (C₃ * Γ' (lam' * (Q₀ : ℂ) ^ (-s)) * E₁ s) := by rw [← h1, ← mul_assoc, inv_mul_cancel₀ hC1, one_mul]
      rw [hE, div_eq_mul_inv]
      linear_combination (C₃ * C₁⁻¹ * ((Q₀ : ℂ) ^ (-s)) ^ K' * Γ' (lam' * (Q₀ : ℂ) ^ (-s)) * E₁ s) * hk
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := hrat Q₀ E₁ E₃ hR2
  have hH : IsOpen {s : ℂ | s.re < c₀} := isOpen_lt Complex.continuous_re continuous_const
  have inH : ∀ s : ℂ, s.re < c₀ → ‖(Q₀ : ℂ) ^ s‖ < Q₀ ^ c₀ := fun s hs => by rw [nrm, lt_iff]; exact hs
  have dg : DifferentiableOn ℂ (fun s : ℂ => C₄ * Q.eval ((Q₀ : ℂ) ^ (-s)) * f (lam * (Q₀ : ℂ) ^ s) - C₆ * P.eval ((Q₀ : ℂ) ^ (-s)) * (lam * (Q₀ : ℂ) ^ s) ^ K) {s : ℂ | s.re < c₀} := by
    have h1 : DifferentiableOn ℂ (fun s : ℂ => f (lam * (Q₀ : ℂ) ^ s)) {s : ℂ | s.re < c₀} :=
      dfl.comp (differentiable_ofReal_cpow_of_one_lt₂ hq).differentiableOn (fun s hs => by rw [mem_ball_zero_iff]; exact inH s hs)
    have hQd : Differentiable ℂ (fun s : ℂ => Q.eval ((Q₀ : ℂ) ^ (-s))) := Q.differentiable.comp (dX hq)
    have hPd : Differentiable ℂ (fun s : ℂ => P.eval ((Q₀ : ℂ) ^ (-s))) := P.differentiable.comp (dX hq)
    exact (((hQd.const_mul C₄).differentiableOn).mul h1).sub (((hPd.const_mul C₆).mul (((differentiable_ofReal_cpow_of_one_lt₂ hq).const_mul lam).pow K)).differentiableOn)
  have hg0 : ∀ s : ℂ, s.re < c₀ → C₄ * Q.eval ((Q₀ : ℂ) ^ (-s)) * f (lam * (Q₀ : ℂ) ^ s) - C₆ * P.eval ((Q₀ : ℂ) ^ (-s)) * (lam * (Q₀ : ℂ) ^ s) ^ K = 0 := by
    rcases (dg.analyticOnNhd hH).eq_zero_or_eq_zero_of_mul_eq_zero (dE3.differentiableOn.analyticOnNhd hH) (fun s hs => by
      have h1 := left s (inH s hs)
      have h2 := (hff _ (mul_ne_zero hlam0 (hp0 s)) (sm _ (inH s hs)).1).1
      have h3 := hPQ s
      rw [h2]
      linear_combination ((lam * (Q₀ : ℂ) ^ s) ^ K * Q.eval ((Q₀ : ℂ) ^ (-s))) * (-h1) + (C₆ * (lam * (Q₀ : ℂ) ^ s) ^ K) * h3) (convex_halfSpace_re_lt c₀).isPreconnected with h | h
    · exact h
    · exfalso
      apply n3
      refine (an dE3).eq_of_eventuallyEq (an (differentiable_const 0)) (z₀ := ((c₀ - 1 : ℝ) : ℂ)) ?_
      filter_upwards [hH.mem_nhds (show (((c₀ - 1 : ℝ) : ℂ)).re < c₀ by simp)] with s hs
      exact h s hs
  have hsq : ((√Q₀ : ℝ) : ℂ) = (Q₀ : ℂ) ^ ((1 / 2 : ℂ)) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hq0.le]; norm_num
  refine ⟨C C₆ * P.comp (C ζ⁻¹ * X), C C₄ * Q.comp (C ζ⁻¹ * X), Q₀ ^ (-(1 / 2) : ℝ) * Q₀ ^ c₀, mul_ne_zero (C_ne_zero.mpr hC6) (comp_ne hP (inv_ne_zero hζ0)),
    mul_ne_zero (C_ne_zero.mpr hC4) (comp_ne hQ (inv_ne_zero hζ0)), mul_pos (Real.rpow_pos_of_pos hq0 _) hr, ?_⟩
  intro x hx hxn
  have hlc : ((Real.log Q₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  set s : ℂ := Complex.log (x / lam) / (Real.log Q₀ : ℂ) with hs
  have hqs : (Q₀ : ℂ) ^ s = x / lam := by
    rw [Complex.cpow_def_of_ne_zero hqc, ← Complex.ofReal_log hq0.le, hs]
    have : ((Real.log Q₀ : ℝ) : ℂ) * (Complex.log (x / lam) / (Real.log Q₀ : ℂ)) = Complex.log (x / lam) := by field_simp
    rw [this, Complex.exp_log (div_ne_zero hx hlam0)]
  have hsre : s.re < c₀ := by
    rw [← lt_iff, ← nrm, hqs, norm_div, nlam, div_lt_iff₀ (Real.rpow_pos_of_pos hq0 _), mul_comm]
    exact hxn
  have hlx : lam * (Q₀ : ℂ) ^ s = x := by rw [hqs]; field_simp
  have hX : (Q₀ : ℂ) ^ (-s) = ζ⁻¹ * (x * ((√Q₀ : ℝ) : ℂ))⁻¹ := by
    rw [Complex.cpow_neg, hqs, hsq, hlam, Complex.cpow_neg]
    field_simp
  have h0 := hg0 s hsre
  rw [hlx, (hff x hx (by rw [← hlx]; exact (sm _ (inH s hsre)).1)).1, hX] at h0
  simp only [eval_mul, eval_C, eval_comp, eval_X]
  have hxK : x ^ K ≠ 0 := pow_ne_zero _ hx
  apply mul_left_cancel₀ hxK
  linear_combination h0

end GeneralLinearForms.Proofs₂.RationalityComposition
