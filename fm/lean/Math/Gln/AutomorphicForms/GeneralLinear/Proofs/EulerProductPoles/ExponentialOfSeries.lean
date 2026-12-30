import Gln.AutomorphicForms.GeneralLinear.Proofs.EulerProductPoles.LogarithmicDerivativeBound

open Complex Filter Topology RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductExponential
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

variable {k : Type} [Field k] [NumberField k]

theorem small_lt (hq : ∀ v : Pl k, 2 ≤ q v) {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} (hγ : Small S n γ)
    {v : Pl k} (hv : v ∉ S) {s : ℂ} (hs : 2 < s.re) : ∀ z ∈ γ v, ‖z * qs v s‖ < 1 := by
  intro z hz
  have hq0 : 0 < q v := by linarith [hq v]
  rw [norm_mul, qs, norm_ofReal_cpow_neg hq0]
  calc ‖z‖ * q v ^ (-s.re) ≤ q v * q v ^ (-s.re) :=
        mul_le_mul_of_nonneg_right ((hγ v hv).2 z hz) (Real.rpow_nonneg hq0.le _)
    _ = q v ^ (1 - s.re) := by rw [Real.rpow_sub hq0, Real.rpow_one, Real.rpow_neg hq0.le]; ring
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hq v]) (by linarith)

theorem T_summable (hq : ∀ v : Pl k, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v : Pl k => q v ^ (-s))
    {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} (hγ : Small S n γ) {s : ℂ} (hs : 2 < s.re) :
    Summable fun p : PlaceExponentPair k => T S γ p s :=
  Summable.of_norm_bounded (U_summable hq hsum n hs) (fun p => T_bound hq hγ p hs.le le_rfl)

theorem L_eq (hq : ∀ v : Pl k, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v : Pl k => q v ^ (-s))
    {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} {L : ℂ → ℂ} (hγ : Small S n γ)
    (hL : IsEuler S (fun v => eulerFactorPolynomial (γ v)) L) {s : ℂ} (hs : 2 < s.re) :
    L s = Complex.exp (∑' p : PlaceExponentPair k, T S γ p s) := by
  let g : Pl k → ℂ := fun v => if v ∈ S then 0 else -((γ v).map fun z => Complex.log (1 - z * qs v s)).sum
  have exists_place_above₆ : ∀ v, HasSum (fun j : ℕ+ => T S γ (v, j) s) (g v) := by
    intro v
    by_cases hv : v ∈ S
    · simp only [g, T, hv, if_true]; exact hasSum_zero
    · simp only [g, hv, if_false]
      convert locSum (γ v) (qs v s) (small_lt hq hγ hv hs) using 1
      funext j; simp only [T, hv, if_false, ps, one_mul, E_eq hq]
  have hG := (T_summable hq hsum hγ hs).hasSum.prod_fiberwise exists_place_above₆
  have hP := hasProd_cexp hG
  have hP2 := (Function.Injective.hasProd_iff (f := fun v => Complex.exp (g v))
    (g := (Subtype.val : {v // v ∉ S} → Pl k)) Subtype.val_injective ?_).2 hP
  · refine (hL s hs).unique ?_
    convert hP2 using 1
    funext v
    simp only [Function.comp, g, if_neg v.2]
    exact (locExp _ _ (small_lt hq hγ v.2 hs)).symm
  · intro x hx
    have hxS : x ∈ S := by
      by_contra h; exact hx ⟨⟨x, h⟩, rfl⟩
    simp [g, hxS]

theorem at_point (hq : ∀ v : Pl k, 2 ≤ q v) (hsum : ∀ s : ℝ, 1 < s → Summable fun v : Pl k => q v ^ (-s))
    {S : Finset (Pl k)} {n : ℕ} {γ : Sys k} {L : ℂ → ℂ} (hγ : Small S n γ)
    (hL : IsEuler S (fun v => eulerFactorPolynomial (γ v)) L) {s0 : ℂ} (hs0 : 2 < s0.re) :
    L s0 ≠ 0 ∧ AnalyticAt ℂ L s0 ∧
      HasSum (fun p => lw S (ps 1 γ) p * (Qp p : ℂ) ^ (-s0)) (-logDeriv L s0) := by
  set G : ℂ → ℂ := fun w => ∑' p : PlaceExponentPair k, T S γ p w with hGdef
  set σ0 : ℝ := (2 + s0.re) / 2 with hσdef
  have hσ0 : 2 < σ0 := by rw [hσdef]; linarith
  have hV : IsOpen {w : ℂ | σ0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs0V : s0 ∈ {w : ℂ | σ0 < w.re} := by show σ0 < s0.re; rw [hσdef]; linarith
  have hdiff : ∀ p : PlaceExponentPair k, DifferentiableOn ℂ (fun w => T S γ p w) {w : ℂ | σ0 < w.re} :=
    fun p w _ => (T_deriv hq S γ p w).differentiableAt.differentiableWithinAt
  have hbd : ∀ (p : PlaceExponentPair k) (w : ℂ), w ∈ {w : ℂ | σ0 < w.re} → ‖T S γ p w‖ ≤ U n σ0 p :=
    fun p w hw => T_bound hq hγ p hσ0.le (le_of_lt hw)
  have hGd : DifferentiableOn ℂ G {w : ℂ | σ0 < w.re} :=
    differentiableOn_tsum_of_summable_norm (U_summable hq hsum n hσ0) hdiff hV hbd
  have hder := hasSum_deriv_of_summable_norm (U_summable hq hsum n hσ0) hdiff hV hbd hs0V
  have heq : L =ᶠ[𝓝 s0] fun w => Complex.exp (G w) := by
    filter_upwards [hV.mem_nhds hs0V] with w hw
    have hw' : σ0 < w.re := hw
    exact L_eq hq hsum hγ hL (by linarith)
  have hGda : DifferentiableAt ℂ G s0 := hGd.differentiableAt (hV.mem_nhds hs0V)
  have hL0 : L s0 = Complex.exp (G s0) := heq.eq_of_nhds
  refine ⟨by rw [hL0]; exact Complex.exp_ne_zero _, ?_, ?_⟩
  · exact ((hGd.cexp).analyticAt (hV.mem_nhds hs0V)).congr heq.symm
  · have hld : logDeriv L s0 = deriv G s0 := by
      rw [logDeriv_apply, heq.deriv_eq, hGda.hasDerivAt.cexp.deriv, hL0,
        mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
    rw [hld]
    have h3 : (fun p : PlaceExponentPair k => lw S (ps 1 γ) p * (Qp p : ℂ) ^ (-s0)) =
        fun p => -deriv (fun w => T S γ p w) s0 := by
      funext p; rw [(T_deriv hq S γ p s0).deriv, neg_neg]
    rw [h3]
    exact hder.neg

end GeneralLinearForms.Proofs₂.EulerProductExponential
