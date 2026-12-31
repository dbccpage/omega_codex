import Gln.ForMathlib.Analysis.Mellin.SmoothMean
import Gln.ForMathlib.LFunction.Artin.Holomorphy
later_mathlib

open Complex Filter Finset LSeries Mellin Topology
open scoped BigOperators

namespace NumberField

variable {q : ℝ} {Q : ℕ} {L : Type} [Field L] [NumberField L]

theorem artinPrimeError_mul_exp (χ : Gal(L/ℚ) → ℂ) (ρ : ℂ) (u : ℝ) :
    artinPrimeError L χ Q q u * exp (-(ρ * u)) =
      𝔼 σ, χ σ * exp ((1 / 2 - ρ) * u) * primeError
      (roughPart Q (frobeniusVonMangoldt L σ)) q u := by
  rw [artinPrimeError, expect_mul]
  congr! 1
  simp [sub_mul, exp_sub, exp_neg, inv_mul_eq_div, field]

variable (L) in
def HasOneSidedPrimeBound (Q : ℕ) (q : ℝ) : Prop :=
  ∃ C ≥ 0, ∀ σ : Gal(L/ℚ), ∀ u > 0, primeError (roughPart Q (frobeniusVonMangoldt L σ)) q u ≤ C * u

variable [IsGalois ℚ L]

theorem entireZeta_rat_eq (s : ℂ) (hs : 1 < s.re) :
    entireZeta ℚ s = (s - 1) ^ (1 : ℤ) * artinLSeries L (fun _ : Gal(L/ℚ) => 1) s := by
  rw [entireZeta_eq_sub_one_mul_dedekindZeta ℚ hs, artinLSeries_one ℚ L hs, zpow_one]

namespace HasOneSidedPrimeBound

variable (h : HasOneSidedPrimeBound L Q q) (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q)
include h hq hQ

open scoped ComplexOrder in
theorem hasTemperedLaplace_artinPrimeError (χ : Gal(L/ℚ) → ℂ) :
    HasTemperedLaplace (artinPrimeError L χ Q q) (1 / 2) := by
  let e (σ : Gal(L/ℚ)) := primeError (roughPart Q (frobeniusVonMangoldt L σ)) q
  let E := artinPrimeError L (fun _ : Gal(L/ℚ) => 1) Q q
  obtain ⟨C, hC, le : ∀ σ, ∀ u > 0, e σ u ≤ C * u⟩ := h
  have abs_le (u) (pos : u > 0) (σ) : |e σ u| ≤ 2 * C * u - e σ u :=
    abs_le'.2 ⟨by linarith [le σ u pos], by linarith [mul_nonneg hC pos.le]⟩
  let b (u : ℝ) := 𝔼 σ, ‖χ‖ * ((2 * C * u - e σ u) * Real.exp (u / 2))
  have norm_le (u : ℝ) (pos : u > 0) := calc ‖artinPrimeError L χ Q q u‖
    _ ≤ 𝔼 σ, ‖χ σ * (e σ u * exp (u / 2))‖ := RCLike.norm_expect_le (K := ℂ)
    _ ≤ b u := expect_le_expect fun σ _ => by
        grw [norm_mul, norm_mul, norm_le_pi_norm, norm_real, Real.norm_eq_abs, abs_le u pos]
        simp [norm_exp]
  have majorant (u : ℝ) (pos : u > 0) := calc (‖artinPrimeError L χ Q q u‖ : ℂ)
    _ ≤ b u := real_le_real.2 (norm_le u pos)
    _ = ‖χ‖ * (2 * C) * u * exp ((1 / 2 : ℝ) * u) + -‖χ‖ * E u := by
        simp [b, E, e, artinPrimeError, ← mul_expect, expect_sub_distrib, sub_mul, inv_mul_eq_div]
        ring
  let G := -autocorrelationTransform q * logDeriv (entireZeta ℚ)
  have zeta : HasLaplaceSingularPart E G :=
    hasLaplaceSingularPart_artinPrimeError (by simp) entireZeta_rat_eq hq hQ
  have entire (z) : AnalyticAt ℂ (entireZeta ℚ) z := (differentiable_entireZeta ℚ).analyticAt z
  have analytic : AnalyticOnNhd ℂ G (Metric.closedBall (1 / 2 + 1) 1) := fun z hz =>
    ((differentiable_autocorrelationTransform q).analyticAt z).neg.mul
      ((entire z).deriv.div (entire z) (entireZeta_rat_ne_zero_of_mem_closedBall hz))
  have measurable : Measurable (artinPrimeError L χ Q q) := by
    unfold artinPrimeError primeError Finset.expect
    fun_prop
  exact zeta.hasTemperedLaplace (by norm_num) (by simpa using analytic) measurable majorant

variable {χ : Gal(L/ℚ) → ℂ} {r n : ℤ} (mean : 𝔼 σ, χ σ = r) {f : ℂ → ℂ}
  (eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ r * artinLSeries L χ s)
  (hf : Meromorphic f) {ρ : ℂ} (order : meromorphicOrderAt f ρ = n)
include mean eq hf order

theorem isBigO_laplace_artinPrimeError_sub (hρ : 0 < ρ.re) :
    (fun s => laplace (artinPrimeError L χ Q q) s - -autocorrelationTransform q ρ * n / (s - ρ))
      =O[𝓝[{s | 1 / 2 < s.re} \ {ρ}] ρ] fun _ => (1 : ℝ) := by
  let K := -autocorrelationTransform q
  have analytic (z) : AnalyticAt ℂ K z :=
    (differentiable_autocorrelationTransform q).neg.analyticAt z
  have meromorphic : Meromorphic (K * logDeriv f) := fun z =>
    (analytic z).meromorphicAt.mul (hf z).logDeriv
  have residue : (fun s => (K * logDeriv f) s - K ρ * n / (s - ρ)) =O[𝓝[≠] ρ] fun _ => (1 : ℝ) :=
    isBigO_mul_logDeriv_sub_div (analytic ρ) (hf ρ) order
  refine .triangle ?_ (residue.mono (nhdsWithin_mono ρ (Set.sdiff_subset_compl ..)))
  exact (hasLaplaceSingularPart_artinPrimeError mean eq hq hQ).isBigO_laplace_sub (by norm_num)
    (h.hasTemperedLaplace_artinPrimeError hq hQ χ) meromorphic hρ

theorem autocorrelationTransform_eq_zero (hρ : 1 / 2 < ρ.re) (ne : n ≠ 0) :
    autocorrelationTransform q ρ = 0 := by
  have regular : ContinuousAt (laplace (artinPrimeError L χ Q q)) ρ :=
    ((h.hasTemperedLaplace_artinPrimeError hq hQ χ).analyticOnNhd ρ hρ).continuousAt
  have punctured : 𝓝[{s | 1 / 2 < s.re} \ {ρ}] ρ = 𝓝[≠] ρ :=
    nhdsWithin_inter_of_mem (t := {ρ}ᶜ) (mem_nhdsWithin_of_mem_nhds ((isOpen_re_gt _).mem_nhds hρ))
  have zero : -autocorrelationTransform q ρ * n = 0 := regular.eq_zero_of_sub_div
    ((h.isBigO_laplace_artinPrimeError_sub hq hQ mean eq hf order (by linarith)).mono punctured.ge)
  simpa [ne] using zero

theorem hasSmoothMean (hρ : ρ.re = 1 / 2) : HasSmoothMean
    (fun u => artinPrimeError L χ Q q u * exp (-(ρ * u))) (-autocorrelationTransform q ρ * n) := by
  refine HasTemperedLaplace.hasSmoothMean ?_ ?_
  · simpa only [hρ] using h.hasTemperedLaplace_artinPrimeError hq hQ χ
  · simpa [hρ] using h.isBigO_laplace_artinPrimeError_sub hq hQ mean eq hf order (by linarith)

end HasOneSidedPrimeBound

theorem RiemannHypothesis.of_hasOneSidedPrimeBound {K : Type*} [Field K] [NumberField K]
    (i : K →+* L) {q : ℝ} {Q : ℕ} (hq : 1 < q) (hQ : (2 * q) ^ 2 ≤ Q)
    (bound : HasOneSidedPrimeBound L Q q) : RiemannHypothesis K := by
  suffices le : ∀ ρ, dedekindXi K ρ = 0 → ρ.re ≤ 1 / 2 from fun ρ zero => by
    linarith [le ρ zero, le (1 - ρ) ((dedekindXi_one_sub K ρ).trans zero), sub_re 1 ρ, one_re]
  intro ρ zero
  by_contra! lt
  rw [dedekindXi_eq_zero_iff (one_half_pos.trans lt)] at zero
  have lt_one : ρ.re < 1 := not_le.1 (entireZeta_ne_zero K · zero)
  classical
  let H := fixingSubgroup Gal(L/ℚ) (Set.range i)
  have mean : 𝔼 σ, H.inducedClassFun 1 σ = (1 : ℤ) := (H.expect_inducedClassFun 1).trans (by simp)
  have eq (s : ℂ) (hs : 1 < s.re) :
      entireZeta K s = (s - 1) ^ (1 : ℤ) * artinLSeries L (H.inducedClassFun 1) s := by
    rw [entireZeta_eq_sub_one_mul_dedekindZeta K hs,
      artinLSeries_inducedClassFun_fixingSubgroup i hs,
      zpow_one]
  have entire (z) : MeromorphicNFAt (entireZeta K) z :=
    ((differentiable_entireZeta K).analyticAt z).meromorphicNFAt
  have meromorphic : Meromorphic (entireZeta K) := fun z => (entire z).meromorphicAt
  obtain ⟨n, order⟩ := WithTop.ne_top_iff_exists.1 <|
    meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall.1
      ⟨1, by simp [(entire 1).meromorphicOrderAt_eq_zero_iff.2 (entireZeta_one_ne_zero K)]⟩ ρ
  have ne : n ≠ 0 := by simpa [← order, zero] using (entire ρ).meromorphicOrderAt_eq_zero_iff
  exact autocorrelationTransform_ne_zero hq ⟨by linarith, lt_one⟩
    (bound.autocorrelationTransform_eq_zero hq hQ mean eq meromorphic order.symm lt ne)

end NumberField
