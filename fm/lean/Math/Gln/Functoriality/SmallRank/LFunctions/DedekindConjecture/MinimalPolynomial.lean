import Mathlib
section
open Polynomial
noncomputable section
namespace DedekindConjecture
namespace deg1
section aff
variable {F : Type} [Field F]
def aff (P : F[X]) (a c : F) : F[X] := C (c ^ P.natDegree) * P.comp (C c⁻¹ * X + C (-(a * c⁻¹)))
theorem aff_natDegree (P : F[X]) (a : F) {c : F} (hc : c ≠ 0) : (aff P a c).natDegree = P.natDegree := by
  rw [aff, natDegree_C_mul (pow_ne_zero _ hc), natDegree_comp, natDegree_linear (inv_ne_zero hc), mul_one]
theorem aff_monic {P : F[X]} (hm : P.Monic) (a : F) {c : F} (hc : c ≠ 0) : (aff P a c).Monic := by
  have h1 : (C c⁻¹ * X + C (-(a * c⁻¹))).natDegree ≠ 0 := by
    rw [natDegree_linear (inv_ne_zero hc)]; exact one_ne_zero
  rw [Monic, aff, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp h1, hm.leadingCoeff,
    leadingCoeff_linear (inv_ne_zero hc), one_mul, ← mul_pow, mul_inv_cancel₀ hc, one_pow]
theorem aff_degree {P : F[X]} (hm : P.Monic) (a : F) {c : F} (hc : c ≠ 0) : (aff P a c).degree = P.degree := by
  rw [degree_eq_natDegree (aff_monic hm a hc).ne_zero, degree_eq_natDegree hm.ne_zero, aff_natDegree _ _ hc]
variable {K : Type} [Field K] [Algebra F K]
theorem aff_aeval (P : F[X]) (a : F) {c : F} (hc : c ≠ 0) {x : K} (hx : aeval x P = 0) :
    aeval (algebraMap F K a + algebraMap F K c * x) (aff P a c) = 0 := by
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have e : aeval (algebraMap F K a + algebraMap F K c * x) (C c⁻¹ * X + C (-(a * c⁻¹))) = x := by
    simp only [map_add, map_mul, aeval_C, aeval_X, map_neg, map_inv₀]
    field_simp
    ring
  rw [aff, map_mul, aeval_comp, e, hx, mul_zero]
theorem minpoly_aff {x : K} (hi : IsIntegral F x) (a : F) {c : F} (hc : c ≠ 0) :
    minpoly F (algebraMap F K a + algebraMap F K c * x) = aff (minpoly F x) a c := by
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  refine (minpoly.unique _ _ (aff_monic (minpoly.monic hi) a hc) (aff_aeval _ a hc (minpoly.aeval F x)) fun q hq h => ?_).symm
  rw [aff_degree (minpoly.monic hi) a hc]
  have h1 := aff_aeval q (-(a * c⁻¹)) (inv_ne_zero hc) h
  have e : algebraMap F K (-(a * c⁻¹)) + algebraMap F K c⁻¹ * (algebraMap F K a + algebraMap F K c * x) = x := by
    simp only [map_neg, map_mul, map_inv₀]
    field_simp
    ring
  rw [e] at h1
  have h2 := minpoly.min F x (aff_monic hq _ (inv_ne_zero hc)) h1
  rwa [aff_degree hq _ (inv_ne_zero hc)] at h2
end aff
section roots
variable {E : Type} [Field E]
theorem aff_prod (s : Multiset E) (a : E) {c : E} (hc : c ≠ 0) :
    aff (s.map fun z => X - C z).prod a c = (s.map fun z => X - C (a + c * z)).prod := by
  have hu : (C c : E[X]) * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  rw [aff, natDegree_multiset_prod_X_sub_C_eq_card]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comp, sub_comp, X_comp, C_comp]
    rw [← ih, pow_succ, C_mul]
    simp only [map_neg, map_mul, map_add, add_comp]
    linear_combination (C (c ^ s.card) * (((s.map fun z => X - C z).prod.comp (C c⁻¹ * X + -(C a * C c⁻¹))) * (X - C a))) * hu
theorem aff_map {F : Type} [Field F] (σ : F →+* E) (P : F[X]) (a c : F) :
    (aff P a c).map σ = aff (P.map σ) (σ a) (σ c) := by
  simp [aff, Polynomial.map_comp, natDegree_map]
theorem aff_splits {F : Type} [Field F] (σ : F →+* E) {P : F[X]} (hm : P.Monic) (hs : (P.map σ).Splits) (a : F) {c : F}
    (hc : c ≠ 0) : (aff P a c).map σ = ((P.map σ).roots.map fun z => X - C (σ a + σ c * z)).prod := by
  rw [aff_map, ← aff_prod _ _ ((_root_.map_ne_zero σ).2 hc), ← hs.eq_prod_roots_of_monic (hm.map σ)]
end roots
end deg1
end DedekindConjecture
end
end
section
open Complex Set MeasureTheory Filter Topology Asymptotics
noncomputable section
namespace DedekindConjecture
namespace fin

theorem ident {f h : ℂ → ℂ} (hf : DifferentiableOn ℂ f {s | 0 < s.re}) (hh : DifferentiableOn ℂ h {s | 0 < s.re})
    (e : ∀ s : ℂ, 1 < s.re → f s = h s) (s : ℂ) (hs : 0 < s.re) : f s = h s := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ {s : ℂ | 0 < s.re} := by simp
  have hev : f =ᶠ[𝓝 (2 : ℂ)] h := by
    have : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [this] with z hz using e z hz
  exact (hf.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (hh.analyticOnNhd ho) hc h2 hev hs

def gR (t : ℝ) : ℝ := if 1 < t then Int.fract t else 0
def g (t : ℝ) : ℂ := (gR t : ℂ)

theorem gR_nonneg (t : ℝ) : 0 ≤ gR t := by
  unfold gR; split_ifs
  · exact Int.fract_nonneg t
  · exact le_rfl

theorem gR_le_one (t : ℝ) : gR t ≤ 1 := by
  unfold gR; split_ifs
  · exact (Int.fract_lt_one t).le
  · exact zero_le_one

theorem measurable_gR : Measurable gR := Measurable.ite measurableSet_Ioi measurable_fract measurable_const

theorem g_norm (t : ℝ) : ‖g t‖ ≤ 1 := by
  simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gR_nonneg t)]
  exact gR_le_one t

theorem locallyIntegrableOn_Ioi_zero : LocallyIntegrableOn g (Ioi 0) := by
  have h : LocallyIntegrable g (volume : Measure ℝ) :=
    (locallyIntegrable_const (1 : ℝ)).mono
      (Complex.measurable_ofReal.comp measurable_gR).aestronglyMeasurable
      (ae_of_all _ fun t => by simpa using g_norm t)
  exact h.locallyIntegrableOn _

theorem g_top : g =O[atTop] (· ^ (-(0 : ℝ)) : ℝ → ℝ) := by
  refine IsBigO.of_bound 1 (Eventually.of_forall fun t => ?_)
  simpa using g_norm t

theorem g_bot (b : ℝ) : g =O[𝓝[>] 0] (· ^ (-b) : ℝ → ℝ) := by
  have : g =ᶠ[𝓝[>] 0] fun _ => (0 : ℂ) := by
    have h1 : Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [h1] with t ht
    have : ¬ 1 < t := not_lt.2 (le_of_lt ht)
    simp [g, gR, this]
  exact this.trans_isBigO (isBigO_zero _ _)

def M (s : ℂ) : ℂ := mellin g (-s)

theorem M_conv {s : ℂ} (h : 0 < s.re) : MellinConvergent g (-s) :=
  mellinConvergent_of_isBigO_rpow locallyIntegrableOn_Ioi_zero g_top (by simpa using h) (g_bot (-s.re - 1)) (by simp)

theorem M_diff {s : ℂ} (h : 0 < s.re) : DifferentiableAt ℂ M s := by
  have h1 : DifferentiableAt ℂ (mellin g) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow locallyIntegrableOn_Ioi_zero g_top (by simpa using h) (g_bot (-s.re - 1)) (by simp)
  exact h1.comp s differentiableAt_id.neg

theorem M_eq (s : ℂ) : M s = ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) • g t := by
  unfold M mellin
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1)) fun t ht => ?_
  have : ¬ 1 < t := fun h => ht.2 h
  simp [g, gR, this]

theorem zeta_eq {s : ℂ} (hs : 1 < s.re) : riemannZeta s = s * ((s - 1)⁻¹ - M s) := by
  have h0 : 0 < s.re := by linarith
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)
    simp
  have h1 := LSeries_eq_mul_integral' (1 : ℕ → ℂ) (r := 1) zero_le_one hs hO
  rw [LSeries_one_eq_riemannZeta hs] at h1
  rw [h1]
  congr 1
  have hA : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one
  have hB : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) • g t) (Ioi 1) :=
    (M_conv h0).mono_set (Ioi_subset_Ioi zero_le_one)
  have hI : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s) = (s - 1)⁻¹ := by
    rw [integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one]
    have : s - 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h
      simp at this; linarith
    have h2 : -s + 1 ≠ 0 := fun h => this (by linear_combination -h)
    simp only [Complex.ofReal_one, Complex.one_cpow]
    field_simp
    ring
  rw [M_eq, ← hI, ← integral_sub hA hB]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht1 : (1 : ℝ) < t := ht
  have ht0 : (0 : ℝ) < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hfl : (t : ℂ) - g t = (⌊t⌋₊ : ℂ) := by
    have : ((⌊t⌋₊ : ℝ)) = t - Int.fract t := by
      rw [Int.self_sub_fract, natCast_floor_eq_intCast_floor ht0.le]
    simp only [g, gR, if_pos ht1]
    rw [← Complex.ofReal_sub, ← this]; simp
  have hp : (t : ℂ) ^ (-s) = (t : ℂ) * (t : ℂ) ^ (-s - 1) := by
    rw [Complex.cpow_sub _ _ htc, Complex.cpow_one]; field_simp
  have hq : (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s - 1) := by congr 1; ring
  simp only [Pi.one_apply, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, smul_eq_mul, nsmul_eq_mul, mul_one]
  rw [hp, hq, ← hfl]; ring

theorem riemannZeta1_eq_sub_mellin {s : ℂ} (hs : 0 < s.re) : riemannZeta₁ s = s - s * (s - 1) * M s := by
  have ho : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ident (f := riemannZeta₁) (h := fun s => s - s * (s - 1) * M s)
    differentiable_riemannZeta₁.differentiableOn ?_ (fun z hz => ?_) s hs
  · intro z hz
    have := M_diff (s := z) hz
    exact (DifferentiableAt.sub differentiableAt_id
      (((differentiableAt_id).mul (differentiableAt_id.sub_const 1)).mul this)).differentiableWithinAt
  · have hz1 : z ≠ 1 := fun h => by simp [h] at hz
    have hz2 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    have e1 := riemannZeta_eq_inv_sub_mul hz1
    have e2 := zeta_eq hz
    have : riemannZeta₁ z = (z - 1) * riemannZeta z := by rw [e1]; field_simp
    rw [this, e2]; field_simp

theorem M_real (σ : ℝ) : ∃ m : ℝ, 0 ≤ m ∧ M σ = m := by
  refine ⟨∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) * gR t, setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (gR_nonneg t), ?_⟩
  unfold M mellin
  rw [← integral_complex_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht0 : (0 : ℝ) ≤ t := le_of_lt ht
  simp only [g, smul_eq_mul, Complex.ofReal_mul]
  rw [Complex.ofReal_cpow ht0]
  simp

theorem zeta_real_ne {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) : riemannZeta σ ≠ 0 := by
  intro hz
  obtain ⟨m, hm, hM⟩ := M_real σ
  have hne : (σ : ℂ) ≠ 1 := by exact_mod_cast h1.ne
  have e1 := riemannZeta_eq_inv_sub_mul hne
  have e2 := riemannZeta1_eq_sub_mellin (s := σ) (by simpa using h0)
  have h3 : riemannZeta₁ (σ : ℂ) = 0 := by
    rw [hz] at e1
    have hs : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hne
    exact (mul_eq_zero.1 e1.symm).resolve_left (inv_ne_zero hs)
  rw [h3, hM] at e2
  have e3 : σ - σ * (σ - 1) * m = 0 := by exact_mod_cast e2.symm
  have : 0 < σ + σ * (1 - σ) * m := by
    have := mul_nonneg (mul_nonneg h0.le (sub_nonneg.2 h1.le)) hm
    linarith
  nlinarith

end fin
end DedekindConjecture
end
end
