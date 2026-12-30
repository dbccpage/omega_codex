import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.ProductOfLocalOperators
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FourierSupport

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal NNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r : ℕ}

namespace MatrixEulerProduct
open LocalHaarMeasure CuspClassStability
variable {v : Place E} {Ψ : Mv r v → ℂ} {c z s : ℂ} {α : Place E → Fin r → ℂ} {β : Multiset ℂ} {f : GA r E → ℂ}

theorem laurent (S : Finset ℤ) (a : ℤ → ℂ) (G : ℂ → ℂ) (hG : ContinuousAt G 0)
    (h : ∀ X : ℂ, X ≠ 0 → ‖X‖ ≤ 1 → G X = ∑ e ∈ S, X ^ e * a e) : G 0 = ∑ e ∈ S, 0 ^ e * a e := by
  have h1 : ∀ᶠ X in 𝓝 (0 : ℂ), ‖X‖ ≤ 1 := (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)).mono fun _ => le_of_lt
  have h2 : ∀ᶠ X in 𝓝 (0 : ℂ), ‖G X‖ < ‖G 0‖ + 1 := hG.norm.eventually_lt continuousAt_const (by simp)
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
  have h4 := FinitePlaceFourierBounds.neg_coeff S a (δ / 2) (‖G 0‖ + 1) (by positivity) fun X hX hX' => by
    have := h3 (y := X) (by rw [dist_zero_right]; linarith)
    rw [← h X hX this.1]; exact this.2.le
  have e : ∀ X : ℂ, ∑ e ∈ S, X ^ e * a e = ∑ e ∈ S, X ^ e.toNat * a e := fun X => Finset.sum_congr rfl fun b hb => by
    rcases lt_or_ge b 0 with h0 | h0
    · simp [h4 b hb h0]
    · rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  rw [e]
  have hc : Continuous fun X : ℂ => ∑ e ∈ S, X ^ e.toNat * a e := by fun_prop
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] 0) (hG.tendsto.mono_left nhdsWithin_le_nhds)
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with X hX hX'
  rw [h X hX hX', e]

theorem ord_congr {x y : Loc v} (hx : x ≠ 0) (h : ‖x‖ = ‖y‖) : ordAt x = ordAt y := by
  have hy : y ≠ 0 := by rintro rfl; simp [hx] at h
  rw [FinitePlaceFourierBounds.norm_ord hx, FinitePlaceFourierBounds.norm_ord hy] at h
  exact neg_injective (zpow_right_injective₀ (pnorm_pos v) (one_lt_pnorm' v).ne' h)

theorem ord_unit {x : Loc v} (h : ‖x‖ = 1) : ordAt x = 0 := by
  rw [← ord_congr one_ne_zero (norm_one.trans h.symm)]; simp [ordAt]

theorem ord_nonneg {x : Loc v} (hx : x ≠ 0) (h : ‖x‖ ≤ 1) : 0 ≤ ordAt x := by
  rw [FinitePlaceFourierBounds.norm_ord hx, zpow_le_one_iff_right₀ (one_lt_pnorm' v)] at h
  omega

theorem lc_ord : IsLocallyConstant fun x : GL (Fin r) (Loc v) => ordAt x.1.det := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ (maximalCompact r v : Set (GL (Fin r) (Loc v))) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (Bounded.isOpen_maximalCompact.mem_nhds (by simp))
  filter_upwards [this] with y hy
  refine ord_congr (det_ne y) ?_
  conv_lhs => rw [← mul_inv_cancel_left x y, Units.val_mul, det_mul, norm_mul, (mem_K.1 hy).2, mul_one]

def localZetaIntegrand₂ (Ψ : Mv r v → ℂ) (c z : ℂ) (a : GL (Fin r) (Loc v)) : ℂ :=
  Ψ (of.symm a.1) * c ^ (ordAt a.1.det).toNat * power z (matrixAt v a : GA r E)

theorem continuous_kloc (hΨ : IsStep Ψ) : Continuous (localZetaIntegrand₂ Ψ c z) :=
  ((hΨ.constant.continuous.comp openEmb.continuous).mul (lc_ord.comp fun n => c ^ n.toNat).continuous).mul
    ((Grand.Edge.continuous_power z).comp continuous_matrixAt)

theorem norm_kloc_le (hc : ‖c‖ ≤ 1) (a) : ‖localZetaIntegrand₂ Ψ c z a‖ ≤ ‖localZetaIntegrand₂ Ψ 1 z a‖ := by
  simp only [localZetaIntegrand₂, norm_mul, norm_pow, norm_one]
  gcongr

theorem haar_Mv : (volume : Measure (Mv r v)).IsAddHaarMeasure :=
  haveI : (volume : Measure (Fin r → Loc v)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  Measure.pi.isAddHaarMeasure _

theorem integrable_kloc (hΨ : IsStep Ψ) (hc : ‖c‖ ≤ 1) (hz : r ≤ z.re) : Integrable (localZetaIntegrand₂ Ψ c z) (muAt r v) := by
  refine ⟨(continuous_kloc hΨ).aestronglyMeasurable, ?_⟩
  have := haar_Mv (r := r) (v := v)
  have hG : Integrable (fun x : Mv r v => ‖Ψ x‖ * ‖(of x).det‖ ^ (z.re - r)) :=
    (hΨ.constant.continuous.norm.mul (continuous_det_of.norm.rpow_const fun _ => .inr (by linarith))).integrable_of_hasCompactSupport
      hΨ.compact.norm.mul_right
  refine lt_of_le_of_lt (lintegral_mono fun a => ?_) ((le _).trans_lt (ENNReal.mul_lt_top (by simp) hG.2))
  have h0 : 0 < ‖a.1.det‖ := norm_pos_iff.2 (det_ne a)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow h0.le, ← ENNReal.ofReal_mul (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((norm_kloc_le hc a).trans (le_of_eq ?_))
  rw [localZetaIntegrand₂, one_pow, mul_one, norm_mul, Grand.Jacquet.power_eq, Grand.Jacquet.detNorm_matrixAt, Complex.norm_cpow_eq_rpow_re_of_pos h0,
    Real.norm_of_nonneg (by positivity), mul_assoc, Equiv.apply_symm_apply, ← Real.rpow_natCast, ← Real.rpow_add h0, sub_add_cancel]

theorem cpow_ord {x : Loc v} (hx : x ≠ 0) : ((‖x‖ : ℝ) : ℂ) ^ s = placeNormNegPow v s ^ ordAt x := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [placeNormNegPow, Complex.cpow_def_of_ne_zero (by exact_mod_cast h0.ne'), Complex.cpow_def_of_ne_zero (Grand.Jacquet.pnorm_ne_zero v),
    ← Complex.exp_int_mul, ← Complex.ofReal_log h0.le, FinitePlaceFourierBounds.norm_ord hx, Real.log_zpow, ← Complex.natCast_log]
  congr 1
  push_cast
  ring

theorem localZeta_eq_integral_localZetaIntegrand (h : c = 1 ∨ ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 1) (g : GA r E) : zl 1 Ψ (c * placeNormNegPow v s) f g =
    ∫ a, localZetaIntegrand₂ Ψ c (s + (r - 1) / 2) a * f (g * matrixAt v a) ∂muAt r v := by
  rw [zl, int]
  congr 1
  funext a
  have h0 : 0 < ‖a.1.det‖ := norm_pos_iff.2 (det_ne a)
  rw [zpow_one, localZetaIntegrand₂, Grand.Jacquet.power_eq, Grand.Jacquet.detNorm_matrixAt, Complex.cpow_add _ _ (by exact_mod_cast h0.ne'),
    cpow_ord (det_ne a), Complex.ofReal_cpow h0.le, mul_zpow]
  by_cases hΨ : Ψ (of.symm a.1) = 0
  · simp [hΨ]
  have : c ^ ordAt a.1.det = c ^ (ordAt a.1.det).toNat := by
    rcases h with rfl | h
    · simp
    · rw [← zpow_natCast, Int.toNat_of_nonneg (ord_nonneg (det_ne a) (norm_det_le _ (norm_iff.1 (h _ hΨ))))]
  rw [this]
  push_cast
  ring

theorem norm_placeNormNegPow_eq_rpow : ‖placeNormNegPow v s‖ = (pnorm v : ℝ) ^ (-s.re) := by
  rw [placeNormNegPow, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).le, Complex.neg_re]

theorem placeNormNegPow_ne_zero : placeNormNegPow v s ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_placeNormNegPow_eq_rpow]; exact (Real.rpow_pos_of_pos (pnorm_pos v) _).ne'

theorem X_le (hc : ‖c‖ ≤ 1) {m : ℕ} (hs : m ≤ s.re) : ‖c * placeNormNegPow v s‖ * (pnorm v : ℝ) ^ m ≤ 1 := by
  rw [norm_mul, norm_placeNormNegPow_eq_rpow, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (pnorm_pos v)]
  exact (mul_le_of_le_one_left (Real.rpow_pos_of_pos (pnorm_pos v) _).le hc).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (one_lt_pnorm' v).le (by linarith))

theorem pol_ne (hβ : ∀ z ∈ β, ‖z‖ ^ 2 < pnorm v) (hc : ‖c‖ ≤ 1) (hs : 1 ≤ s.re) : pol β (c * placeNormNegPow v s) ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 h
  have h1 := X_le (v := v) (s := s) hc (m := 1) (by simpa using hs)
  have h2 := congrArg norm (sub_eq_zero.1 e)
  rw [norm_one, norm_mul] at h2
  have h3 := hβ z hz
  have h4 : (1 : ℝ) < pnorm v := one_lt_pnorm' v
  have h5 : (pnorm v : ℝ) ≤ ‖z‖ := by
    calc (pnorm v : ℝ) = ‖z‖ * (‖c * placeNormNegPow v s‖ * (pnorm v : ℝ) ^ 1) := by rw [← mul_assoc, ← h2]; simp
      _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) h1
  nlinarith

theorem cont_pol (β : Multiset ℂ) : Continuous (pol β) := continuous_multiset_prod _ fun _ _ => by fun_prop

theorem re_le (hr : 1 ≤ r) (hs : r ≤ s.re) : r ≤ (s + (r - 1) / 2).re := by
  have : (1 : ℝ) ≤ r := by exact_mod_cast hr
  simp; linarith

theorem isY (hr : 1 ≤ r) (hΨ : IsStep Ψ) (hf : IsCusp f) {Y} (hY : IsLocalZetaExpansion β Ψ f Y) (hc : ‖c‖ ≤ 1) (h : c = 1 ∨ ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 1) (hs : r ≤ s.re) :
    pol β (c * placeNormNegPow v s) • zl 1 Ψ (c * placeNormNegPow v s) f = Y.sum fun e y => (c * placeNormNegPow v s) ^ e • y := by
  by_cases h0 : c = 0
  swap
  · exact hY _ (mul_ne_zero h0 placeNormNegPow_ne_zero) (X_le hc hs)
  subst h0
  have h' := h.resolve_left zero_ne_one
  funext g
  have hm : Measurable fun a => g * matrixAt v a := (continuous_const.mul continuous_matrixAt).measurable
  have e : ∀ X : ℂ, (Y.sum fun e y => (X * placeNormNegPow v s) ^ e • y) g = ∑ e ∈ Y.support, X ^ e * (placeNormNegPow v s ^ e * Y e g) := fun X => by
    simp [Finsupp.sum, mul_zpow, mul_assoc]
  rw [e]
  refine laurent _ _ (fun X => (pol β (X * placeNormNegPow v s) • zl 1 Ψ (X * placeNormNegPow v s) f) g) ?_ fun X hX hX' => by
    rw [hY _ (mul_ne_zero hX placeNormNegPow_ne_zero) (X_le hX' hs), e]
  simp only [Pi.smul_apply, smul_eq_mul, localZeta_eq_integral_localZetaIntegrand (.inr h')]
  refine ((cont_pol β).comp (continuous_id.mul continuous_const)).continuousAt.mul ?_
  have h1 : ∀ᶠ X in 𝓝 (0 : ℂ), ‖X‖ ≤ 1 := (continuous_norm.continuousAt.eventually_lt continuousAt_const (by simp)).mono fun _ => le_of_lt
  refine continuousAt_of_dominated (h1.mono fun X hX => (hf.integrable (integrable_kloc hΨ hX (re_le hr hs)) hm).1)
    (h1.mono fun X hX => Eventually.of_forall fun a => ?_) (hf.integrable (integrable_kloc hΨ norm_one.le (re_le hr hs)) hm).norm
    (Eventually.of_forall fun a => ?_)
  · rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_kloc_le hX a) (norm_nonneg _)
  · unfold localZetaIntegrand₂
    fun_prop

theorem sum_class (S : Finset ℤ) (a : ℤ → ℂ) (Y : ℤ → GA r E → ℂ) (h : ∀ e, InClass α (Y e)) : InClass α (∑ e ∈ S, a e • Y e) := by
  induction S using Finset.induction_on with
  | empty => exact (s_class.zero r α ∅).1
  | insert e S he ih => rw [Finset.sum_insert he]; exact lin _ (h e) ih

theorem local_step (hr : 1 ≤ r) {g} (hL : IsLocal v α β g) (hΨ : IsStep Ψ) (hf : InClass α f) (hc : ‖c‖ ≤ 1)
    (h : c = 1 ∨ ∀ x, Ψ x ≠ 0 → ‖x‖ ≤ 1) (hs : r ≤ s.re) : InClass α (yl β Ψ (c * placeNormNegPow v s) f) ∧
    (fun g => ∫ a, localZetaIntegrand₂ Ψ c (s + (r - 1) / 2) a * f (g * matrixAt v a) ∂muAt r v) = (pol β (c * placeNormNegPow v s))⁻¹ • yl β Ψ (c * placeNormNegPow v s) f := by
  obtain ⟨Y, hY, hY'⟩ := hL.poly Ψ f hΨ hf
  obtain ⟨⟨S, hS⟩, -⟩ := hf
  have h1 := isY hr hΨ hS.1 hY hc h hs
  have h2 := isY hr hΨ hS.1 (Classical.epsilon_spec ⟨Y, hY⟩) hc h hs
  have h3 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [yl, ← h2]
  refine ⟨h1 ▸ sum_class _ _ _ hY', ?_⟩
  rw [inv_smul_smul₀ (pol_ne hL.roots.2 hc (h3.trans hs))]
  exact funext fun g => (localZeta_eq_integral_localZetaIntegrand h g).symm

end MatrixEulerProduct
end GeneralLinearForms.Arcs
