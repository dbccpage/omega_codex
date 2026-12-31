import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Defs
open MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
namespace Appr
theorem pts {X : Type} {d : ℕ} (s : Vec d →ₗ[ℂ] (X → ℂ)) (hs : Function.Injective s) :
    ∃ (P : Finset X) (c : ℝ), 0 < c ∧ ∀ (w : Vec d) (b : ℝ), 0 ≤ b → (∀ p ∈ P, ‖s w p‖ ≤ b) → ‖w‖ ≤ c * b := by
  let L : ∀ P : Finset X, Vec d →ₗ[ℂ] (P → ℂ) := fun P =>
    (LinearMap.funLeft ℂ ℂ (Subtype.val : P → X)).comp s
  have hL : ∀ (P : Finset X) w (p : P), L P w p = s w p.1 := fun P w p => rfl
  obtain ⟨_, ⟨P, rfl⟩, hm⟩ := (wellFounded_lt (α := Submodule ℂ (Vec d))).has_min
    (Set.range fun P => LinearMap.ker (L P)) ⟨_, ⟨∅, rfl⟩⟩
  have hk : LinearMap.ker (L P) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    by_contra hne
    have h0 : s w ≠ 0 := fun h => hne (hs (by rw [h, map_zero]))
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    refine hm _ ⟨insert x P, rfl⟩ (lt_of_le_of_ne ?_ ?_)
    · intro v hv
      rw [LinearMap.mem_ker] at hv ⊢
      funext p
      have := congrFun hv ⟨p.1, Finset.mem_insert_of_mem p.2⟩
      simpa [hL] using this
    · intro he
      have he' : LinearMap.ker (L (insert x P)) = LinearMap.ker (L P) := he
      have hw' : w ∈ LinearMap.ker (L (insert x P)) := by rw [he']; exact hw
      rw [LinearMap.mem_ker] at hw'
      exact hx (by simpa [hL] using congrFun hw' ⟨x, Finset.mem_insert_self x P⟩)
  obtain ⟨c, hc, ha⟩ := LinearMap.exists_antilipschitzWith (L P) hk
  refine ⟨P, c, by exact_mod_cast hc, fun w b hb h => ?_⟩
  have h1 := ha.le_mul_dist w 0
  simp only [dist_zero_right, map_zero] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ c.2)
  exact (pi_norm_le_iff_of_nonneg hb).2 fun p => h p.1 p.2
def bv {d : ℕ} (i : Fin d) : Vec d := fun j => if i = j then 1 else 0
theorem diff_le {X : Type} {d : ℕ} (s : Vec d →ₗ[ℂ] (X → ℂ)) (w : Vec d) (x y : X) (ε : ℝ)
    (h : ∀ i, ‖s (bv i) x - s (bv i) y‖ ≤ ε) : ‖s w x - s w y‖ ≤ d * ε * ‖w‖ := by
  have e : ∀ z, s w z = ∑ i, w i * s (bv i) z := fun z => by
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ s w]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [e x, e y, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.univ, ‖w i * s (bv i) x - w i * s (bv i) y‖ ≤ ε * ‖w‖ := fun i _ => by
    rw [← mul_sub, norm_mul, mul_comm]
    exact mul_le_mul (h i) (norm_le_pi_norm w i) (norm_nonneg _) ((norm_nonneg _).trans (h i))
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp [mul_assoc]
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
theorem integral_convolution_eq_rightTranslate (μ : Measure H) [μ.IsMulLeftInvariant] (η φ : H → ℂ) (g : H) :
    ∫ y, η (y⁻¹ * g) * φ y ∂μ = ∫ z, η z⁻¹ * φ (g * z) ∂μ := by
  rw [← integral_mul_left_eq_self (fun y => η (y⁻¹ * g) * φ y) g]
  simp [mul_assoc]
theorem abs_main (μ : Measure H) [μ.IsMulLeftInvariant] {d : ℕ} (s : Vec d →ₗ[ℂ] (H → ℂ))
    (hs : Function.Injective s) (hc : ∀ w, Continuous (s w)) :
    ∃ V ∈ 𝓝 (1 : H), ∀ (η : H → ℂ) (A : Vec d →L[ℂ] Vec d), (∀ g, 0 ≤ (η g).re ∧ (η g).im = 0) →
      ∫ y, η y⁻¹ ∂μ = 1 → (∀ g, η g⁻¹ ≠ 0 → g ∈ V) →
      (∀ w g, ∫ y, η (y⁻¹ * g) * s w y ∂μ = s (A w) g) → Function.Bijective A := by
  obtain ⟨P, c, hc0, hP⟩ := pts s hs
  set ε : ℝ := 1 / (2 * c * (d + 1)) with hε
  have hd : (0 : ℝ) < d + 1 := by positivity
  have ε0 : 0 < ε := by positivity
  have hcε : c * (d * ε) ≤ 1 / 2 := by
    have : c * (d * ε) = (1 / 2) * (d / (d + 1)) := by rw [hε]; field_simp
    rw [this]
    have : (d : ℝ) / (d + 1) ≤ 1 := (div_le_one hd).2 (by linarith)
    linarith
  refine ⟨{z | ∀ p ∈ P, ∀ i, ‖s (bv i) (p * z) - s (bv i) p‖ < ε}, ?_, fun η A hη h1 hV hA => ?_⟩
  · refine (Filter.eventually_all_finset P).2 fun p _ => Filter.eventually_all.2 fun i => ?_
    have hct : Continuous fun z : H => ‖s (bv i) (p * z) - s (bv i) p‖ :=
      (((hc _).comp (continuous_const.mul continuous_id)).sub continuous_const).norm
    exact (hct.tendsto' 1 0 (by simp)).eventually_lt_const ε0
  have hu : Integrable (fun z => η z⁻¹) μ := by
    by_contra h
    rw [integral_undef h] at h1
    exact zero_ne_one h1
  have hn : ∀ z, ‖η z⁻¹‖ = (η z⁻¹).re := fun z => by
    have e : η z⁻¹ = ((η z⁻¹).re : ℂ) := Complex.ext (by simp) (by simp [(hη _).2])
    rw [e, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (hη _).1]
  have hI : ∫ z, ‖η z⁻¹‖ ∂μ = 1 := by
    simp_rw [hn]
    have := Complex.reCLM.integral_comp_comm hu
    simp only [Complex.reCLM_apply] at this
    rw [this, h1, Complex.one_re]
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun w hw => ?_
    have hb : ∀ p ∈ P, ‖s w p‖ ≤ d * ε * ‖w‖ := fun p hp => by
      have hz : ∫ z, η z⁻¹ * s w (p * z) ∂μ = 0 := by
        rw [← integral_convolution_eq_rightTranslate, hA, hw, map_zero]; rfl
      have hb' : ∀ z, ‖η z⁻¹ * (s w p - s w (p * z))‖ ≤ (d * ε * ‖w‖) * ‖η z⁻¹‖ := fun z => by
        by_cases h0 : η z⁻¹ = 0
        · simp [h0]
        · rw [norm_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [norm_sub_rev]
          exact diff_le s w _ _ ε fun i => (hV z h0 p hp i).le
      have hcz : Continuous fun z => s w (p * z) := (hc w).comp (continuous_const.mul continuous_id)
      have hi : Integrable (fun z => η z⁻¹ * (s w p - s w (p * z))) μ :=
        (hu.norm.const_mul (d * ε * ‖w‖)).mono' (hu.1.mul (continuous_const.sub hcz).aestronglyMeasurable)
          (Eventually.of_forall hb')
      have hi2 : Integrable (fun z => η z⁻¹ * s w (p * z)) μ := by
        have := (hu.mul_const (s w p)).sub hi
        refine this.congr (Eventually.of_forall fun z => ?_)
        simp only [Pi.sub_apply]; ring
      have e : s w p = ∫ z, η z⁻¹ * (s w p - s w (p * z)) ∂μ := by
        simp_rw [mul_sub]
        rw [integral_sub (hu.mul_const _) hi2, hz, integral_mul_const, h1]
        simp
      rw [e]
      refine (norm_integral_le_of_norm_le (hu.norm.const_mul (d * ε * ‖w‖)) (Eventually.of_forall hb')).trans ?_
      rw [integral_const_mul, hI, mul_one]
    have h2 := hP w _ (by positivity) hb
    have h3 : ‖w‖ ≤ (1 / 2) * ‖w‖ := h2.trans (by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcε (norm_nonneg _))
    have h4 : ‖w‖ = 0 := le_antisymm (by linarith [norm_nonneg w]) (norm_nonneg w)
    exact norm_eq_zero.1 h4
  have hi' : Function.Injective (A : Vec d →ₗ[ℂ] Vec d) := hinj
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hi'⟩
end Appr
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G)
theorem appr_main : Appr := by
  intro _ _ K _ _ n d s hs hc
  have : (muG K n).IsHaarMeasure := by unfold muG; infer_instance
  obtain ⟨V, hV, h⟩ := Appr.abs_main (muG K n) s hs hc
  exact ⟨V, hV, fun η A hk hb hA => h η A hb.1 hb.2.1 hb.2.2 fun w g => congrFun (hA w) g⟩
end IsobaricSumTheory
end
