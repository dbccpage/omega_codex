import Mathlib
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.InductionForPairs
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeBound
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalIntegrands
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.ComplexArchimedeanExponents
def Pd {Z : Type} [MeasurableSpace Z] (x η ρ : ℝ) (P : ℂ → ℂ) (Q : ℂ → Z → ℂ) (R : ℝ → Z → ℝ≥0∞) (h : Z → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → Z) (κ : Y → ℂ) (D H : Y → ℝ), SFinite ν ∧
    Measurable X ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ (∀ y, 0 < D y ∧ 1 ≤ H y ∧ h (X y) ≤ H y) ∧
    (∀ s : ℂ, x < s.re → s.re ≤ x + η → P s = ∫ y, κ y * (D y : ℂ) ^ s * Q s (X y) ∂ν) ∧
    ∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * R σ (X y) ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ)) ν
def ProductIntegralRepresentationLoss {ι Z : Type} [MeasurableSpace Z] (x η ρ : ℝ) (T : Finset ι) (P : ι → ℂ → ℂ) (Q : ι → ℂ → Z → ℂ) (R : ι → ℝ → Z → ℝ≥0∞)
    (h : ι → Z → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → ι → Z) (κ : Y → ℂ) (D H : Y → ℝ), SFinite ν ∧
    (∀ i, Measurable fun y => X y i) ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧
    (∀ y, 0 < D y ∧ 1 ≤ H y ∧ ∏ i ∈ T, h i (X y i) ≤ H y) ∧
    (∀ s : ℂ, x < s.re → s.re ≤ x + η → ∏ i ∈ T, P i s = ∫ y, κ y * (D y : ℂ) ^ s * ∏ i ∈ T, Q i s (X y i) ∂ν) ∧
    ∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * ∏ i ∈ T, R i σ (X y i) ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ)) ν
theorem productRepr_empty {ι Z : Type} [MeasurableSpace Z] (x η ρ : ℝ) (z : Z) (P : ι → ℂ → ℂ) (Q : ι → ℂ → Z → ℂ) (R : ι → ℝ → Z → ℝ≥0∞)
    (h : ι → Z → ℝ) : ProductIntegralRepresentationLoss x η ρ ∅ P Q R h := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun _ _ => z, fun _ => 1, fun _ => 1, fun _ => 1, inferInstance,
    fun _ => measurable_const, measurable_const, measurable_const, measurable_const, fun _ => by simp, fun s _ _ => by simp,
    fun σ σ' _ _ _ => ⟨by simp, ?_⟩⟩
  exact integrable_const _
theorem productIntegralRepresentationLoss_insert {ι Z : Type} [MeasurableSpace Z] [DecidableEq ι] {x η ρ : ℝ} {T : Finset ι} {i : ι} (hi : i ∉ T) {P : ι → ℂ → ℂ}
    {Q : ι → ℂ → Z → ℂ} {R : ι → ℝ → Z → ℝ≥0∞} {h : ι → Z → ℝ} (h1 : ∀ j z, 1 ≤ h j z) (hR : ∀ j σ, Measurable (R j σ))
    (A : ProductIntegralRepresentationLoss x η ρ T P Q R h) (B : Pd x η ρ (P i) (Q i) (R i) (h i)) : ProductIntegralRepresentationLoss x η ρ (insert i T) P Q R h := by
  obtain ⟨Y₁, m₁, ν₁, X₁, κ₁, D₁, H₁, sf₁, mX₁, mκ₁, mD₁, mH₁, p₁, a₁, b₁⟩ := A
  obtain ⟨Y₂, m₂, ν₂, X₂, κ₂, D₂, H₂, sf₂, mX₂, mκ₂, mD₂, mH₂, p₂, a₂, b₂⟩ := B
  have up : ∀ (y : Y₁) (y' : Y₂) (j) (_ : j ∈ T), Function.update (X₁ y) i (X₂ y') j = X₁ y j := fun y y' j hj =>
    Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  refine ⟨Y₁ × Y₂, Prod.instMeasurableSpace, ν₁.prod ν₂, fun p => Function.update (X₁ p.1) i (X₂ p.2), fun p => κ₁ p.1 * κ₂ p.2,
    fun p => D₁ p.1 * D₂ p.2, fun p => H₁ p.1 * H₂ p.2, inferInstance, fun j => ?_,
    (mκ₁.comp measurable_fst).mul (mκ₂.comp measurable_snd), (mD₁.comp measurable_fst).mul (mD₂.comp measurable_snd),
    (mH₁.comp measurable_fst).mul (mH₂.comp measurable_snd), fun p => ⟨?_, ?_, ?_⟩,
    fun s hs hs' => ?_, fun σ σ' hσ hσ' hd => ⟨?_, ?_⟩⟩
  · by_cases e : j = i
    · subst e; simp only [Function.update_self]; exact mX₂.comp measurable_snd
    · simp only [Function.update_of_ne e]; exact (mX₁ j).comp measurable_fst
  · exact mul_pos (p₁ p.1).1 (p₂ p.2).1
  · exact one_le_mul_of_one_le_of_one_le (p₁ p.1).2.1 (p₂ p.2).2.1
  · dsimp only
    rw [Finset.prod_insert hi, Function.update_self, Finset.prod_congr rfl fun j hj => by rw [up _ _ j hj], mul_comm]
    exact mul_le_mul (p₁ p.1).2.2 (p₂ p.2).2.2 ((h1 i _).trans' zero_le_one) ((p₁ p.1).2.1.trans' zero_le_one)
  · rw [Finset.prod_insert hi, a₂ s hs hs', a₁ s hs hs', mul_comm, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only []
    have e : ∏ j ∈ T, Q j s (Function.update (X₁ p.1) i (X₂ p.2) j) = ∏ j ∈ T, Q j s (X₁ p.1 j) :=
      Finset.prod_congr rfl fun j hj => by rw [up _ _ j hj]
    rw [Finset.prod_insert hi, Function.update_self, e, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (p₁ p.1).1.le (p₂ p.2).1.le]
    ring
  · have f₁ := (b₁ σ σ' hσ hσ' hd).1
    have f₂ := (b₂ σ σ' hσ hσ' hd).1
    have mm₁ : Measurable fun y => ENNReal.ofReal (‖κ₁ y‖ * D₁ y ^ σ' * H₁ y ^ η) * ∏ j ∈ T, R j σ (X₁ y j) :=
      (ENNReal.measurable_ofReal.comp ((mκ₁.norm.mul (mD₁.pow_const _)).mul (mH₁.pow_const _))).mul
        (Finset.measurable_prod _ fun j _ => (hR j σ).comp (mX₁ j))
    have mm₂ : Measurable fun y => ENNReal.ofReal (‖κ₂ y‖ * D₂ y ^ σ' * H₂ y ^ η) * R i σ (X₂ y) :=
      (ENNReal.measurable_ofReal.comp ((mκ₂.norm.mul (mD₂.pow_const _)).mul (mH₂.pow_const _))).mul ((hR i σ).comp mX₂)
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top f₁ f₂)
    rw [← lintegral_prod_mul mm₁.aemeasurable mm₂.aemeasurable]
    refine lintegral_mono fun p => ?_
    simp only []
    have e : ∏ j ∈ T, R j σ (Function.update (X₁ p.1) i (X₂ p.2) j) = ∏ j ∈ T, R j σ (X₁ p.1 j) :=
      Finset.prod_congr rfl fun j hj => by rw [up _ _ j hj]
    rw [Finset.prod_insert hi, Function.update_self, e]
    have q₁ := p₁ p.1
    have q₂ := p₂ p.2
    have n₁ : 0 ≤ H₁ p.1 := zero_le_one.trans q₁.2.1
    have n₂ : 0 ≤ H₂ p.2 := zero_le_one.trans q₂.2.1
    have : ENNReal.ofReal (‖κ₁ p.1 * κ₂ p.2‖ * (D₁ p.1 * D₂ p.2) ^ σ' * (H₁ p.1 * H₂ p.2) ^ η) =
        ENNReal.ofReal (‖κ₁ p.1‖ * D₁ p.1 ^ σ' * H₁ p.1 ^ η) * ENNReal.ofReal (‖κ₂ p.2‖ * D₂ p.2 ^ σ' * H₂ p.2 ^ η) := by
      rw [← ENNReal.ofReal_mul (by have := q₁.1; positivity)]
      congr 1
      rw [norm_mul, Real.mul_rpow q₁.1.le q₂.1.le, Real.mul_rpow n₁ n₂]
      ring
    rw [this]
    apply le_of_eq
    ring
  · have I := (b₁ σ σ' hσ hσ' hd).2.mul_prod (b₂ σ σ' hσ hσ' hd).2
    refine I.congr (ae_of_all _ fun p => ?_)
    have q₁ := p₁ p.1
    have q₂ := p₂ p.2
    have n₁ : 0 ≤ H₁ p.1 := zero_le_one.trans q₁.2.1
    have n₂ : 0 ≤ H₂ p.2 := zero_le_one.trans q₂.2.1
    simp only []
    rw [norm_mul, Real.mul_rpow q₁.1.le q₂.1.le, Real.mul_rpow n₁ n₂]
    ring
theorem productRepr_all {ι Z : Type} [MeasurableSpace Z] [DecidableEq ι] {x η ρ : ℝ} (z : Z) (T : Finset ι) {P : ι → ℂ → ℂ} {Q : ι → ℂ → Z → ℂ}
    {R : ι → ℝ → Z → ℝ≥0∞} {h : ι → Z → ℝ} (h1 : ∀ j z, 1 ≤ h j z) (hR : ∀ j σ, Measurable (R j σ))
    (B : ∀ i, Pd x η ρ (P i) (Q i) (R i) (h i)) : ProductIntegralRepresentationLoss x η ρ T P Q R h := by
  induction T using Finset.induction_on with
  | empty => exact productRepr_empty x η ρ z P Q R h
  | insert i T hi ih => exact productIntegralRepresentationLoss_insert hi h1 hR ih (B i)
theorem id_open {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U) {F g : ℂ → ℂ} (hF : DifferentiableOn ℂ F U)
    (hg : DifferentiableOn ℂ g U) {z : ℂ} (hz : z ∈ U) (e : F =ᶠ[𝓝 z] g) : EqOn F g U :=
  (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU) hc hz e
theorem half_open (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
theorem half_conn (a : ℝ) : IsPreconnected {s : ℂ | a < s.re} := (convex_halfSpace_re_gt a).isPreconnected
theorem id_half {a : ℝ} {F g : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | a < s.re}) (hg : DifferentiableOn ℂ g {s | a < s.re})
    {z : ℂ} (hz : a < z.re) (e : F =ᶠ[𝓝 z] g) : ∀ s : ℂ, a < s.re → F s = g s := fun s hs =>
  id_open (half_open a) (half_conn a) hF hg hz e hs
theorem ev_half {a : ℝ} {F g : ℂ → ℂ} {z : ℂ} (hz : a < z.re) (e : ∀ s : ℂ, a < s.re → F s = g s) : F =ᶠ[𝓝 z] g := by
  filter_upwards [(half_open a).mem_nhds hz] with s hs using e s hs
theorem id_two {a b : ℝ} {F g : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | a < s.re}) (hg : Differentiable ℂ g)
    (e : ∀ s : ℂ, b < s.re → F s = g s) : ∀ s : ℂ, a < s.re → F s = g s := by
  have hz : a < ((max a b + 1 : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; have := le_max_left a b; linarith
  have hz' : b < ((max a b + 1 : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; have := le_max_right a b; linarith
  exact id_half hF hg.differentiableOn hz (ev_half hz' e)
theorem id_ent {F g : ℂ → ℂ} (hF : Differentiable ℂ F) (hg : Differentiable ℂ g) {a : ℝ} (e : ∀ s : ℂ, a < s.re → F s = g s) : F = g := by
  have hz : a < ((a + 1 : ℝ) : ℂ).re := by simp
  funext s
  exact id_open isOpen_univ isPreconnected_univ hF.differentiableOn hg.differentiableOn (mem_univ _) (ev_half hz e) (mem_univ s)
theorem id_ball {a : ℝ} {F g : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | a < s.re}) (hg : Differentiable ℂ g)
    (e : ∀ s ∈ Metric.ball ((a + 1 : ℝ) : ℂ) 1, F s = g s) : ∀ s : ℂ, a < s.re → F s = g s := by
  have hz : a < ((a + 1 : ℝ) : ℂ).re := by simp
  refine id_half hF hg.differentiableOn hz ?_
  filter_upwards [Metric.ball_mem_nhds _ one_pos] with s hs using e s hs
theorem ball_re {a : ℝ} {s : ℂ} (h : s ∈ Metric.ball ((a + 1 : ℝ) : ℂ) 1) : a < s.re := by
  have := (Complex.abs_re_le_norm (s - ((a + 1 : ℝ) : ℂ))).trans_lt (by simpa [dist_eq_norm] using h : ‖s - ((a + 1 : ℝ) : ℂ)‖ < 1)
  simp only [Complex.sub_re, Complex.ofReal_re] at this
  have := (abs_lt.1 this).1
  linarith
theorem ex_tau {ι : Type} [Fintype ι] {G : ι → ℂ → ℂ} {R T : ℝ} (hT : 0 ≤ T) (hR : T + 1 < R)
    (hG : ∀ i, DifferentiableOn ℂ (G i) (Metric.ball 0 R)) (h0 : ∀ i, G i 0 ≠ 0) : ∃ τ : ℝ, T ≤ τ ∧ τ ≤ T + 1 ∧ ∀ i, G i τ ≠ 0 := by
  by_contra c
  push Not at c
  have hP : DifferentiableOn ℂ (fun t => ∏ i, G i t) (Metric.ball 0 R) :=
    DifferentiableOn.fun_finsetProd fun i _ => hG i
  have hRp : 0 < R := by linarith
  have hmem : (T : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT]; linarith
  have z : ∀ k : ℕ, (∏ i, G i (((T + 1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) = 0 := fun k => by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    obtain ⟨i, hi⟩ := c (T + 1 / ((k : ℝ) + 1)) (by linarith) (by linarith)
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  have lim : Tendsto (fun k : ℕ => (((T + 1 / ((k : ℝ) + 1) : ℝ)) : ℂ)) atTop (𝓝[≠] (T : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add T
      rw [add_zero] at this
      exact (Complex.continuous_ofReal.tendsto _).comp this
    · have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_inj]
      intro e
      linarith
  have fr : ∃ᶠ t in 𝓝[≠] (T : ℂ), (∏ i, G i t) = 0 :=
    lim.frequently (Frequently.of_forall z)
  have := (hP.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected hmem fr (Metric.mem_ball_self hRp)
  simp only [Pi.zero_apply] at this
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 this
  exact h0 i hi
theorem ord_fin {A E J f Gp : ℂ → ℂ} {s₀ : ℂ} (hA : AnalyticAt ℂ A s₀) (hE : AnalyticAt ℂ E s₀) (hJ : AnalyticAt ℂ J s₀)
    (hf : AnalyticAt ℂ f s₀) (hG : AnalyticAt ℂ Gp s₀) (h0 : Gp s₀ ≠ 0)
    (e : (fun s => J s * (A s * E s)) =ᶠ[𝓝 s₀] fun s => f s * Gp s) : analyticOrderAt A s₀ ≤ analyticOrderAt f s₀ := by
  have a : analyticOrderAt (fun s => J s * (A s * E s)) s₀ = analyticOrderAt J s₀ + (analyticOrderAt A s₀ + analyticOrderAt E s₀) := by
    rw [show (fun s => J s * (A s * E s)) = J * (A * E) from rfl, analyticOrderAt_mul hJ (hA.mul hE), analyticOrderAt_mul hA hE]
  have b : analyticOrderAt (fun s => f s * Gp s) s₀ = analyticOrderAt f s₀ := by
    rw [show (fun s => f s * Gp s) = f * Gp from rfl, analyticOrderAt_mul hf hG, hG.analyticOrderAt_eq_zero.2 h0, add_zero]
  rw [← b, ← analyticOrderAt_congr e, a]
  calc analyticOrderAt A s₀ ≤ analyticOrderAt A s₀ + analyticOrderAt E s₀ := le_self_add
    _ ≤ _ := le_add_self
end CyclicBaseChange.I.ComplexArchimedeanExponents
end
end
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.I.IntegralRepresentationProducts
def Pd {Z : Type} [MeasurableSpace Z] (P : ℂ → ℂ) (Q : ℂ → Z → ℂ) (R : ℝ → Z → ℝ≥0∞) (h : Z → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → Z) (κ : Y → ℂ) (D H : Y → ℝ) (η ρ' : ℝ), SFinite ν ∧
    Measurable X ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ 0 < η ∧ 0 ≤ ρ' ∧ (∀ y, 0 < D y ∧ 1 ≤ H y ∧ h (X y) ≤ H y) ∧
    (∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 1 / 2 + η → P s = ∫ y, κ y * (D y : ℂ) ^ s * Q s (X y) ∂ν) ∧
    ∀ σ σ' : ℝ, 1 / 2 < σ → σ ≤ 1 / 2 + η → |σ' - 1 / 2| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * R σ (X y) ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν
def ProductIntegralRepresentation {ι Z : Type} [MeasurableSpace Z] (T : Finset ι) (P : ι → ℂ → ℂ) (Q : ι → ℂ → Z → ℂ) (R : ι → ℝ → Z → ℝ≥0∞) (h : ι → Z → ℝ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → ι → Z) (κ : Y → ℂ) (D H : Y → ℝ) (η ρ' : ℝ), SFinite ν ∧
    (∀ i, Measurable fun y => X y i) ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ 0 < η ∧ 0 ≤ ρ' ∧
    (∀ y, 0 < D y ∧ 1 ≤ H y ∧ ∏ i ∈ T, h i (X y i) ≤ H y) ∧
    (∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 1 / 2 + η → ∏ i ∈ T, P i s = ∫ y, κ y * (D y : ℂ) ^ s * ∏ i ∈ T, Q i s (X y i) ∂ν) ∧
    ∀ σ σ' : ℝ, 1 / 2 < σ → σ ≤ 1 / 2 + η → |σ' - 1 / 2| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * ∏ i ∈ T, R i σ (X y i) ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν
theorem productRepr_empty {ι Z : Type} [MeasurableSpace Z] (z : Z) (P : ι → ℂ → ℂ) (Q : ι → ℂ → Z → ℂ) (R : ι → ℝ → Z → ℝ≥0∞) (h : ι → Z → ℝ) :
    ProductIntegralRepresentation ∅ P Q R h := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun _ _ => z, fun _ => 1, fun _ => 1, fun _ => 1, 1, 0, inferInstance,
    fun _ => measurable_const, measurable_const, measurable_const, measurable_const, one_pos, le_rfl, fun _ => by simp, fun s _ _ => by simp,
    fun σ σ' _ _ _ => ⟨by simp, ?_⟩⟩
  exact integrable_const _
theorem rpow_le_rpow_of_one_le_of_le {x a b : ℝ} (hx : 1 ≤ x) (h : a ≤ b) : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx h
theorem productIntegralRepresentation_insert {ι Z : Type} [MeasurableSpace Z] [DecidableEq ι] {T : Finset ι} {i : ι} (hi : i ∉ T) {P : ι → ℂ → ℂ} {Q : ι → ℂ → Z → ℂ}
    {R : ι → ℝ → Z → ℝ≥0∞} {h : ι → Z → ℝ} (h1 : ∀ j z, 1 ≤ h j z) (hR : ∀ j σ, Measurable (R j σ))
    (A : ProductIntegralRepresentation T P Q R h) (B : Pd (P i) (Q i) (R i) (h i)) : ProductIntegralRepresentation (insert i T) P Q R h := by
  obtain ⟨Y₁, m₁, ν₁, X₁, κ₁, D₁, H₁, η₁, ρ₁, sf₁, mX₁, mκ₁, mD₁, mH₁, e₁, r₁, p₁, a₁, b₁⟩ := A
  obtain ⟨Y₂, m₂, ν₂, X₂, κ₂, D₂, H₂, η₂, ρ₂, sf₂, mX₂, mκ₂, mD₂, mH₂, e₂, r₂, p₂, a₂, b₂⟩ := B
  have up : ∀ (y : Y₁) (y' : Y₂) (j) (_ : j ∈ T), Function.update (X₁ y) i (X₂ y') j = X₁ y j := fun y y' j hj =>
    Function.update_of_ne (by rintro rfl; exact hi hj) _ _
  refine ⟨Y₁ × Y₂, Prod.instMeasurableSpace, ν₁.prod ν₂, fun p => Function.update (X₁ p.1) i (X₂ p.2), fun p => κ₁ p.1 * κ₂ p.2,
    fun p => D₁ p.1 * D₂ p.2, fun p => H₁ p.1 * H₂ p.2, min η₁ η₂, max ρ₁ ρ₂, inferInstance, fun j => ?_,
    (mκ₁.comp measurable_fst).mul (mκ₂.comp measurable_snd), (mD₁.comp measurable_fst).mul (mD₂.comp measurable_snd),
    (mH₁.comp measurable_fst).mul (mH₂.comp measurable_snd), lt_min e₁ e₂, r₁.trans (le_max_left _ _), fun p => ⟨?_, ?_, ?_⟩,
    fun s hs hs' => ?_, fun σ σ' hσ hσ' hd => ⟨?_, ?_⟩⟩
  · by_cases e : j = i
    · subst e; simp only [Function.update_self]; exact mX₂.comp measurable_snd
    · simp only [Function.update_of_ne e]; exact (mX₁ j).comp measurable_fst
  · exact mul_pos (p₁ p.1).1 (p₂ p.2).1
  · exact one_le_mul_of_one_le_of_one_le (p₁ p.1).2.1 (p₂ p.2).2.1
  · dsimp only
    rw [Finset.prod_insert hi, Function.update_self, Finset.prod_congr rfl fun j hj => by rw [up _ _ j hj], mul_comm]
    exact mul_le_mul (p₁ p.1).2.2 (p₂ p.2).2.2 ((h1 i _).trans' zero_le_one |>.trans' le_rfl) ((p₁ p.1).2.1.trans' zero_le_one)
  · have l₁ : s.re ≤ 1 / 2 + η₁ := hs'.trans (by gcongr; exact min_le_left _ _)
    have l₂ : s.re ≤ 1 / 2 + η₂ := hs'.trans (by gcongr; exact min_le_right _ _)
    rw [Finset.prod_insert hi, a₂ s hs l₂, a₁ s hs l₁, mul_comm, ← integral_prod_mul]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only []
    have e : ∏ j ∈ T, Q j s (Function.update (X₁ p.1) i (X₂ p.2) j) = ∏ j ∈ T, Q j s (X₁ p.1 j) :=
      Finset.prod_congr rfl fun j hj => by rw [up _ _ j hj]
    rw [Finset.prod_insert hi, Function.update_self, e, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (p₁ p.1).1.le (p₂ p.2).1.le]
    ring
  · have l₁ : σ ≤ 1 / 2 + η₁ := hσ'.trans (by gcongr; exact min_le_left _ _)
    have l₂ : σ ≤ 1 / 2 + η₂ := hσ'.trans (by gcongr; exact min_le_right _ _)
    have d₁ : |σ' - 1 / 2| ≤ η₁ := hd.trans (min_le_left _ _)
    have d₂ : |σ' - 1 / 2| ≤ η₂ := hd.trans (min_le_right _ _)
    have f₁ := (b₁ σ σ' hσ l₁ d₁).1
    have f₂ := (b₂ σ σ' hσ l₂ d₂).1
    have mm₁ : Measurable fun y => ENNReal.ofReal (‖κ₁ y‖ * D₁ y ^ σ' * H₁ y ^ η₁) * ∏ j ∈ T, R j σ (X₁ y j) :=
      (ENNReal.measurable_ofReal.comp ((mκ₁.norm.mul (mD₁.pow_const _)).mul (mH₁.pow_const _))).mul
        (Finset.measurable_prod _ fun j _ => (hR j σ).comp (mX₁ j))
    have mm₂ : Measurable fun y => ENNReal.ofReal (‖κ₂ y‖ * D₂ y ^ σ' * H₂ y ^ η₂) * R i σ (X₂ y) :=
      (ENNReal.measurable_ofReal.comp ((mκ₂.norm.mul (mD₂.pow_const _)).mul (mH₂.pow_const _))).mul ((hR i σ).comp mX₂)
    refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top f₁ f₂)
    rw [← lintegral_prod_mul mm₁.aemeasurable mm₂.aemeasurable]
    refine lintegral_mono fun p => ?_
    simp only []
    have e : ∏ j ∈ T, R j σ (Function.update (X₁ p.1) i (X₂ p.2) j) = ∏ j ∈ T, R j σ (X₁ p.1 j) :=
      Finset.prod_congr rfl fun j hj => by rw [up _ _ j hj]
    rw [Finset.prod_insert hi, Function.update_self, e]
    have q₁ := p₁ p.1
    have q₂ := p₂ p.2
    have hh₁ : H₁ p.1 ^ min η₁ η₂ ≤ H₁ p.1 ^ η₁ := rpow_le_rpow_of_one_le_of_le q₁.2.1 (min_le_left _ _)
    have hh₂ : H₂ p.2 ^ min η₁ η₂ ≤ H₂ p.2 ^ η₂ := rpow_le_rpow_of_one_le_of_le q₂.2.1 (min_le_right _ _)
    have n₁ : 0 ≤ H₁ p.1 := zero_le_one.trans q₁.2.1
    have n₂ : 0 ≤ H₂ p.2 := zero_le_one.trans q₂.2.1
    have : ENNReal.ofReal (‖κ₁ p.1 * κ₂ p.2‖ * (D₁ p.1 * D₂ p.2) ^ σ' * (H₁ p.1 * H₂ p.2) ^ min η₁ η₂) ≤
        ENNReal.ofReal (‖κ₁ p.1‖ * D₁ p.1 ^ σ' * H₁ p.1 ^ η₁) * ENNReal.ofReal (‖κ₂ p.2‖ * D₂ p.2 ^ σ' * H₂ p.2 ^ η₂) := by
      rw [← ENNReal.ofReal_mul (by have := q₁.1; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, Real.mul_rpow q₁.1.le q₂.1.le, Real.mul_rpow n₁ n₂]
      have a0 : 0 ≤ ‖κ₁ p.1‖ * D₁ p.1 ^ σ' := by have := q₁.1; positivity
      have b0 : 0 ≤ ‖κ₂ p.2‖ * D₂ p.2 ^ σ' := by have := q₂.1; positivity
      calc _ = (‖κ₁ p.1‖ * D₁ p.1 ^ σ') * (‖κ₂ p.2‖ * D₂ p.2 ^ σ') * (H₁ p.1 ^ min η₁ η₂ * H₂ p.2 ^ min η₁ η₂) := by ring
        _ ≤ (‖κ₁ p.1‖ * D₁ p.1 ^ σ') * (‖κ₂ p.2‖ * D₂ p.2 ^ σ') * (H₁ p.1 ^ η₁ * H₂ p.2 ^ η₂) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ (ENNReal.ofReal (‖κ₁ p.1‖ * D₁ p.1 ^ σ' * H₁ p.1 ^ η₁) * ENNReal.ofReal (‖κ₂ p.2‖ * D₂ p.2 ^ σ' * H₂ p.2 ^ η₂)) *
          (R i σ (X₂ p.2) * ∏ j ∈ T, R j σ (X₁ p.1 j)) := by gcongr
      _ = _ := by ring
  · have l₁ : σ ≤ 1 / 2 + η₁ := hσ'.trans (by gcongr; exact min_le_left _ _)
    have l₂ : σ ≤ 1 / 2 + η₂ := hσ'.trans (by gcongr; exact min_le_right _ _)
    have d₁ : |σ' - 1 / 2| ≤ η₁ := hd.trans (min_le_left _ _)
    have d₂ : |σ' - 1 / 2| ≤ η₂ := hd.trans (min_le_right _ _)
    have I := (b₁ σ σ' hσ l₁ d₁).2.mul_prod (b₂ σ σ' hσ l₂ d₂).2
    refine I.mono' ?_ (ae_of_all _ fun p => ?_)
    · exact ((((mκ₁.comp measurable_fst).mul (mκ₂.comp measurable_snd)).norm.mul
        (((mD₁.comp measurable_fst).mul (mD₂.comp measurable_snd)).pow_const _)).mul
        (((mH₁.comp measurable_fst).mul (mH₂.comp measurable_snd)).pow_const _)).aestronglyMeasurable
    · have q₁ := p₁ p.1
      have q₂ := p₂ p.2
      have n₁ : 0 ≤ H₁ p.1 := zero_le_one.trans q₁.2.1
      have n₂ : 0 ≤ H₂ p.2 := zero_le_one.trans q₂.2.1
      have hh₁ : H₁ p.1 ^ (-max ρ₁ ρ₂) ≤ H₁ p.1 ^ (-ρ₁) := rpow_le_rpow_of_one_le_of_le q₁.2.1 (neg_le_neg (le_max_left _ _))
      have hh₂ : H₂ p.2 ^ (-max ρ₁ ρ₂) ≤ H₂ p.2 ^ (-ρ₂) := rpow_le_rpow_of_one_le_of_le q₂.2.1 (neg_le_neg (le_max_right _ _))
      have a0 : 0 ≤ ‖κ₁ p.1‖ * D₁ p.1 ^ σ' := by have := q₁.1; positivity
      have b0 : 0 ≤ ‖κ₂ p.2‖ * D₂ p.2 ^ σ' := by have := q₂.1; positivity
      have n0 : 0 ≤ ‖κ₁ p.1 * κ₂ p.2‖ * (D₁ p.1 * D₂ p.2) ^ σ' * (H₁ p.1 * H₂ p.2) ^ (-max ρ₁ ρ₂) := by
        have := mul_pos q₁.1 q₂.1
        have := mul_nonneg n₁ n₂
        positivity
      rw [Real.norm_of_nonneg n0, norm_mul, Real.mul_rpow q₁.1.le q₂.1.le, Real.mul_rpow n₁ n₂]
      calc _ = (‖κ₁ p.1‖ * D₁ p.1 ^ σ') * (‖κ₂ p.2‖ * D₂ p.2 ^ σ') * (H₁ p.1 ^ (-max ρ₁ ρ₂) * H₂ p.2 ^ (-max ρ₁ ρ₂)) := by ring
        _ ≤ (‖κ₁ p.1‖ * D₁ p.1 ^ σ') * (‖κ₂ p.2‖ * D₂ p.2 ^ σ') * (H₁ p.1 ^ (-ρ₁) * H₂ p.2 ^ (-ρ₂)) := by gcongr
        _ = _ := by ring
theorem productRepr_all {ι Z : Type} [MeasurableSpace Z] [DecidableEq ι] (z : Z) (T : Finset ι) {P : ι → ℂ → ℂ} {Q : ι → ℂ → Z → ℂ}
    {R : ι → ℝ → Z → ℝ≥0∞} {h : ι → Z → ℝ} (h1 : ∀ j z, 1 ≤ h j z) (hR : ∀ j σ, Measurable (R j σ))
    (B : ∀ i, Pd (P i) (Q i) (R i) (h i)) : ProductIntegralRepresentation T P Q R h := by
  induction T using Finset.induction_on with
  | empty => exact productRepr_empty z P Q R h
  | insert i T hi ih => exact productIntegralRepresentation_insert hi h1 hR ih (B i)
theorem lc {T : Type} [MeasurableSpace T] {μ : Measure T} {fa fb fs : T → ℝ≥0∞} {p q : ℝ} (ha : Measurable fa) (hb : Measurable fb)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) (h : ∀ t, fs t ≤ fa t ^ p * fb t ^ q) :
    ∫⁻ t, fs t ∂μ ≤ (∫⁻ t, fa t ∂μ) ^ p * (∫⁻ t, fb t ∂μ) ^ q :=
  (lintegral_mono h).trans (ENNReal.lintegral_mul_norm_pow_le ha.aemeasurable hb.aemeasurable hp hq hpq)
theorem rpow_mul_rpow_le_add {x y : ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) : x ^ p * y ^ q ≤ x + y := by
  rcases le_total x y with h | h
  · calc x ^ p * y ^ q ≤ y ^ p * y ^ q := by gcongr
      _ = y := by rw [← ENNReal.rpow_add_of_nonneg _ _ hp hq, hpq, ENNReal.rpow_one]
      _ ≤ _ := le_add_self
  · calc x ^ p * y ^ q ≤ x ^ p * x ^ q := by gcongr
      _ = x := by rw [← ENNReal.rpow_add_of_nonneg _ _ hp hq, hpq, ENNReal.rpow_one]
      _ ≤ _ := le_self_add
theorem prod_lc {ι : Type} (T : Finset ι) {a b s : ι → ℝ≥0∞} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (h : ∀ i ∈ T, s i ≤ a i ^ p * b i ^ q) : ∏ i ∈ T, s i ≤ ∏ i ∈ T, a i + ∏ i ∈ T, b i := by
  refine (Finset.prod_le_prod' h).trans ?_
  rw [Finset.prod_mul_distrib, ENNReal.prod_rpow_of_nonneg hp, ENNReal.prod_rpow_of_nonneg hq]
  exact rpow_mul_rpow_le_add hp hq hpq
theorem ord_prod {ι : Type} (T : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ} (h : ∀ i ∈ T, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun s => ∏ i ∈ T, f i s) z ∧ ∑ i ∈ T, analyticOrderAt (f i) z ≤ analyticOrderAt (fun s => ∏ i ∈ T, f i s) z := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact ⟨analyticAt_const, zero_le⟩
  | insert i T hi ih =>
    obtain ⟨a, b⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hi' := h i (Finset.mem_insert_self _ _)
    have e : (fun s => ∏ j ∈ insert i T, f j s) = f i * fun s => ∏ j ∈ T, f j s := by
      ext s; simp [Finset.prod_insert hi]
    rw [e, Finset.sum_insert hi, analyticOrderAt_mul hi' a]
    exact ⟨hi'.mul a, by gcongr⟩
end CyclicBaseChange.I.IntegralRepresentationProducts
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.IntegralRepresentationProducts
variable {n m : ℕ}
theorem iC_zero_zero : RankinSelbergTheory.iC 0 0 = 0 := by simp [RankinSelbergTheory.iC, Complex.Gammaℂ_def]
theorem prod_range_extend_eq_prod_fin (f : ℤ → ℂ → ℂ) (l : Fin n → ℤ) (z : Fin n → ℂ) :
    ∏ a ∈ Finset.range n, f (rl l a) (rl z a) = ∏ i, f (l i) (z i) := by
  rw [Finset.prod_range]
  have : ∀ a : Fin n, f (rl l a) (rl z a) = (fun i => f (l i) (z i)) (Fin.revPerm a) := fun a => by
    simp [rl, a.2]
  simp only [this]
  exact Equiv.prod_comp Fin.revPerm (fun i => f (l i) (z i))
def tt (l : Fin n → ℤ) (z : Fin n → ℂ) (l' : Fin m → ℤ) (z' : Fin m → ℂ) (i : Fin n) (j : Fin m) (s : ℂ) : ℂ :=
  RankinSelbergTheory.iC (l i + l' j) (s + z' j + z i)
theorem analyticAt_pairFactor (l : Fin n → ℤ) (z : Fin n → ℂ) (l' : Fin m → ℤ) (z' : Fin m → ℂ) (i j) (x : ℂ) : AnalyticAt ℂ (tt l z l' z' i j) x :=
  (show Differentiable ℂ (tt l z l' z' i j) from (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.differentiable_invGammaFactor _).comp (by fun_prop)).analyticAt x
theorem prod_tt_mul_prod_iZ_factorisation (l : Fin n → ℤ) (z : Fin n → ℂ) (l' : Fin m → ℤ) (z' : Fin m → ℂ) (d : ℕ) :
    iL (rl l) (rl z) n (lP m (rl l')) (μP m (rl z')) (m + d) = (fun s => ∏ j, ∏ i, tt l z l' z' i j s) *
      fun s => ∏ c ∈ Finset.range d, iZ (rl l) (rl z) n (lP m (rl l') (m + c)) (s + μP m (rl z') (m + c)) := by
  funext s
  rw [Pi.mul_apply]
  unfold iL
  rw [Finset.prod_range_add]
  congr 1
  have e : ∀ c ∈ Finset.range m, iZ (rl l) (rl z) n (lP m (rl l') c) (s + μP m (rl z') c) =
      (fun (a : ℤ) (b : ℂ) => ∏ i, RankinSelbergTheory.iC (l i + a) (s + b + z i)) (rl l' c) (rl z' c) := fun c hc => by
    have hc' := Finset.mem_range.1 hc
    simp only [iZ, lP, μP, hc', if_true]
    exact prod_range_extend_eq_prod_fin (fun a b => RankinSelbergTheory.iC (a + rl l' c) (s + rl z' c + b)) l z
  rw [Finset.prod_congr rfl e]
  exact prod_range_extend_eq_prod_fin (fun (a : ℤ) (b : ℂ) => ∏ i, RankinSelbergTheory.iC (l i + a) (s + b + z i)) l' z'
theorem count_le_analyticOrderAt_invArchL (l : Fin n → ℤ) (z : Fin n → ℂ) (l' : Fin m → ℤ) (z' : Fin m → ℂ) (d : ℕ) :
    ((projectionDatum (Finset.univ.val.map fun i => (l i, z i)) (Finset.univ.val.map fun j => (l' j, z' j)) (0, -1 / 2) : ℕ) : ℕ∞) ≤
      analyticOrderAt (iL (rl l) (rl z) n (lP m (rl l')) (μP m (rl z')) (m + d)) (1 / 2) := by
  have cnt : projectionDatum (Finset.univ.val.map fun i => (l i, z i)) (Finset.univ.val.map fun j => (l' j, z' j)) (0, -1 / 2) =
      ∑ i : Fin n, ∑ j : Fin m, if (l i + l' j, z i + z' j) = ((0 : ℤ), (-1 / 2 : ℂ)) then 1 else 0 := by
    unfold projectionDatum
    rw [Multiset.count_bind, Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
    simp only [Function.comp, Multiset.map_map]
    rw [Multiset.count_map]
    refine (Finset.card_filter (fun j : Fin m => ((0 : ℤ), (-1 / 2 : ℂ)) = (l i + l' j, z i + z' j)) Finset.univ).trans ?_
    exact Finset.sum_congr rfl fun j _ => by simp only [eq_comm]
  have a1 : AnalyticAt ℂ (fun s => ∏ j, ∏ i, tt l z l' z' i j s) (1 / 2) :=
    (ord_prod Finset.univ fun j _ => (ord_prod Finset.univ fun i _ => analyticAt_pairFactor l z l' z' i j _).1).1
  have a2 : AnalyticAt ℂ (fun s => ∏ c ∈ Finset.range d, iZ (rl l) (rl z) n (lP m (rl l') (m + c)) (s + μP m (rl z') (m + c))) (1 / 2) := by
    refine (show Differentiable ℂ _ from ?_).analyticAt _
    unfold iZ
    refine Differentiable.fun_finsetProd fun c _ => Differentiable.fun_finsetProd fun a _ => ?_
    exact (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.differentiable_invGammaFactor _).comp (by fun_prop)
  rw [prod_tt_mul_prod_iZ_factorisation, analyticOrderAt_mul a1 a2]
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (ord_prod Finset.univ fun j _ => (ord_prod Finset.univ fun i _ => analyticAt_pairFactor l z l' z' i j _).1).2
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => (ord_prod Finset.univ fun i _ => analyticAt_pairFactor l z l' z' i j _).2)
  rw [cnt, Finset.sum_comm]
  push_cast
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [Prod.mk.injEq] at h
    have v : tt l z l' z' i j (1 / 2) = 0 := by
      have : (1 / 2 : ℂ) + z' j + z i = 0 := by linear_combination h.2
      simp only [tt, this, h.1, iC_zero_zero]
    have : analyticOrderAt (tt l z l' z' i j) (1 / 2) ≠ 0 := fun e => (analyticAt_pairFactor l z l' z' i j _).analyticOrderAt_eq_zero.1 e v
    exact Order.one_le_iff_ne_zero.2 this
  · exact zero_le
end CyclicBaseChange.I.IntegralRepresentationProducts
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ComplexArchimedeanExponents
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections GaussianPairInduction
open SymplecticTransfer (rt)
variable {n m : ℕ}
def uT (τ : ℂ) (j : ℕ) : ℂ := τ * ((j : ℂ) + 1)
def extendWeights (l : ℕ → ℤ) (m : ℕ) : ℕ → ℤ := fun a => if a < m then l a else 0
def extendExponents (μ : ℕ → ℂ) (m : ℕ) (u : ℕ → ℂ) : ℕ → ℂ := fun a => if a < m then μ a else u (a - m)
theorem extendWeights_add (l : ℕ → ℤ) (m j : ℕ) : extendWeights l m (m + j) = 0 := by simp [extendWeights]
theorem extendExponents_add (μ : ℕ → ℂ) (m : ℕ) (u : ℕ → ℂ) (j : ℕ) : extendExponents μ m u (m + j) = u j := by simp [extendExponents]
theorem s_congr {b : Bool} {l l2 : ℕ → ℤ} {μ μ2 : ℕ → ℂ} : ∀ n, (∀ a < n, l a = l2 a ∧ μ a = μ2 a) → S b l μ n = S b l2 μ2 n
  | 0, _ => by simp only [S]
  | n + 1, h => by
    have e := s_congr (b := b) n fun a ha => h a (by omega)
    have := h n (by omega)
    simp only [S, e, this.1, this.2]
theorem s_ex {b : Bool} {l : ℕ → ℤ} {μ : ℕ → ℂ} (m : ℕ) (u : ℕ → ℂ) : S b (extendWeights l m) (extendExponents μ m u) m = S b l μ m :=
  s_congr m fun a ha => by simp [extendWeights, extendExponents, ha]
theorem godementSection_add (hI : IwasawaMeasureFormula) {b : Bool} {χ : ℂ → ℂ} {ν α : ℝ} {W W' : Fn n} (hχ : ArchimedeanWhittakerTheory.GaugeTorusIntegral.IsQuasiCharacterOfExponent χ ν) (a : WhittakerWithSharpGauge b α W) (a' : WhittakerWithSharpGauge b α W')
    (Φ : SchwartzMatrixSpace ℂ n (n + 1)) : God b χ (W + W') Φ = God b χ W Φ + God b χ W' Φ := by
  funext g
  obtain ⟨c, -, hc⟩ := ArchimedeanWhittakerTheory.GaugeTorusIntegral.godement_integral_unfolding hI ℂ n
  have h := hc b χ ν α W Φ g hχ a
  have h' := hc b χ ν α W' Φ g hχ a'
  rw [Pi.add_apply, (hc b χ ν α (W + W') Φ g hχ (whittaker_gauge_add a a')).2, h.2, h'.2, ← mul_add, ← mul_add, ← integral_add h.1 h'.1]
  congr 3
  funext t
  simp only [Pi.add_apply]; ring
theorem godementSection_smul (b : Bool) (χ : ℂ → ℂ) (c : ℂ) (W : Fn n) (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ) :
    God b χ (c • W) Φ = c • God b χ W Φ := by
  funext g
  simp only [God, Pi.smul_apply, smul_eq_mul]
  rw [show (fun h => (∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * (c * W h⁻¹) * (χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2))) =
    fun h => c * ((∫ y, Φ (hy h y g) * ps (!b) (lr h⁻¹ ⬝ᵥ y)) * W h⁻¹ * (χ (dt h) * ab (dt h) (((n : ℂ) - 1) / 2))) from funext fun h => by ring,
    integral_const_mul]
  ring
theorem godementSection_zero (b : Bool) (χ : ℂ → ℂ) (Φ : (Fin n → Fin (n + 1) → ℂ) → ℂ) : God b χ (0 : Fn n) Φ = 0 := by
  have := godementSection_smul b χ 0 (0 : Fn n) Φ
  simpa using this
theorem pad_congr (u : ℕ → ℂ) (w : Fn m) {Φ Φ' : ∀ j, (Fin j → Fin (j + 1) → ℂ) → ℂ} : ∀ d, (∀ j < m + d, Φ j = Φ' j) →
    unramifiedPadding u w Φ d = unramifiedPadding u w Φ' d
  | 0, _ => rfl
  | d + 1, h => by
    simp only [unramifiedPadding]
    rw [pad_congr u w d fun j hj => h j (by omega), h (m + d) (by omega)]
def gen (u : ℕ → ℂ) (l : ℕ → ℤ) (μ : ℕ → ℂ) (m d : ℕ) : Set (Fn (m + d)) :=
  {f | (∃ p ∈ S false l μ (m + d), p.2 = f) ∧ ∃ (w : Fn m × Fn m) (Φ : Tw ℂ), w ∈ S false l μ m ∧ (∀ j < d, PG (Φ (m + j))) ∧
    f = unramifiedPadding u w.2 (fun j => Φ j) d}
theorem s_span (hI : IwasawaMeasureFormula) (hP : PGF) (hB : SB) {u : ℕ → ℂ} {l : ℕ → ℤ} {μ : ℕ → ℂ} {α : ℝ} (hS : ∀ d, Sm α μ (m + d))
    (hl : ∀ j, l (m + j) = 0) (hμ : ∀ j, μ (m + j) = u j) :
    ∀ d, ∀ v ∈ S false l μ (m + d), v.2 ∈ Submodule.span ℂ (gen u l μ m d) := by
  intro d
  induction d with
  | zero =>
    intro v hv
    exact Submodule.subset_span ⟨⟨v, hv, rfl⟩, v, 0, hv, fun j hj => absurd hj (by omega), rfl⟩
  | succ d ih =>
    intro v hv
    change v ∈ S false l μ ((m + d) + 1) at hv
    rw [S] at hv
    refine Submodule.span_induction (p := fun x _ => x.2 ∈ Submodule.span ℂ (gen u l μ m (d + 1))) (fun x hx => ?_)
      (Submodule.zero_mem _) (fun x y _ _ hx hy => Submodule.add_mem _ hx hy) (fun c x _ hx => Submodule.smul_mem _ c hx) hv
    obtain ⟨q, hq, Φ, hΦ, rfl⟩ := hx
    obtain ⟨T, rfl⟩ := ((hP.2 (m + d) (m + d + 1)).1 Φ hΦ).1
    have hχ : ArchimedeanWhittakerTheory.GaugeTorusIntegral.IsQuasiCharacterOfExponent (chC (l (m + d)) (μ (m + d))) (μ (m + d)).re := ArchimedeanWhittakerTheory.GaugeTorusIntegral.XC_ch_re GindikinKarpelevichCone.cfC _ _
    have L := ih q hq
    refine (Submodule.span_induction (p := fun f _ => WhittakerWithSharpGauge false α f ∧
      God false (chC (l (m + d)) (μ (m + d))) f T ∈ Submodule.span ℂ (gen u l μ m (d + 1))) (fun f hf => ?_) ⟨whittaker_gauge_zero, ?_⟩
      (fun x y _ _ hx hy => ⟨whittaker_gauge_add hx.1 hy.1, ?_⟩) (fun c x _ hx => ⟨whittaker_gauge_smul c hx.1, ?_⟩) L).2
    · obtain ⟨⟨p, hp, rfl⟩, w, Φ', hw, hΦ', e⟩ := hf
      refine ⟨(hB false l μ α (m + d) (hS d) p hp).2.1, Submodule.subset_span ⟨⟨(GodementSection (chC (l (m + d)) (μ (m + d))) p.1 T, God false (chC (l (m + d)) (μ (m + d))) p.2 T), ?_, rfl⟩, w,
        fun j => if h : j = m + d then h ▸ T else Φ' j, ?_, fun j hj => ?_, ?_⟩⟩
      · exact Submodule.subset_span ⟨p, hp, _, hΦ, rfl⟩
      · exact (s_congr m fun a _ => ⟨rfl, rfl⟩).le hw
      · by_cases h : j = d
        · subst h; simpa using hΦ
        · simpa [h] using hΦ' j (by omega)
      · show _ = God false (chC 0 (u d)) _ _
        rw [pad_congr (Φ' := fun j => Φ' j) u w.2 d fun j hj => by simp [hj.ne], ← e, hl, hμ]
        simp
    · rw [godementSection_zero]; exact Submodule.zero_mem _
    · rw [godementSection_add hI hχ hx.1 hy.1]; exact Submodule.add_mem _ hx.2 hy.2
    · rw [godementSection_smul]; exact Submodule.smul_mem _ c hx.2
theorem integrable_adjacentZeta_pairing (hI : IwasawaMeasureFormula) {α α' : ℝ} (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn (n + 1)} {w : Fn n} (hW : WhittakerWithSharpGauge true α W) (hw : WhittakerWithSharpGauge false α' w)
    {s : ℂ} (hs : α + α' < s.re) : Integrable (fun h => W (em h) * w h * ab (dt h) (s - 1 / 2)) (νS ℂ n) := by
  have ε0 : 0 < (s.re - α - α') / 3 := by linarith
  generalize hε : (s.re - α - α') / 3 = ε at ε0
  obtain ⟨N, i, -⟩ := (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula hI ℂ n (α + ε) (α' + ε) s.re (by linarith) (by linarith)).1 (by linarith)
  obtain ⟨C, hC⟩ := hW.bd ε ε0 N
  obtain ⟨C', hC'⟩ := hw.bd ε ε0 0
  have cE : Continuous (em : Gc n → Gc (n + 1)) := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.em_cont
  have cA := ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_cont (𝕜 := ℂ) (n := n) (s - 1 / 2)
  refine (i.const_mul (C * C')).mono' (((hW.cont.comp cE).mul hw.cont).mul cA).aestronglyMeasurable (.of_forall fun h => ?_)
  rw [norm_mul, norm_mul, ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_norm (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ h)]
  have := mul_le_mul (hC (em h)) (hC' h) (norm_nonneg _) ((norm_nonneg _).trans (hC _))
  have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  rw [e]
  calc _ ≤ C * gg (α + ε) N (em h) * (C' * gg (α' + ε) 0 h) * ‖dt h‖ ^ (dk ℂ * (s.re - 1 / 2)) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = _ := by ring
theorem adjacentZetaIntegral_add (hI : IwasawaMeasureFormula) {α α' : ℝ} (a0 : 0 ≤ α) (a0' : 0 ≤ α') {W : Fn (n + 1)} {f g : Fn n} (hW : WhittakerWithSharpGauge true α W) (hf : WhittakerWithSharpGauge false α' f)
    (hg : WhittakerWithSharpGauge false α' g) {s : ℂ} (hs : α + α' < s.re) : AdjacentRankRankinSelbergIntegral s W (f + g) = AdjacentRankRankinSelbergIntegral s W f + AdjacentRankRankinSelbergIntegral s W g := by
  simp only [AdjacentRankRankinSelbergIntegral]
  rw [← integral_add (integrable_adjacentZeta_pairing hI a0 a0' hW hf hs) (integrable_adjacentZeta_pairing hI a0 a0' hW hg hs)]
  congr 1
  funext h
  simp only [Pi.add_apply]; ring
theorem adjacentZetaIntegral_smul (s c : ℂ) (W : Fn (n + 1)) (f : Fn n) : AdjacentRankRankinSelbergIntegral s W (c • f) = c * AdjacentRankRankinSelbergIntegral s W f := by
  simp only [AdjacentRankRankinSelbergIntegral]
  rw [← integral_const_mul]
  congr 1
  funext h
  simp only [Pi.smul_apply, smul_eq_mul]; ring
theorem adjacentZetaIntegral_zero (s : ℂ) (W : Fn (n + 1)) : AdjacentRankRankinSelbergIntegral s W (0 : Fn n) = 0 := by simp [AdjacentRankRankinSelbergIntegral]
theorem pad_mem {l : ℕ → ℤ} {μ : ℕ → ℂ} {w : Fn m × Fn m} (hw : w ∈ S false l μ m) (u : ℕ → ℂ) (Φ : Tw ℂ) :
    ∀ d, (∀ j < d, PG (Φ (m + j))) → ∃ p ∈ S false (extendWeights l m) (extendExponents μ m u) (m + d), p.2 = unramifiedPadding u w.2 (fun j => Φ j) d := by
  intro d
  induction d with
  | zero => intro _; exact ⟨w, (s_ex m u).ge hw, rfl⟩
  | succ d ih =>
    intro h
    obtain ⟨p, hp, e⟩ := ih fun j hj => h j (by omega)
    refine ⟨(GodementSection (chC (extendWeights l m (m + d)) (extendExponents μ m u (m + d))) p.1 (Φ (m + d)),
      God false (chC (extendWeights l m (m + d)) (extendExponents μ m u (m + d))) p.2 (Φ (m + d))), ?_, ?_⟩
    · change _ ∈ S false _ _ ((m + d) + 1)
      rw [S]
      exact Submodule.subset_span ⟨p, hp, _, h d (by omega), rfl⟩
    · show God false _ _ _ = God false (chC 0 (u d)) _ _
      rw [e, extendWeights_add, extendExponents_add]
theorem smallExponents_extend_zero {μ : ℕ → ℂ} {α : ℝ} (a : Sm α μ m) (e : ℕ) : Sm α (extendExponents μ m (uT 0)) e :=
  ⟨a.1, a.2.1, fun i _ => by
    by_cases h : i < m
    · simpa [extendExponents, h] using a.2.2 i h
    · simpa [extendExponents, h, uT] using a.1⟩
end CyclicBaseChange.I.ComplexArchimedeanExponents
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ComplexArchimedeanExponents
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections GaussianPairInduction
open SymplecticTransfer (rt)
variable {n m : ℕ}
theorem loc_data (hI : IwasawaMeasureFormula) (hP : PGF) (hB : SB) (hL : Loc) {l l' : ℕ → ℤ} {μ μ' : ℕ → ℂ} {α α' : ℝ} {d : ℕ}
    (a : Sm α μ (m + d + 1)) (a' : Sm α' μ' m) (s₀ : ℂ) :
    ∃ W ∈ S true l μ (m + d + 1), ∃ w ∈ S false l' μ' m, ∃ Φ : Tw ℂ, (∀ j < d, PG (Φ (m + j))) ∧ ∃ G,
      Ct (α + α') (fun s => iL l μ (m + d + 1) (extendWeights l' m) (extendExponents μ' m (uT 0)) (m + d) s *
        AdjacentRankRankinSelbergIntegral s W.2 (unramifiedPadding (uT 0) w.2 (fun j => Φ j) d)) G ∧ G s₀ ≠ 0 := by
  have sM := smallExponents_extend_zero a'
  obtain ⟨W, hW, w, hw, G, hG, h0⟩ := (hL (m + d) l μ α (extendWeights l' m) (extendExponents μ' m (uT 0)) α' a (sM _)).1.2 s₀
  refine ⟨W, hW, ?_⟩
  by_contra con
  push Not at con
  have wW := (hB true l μ α _ a W hW).2.1
  have hs := s_span (u := uT 0) (l := extendWeights l' m) (μ := extendExponents μ' m (uT 0)) hI hP hB (fun d => sM _) (extendWeights_add l' m) (extendExponents_add μ' m _) d w hw
  have key := Submodule.span_induction (p := fun f _ => WhittakerWithSharpGauge false α' f ∧ ∃ G,
      Ct (α + α') (fun s => iL l μ (m + d + 1) (extendWeights l' m) (extendExponents μ' m (uT 0)) (m + d) s * AdjacentRankRankinSelbergIntegral s W.2 f) G ∧ G s₀ = 0)
    (fun f hf => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) hs
  · obtain ⟨-, G₂, c₂, z₂⟩ := key
    have := id_ent hG.1 c₂.1 (a := α + α') fun s hs => by rw [hG.2 s hs, c₂.2 s hs]
    exact h0 (by rw [this, z₂])
  · obtain ⟨⟨p, hp, rfl⟩, w₀, Φ, hw₀, hΦ, e⟩ := hf
    refine ⟨(hB false _ _ α' _ (sM _) p hp).2.1, ?_⟩
    obtain ⟨G₂, c₂⟩ := (hL (m + d) l μ α (extendWeights l' m) (extendExponents μ' m (uT 0)) α' a (sM _)).1.1 W hW p hp
    exact ⟨G₂, c₂, con w₀ ((s_ex m _).le hw₀) Φ hΦ G₂ (by rw [← e]; exact c₂)⟩
  · exact ⟨whittaker_gauge_zero, 0, ⟨differentiable_const _, fun s _ => by simp [adjacentZetaIntegral_zero]⟩, rfl⟩
  · obtain ⟨w₁, G₁, c₁, z₁⟩ := hx
    obtain ⟨w₂, G₂, c₂, z₂⟩ := hy
    refine ⟨whittaker_gauge_add w₁ w₂, fun s => G₁ s + G₂ s, ⟨c₁.1.add c₂.1, fun s hs => ?_⟩, by simp [z₁, z₂]⟩
    have e1 := c₁.2 s hs
    have e2 := c₂.2 s hs
    dsimp only at e1 e2 ⊢
    rw [e1, e2, adjacentZetaIntegral_add hI a.1 a'.1 wW w₁ w₂ hs]
    ring
  · obtain ⟨w₁, G₁, c₁, z₁⟩ := hx
    refine ⟨whittaker_gauge_smul c w₁, fun s => c * G₁ s, ⟨c₁.1.const_mul c, fun s hs => ?_⟩, by simp [z₁]⟩
    have e1 := c₁.2 s hs
    dsimp only at e1 ⊢
    rw [e1, adjacentZetaIntegral_smul]
    ring
theorem dprod {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : Finset ι) {f : ι → E → ℂ} (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun x => ∏ i ∈ T, f i x := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih
theorem sl1 {f : ℂ × ℂ → ℂ} (h : Differentiable ℂ f) (s : ℂ) : Differentiable ℂ fun τ => f (s, τ) :=
  h.comp ((differentiable_const s).prodMk differentiable_id)
theorem sl2 {f : ℂ × ℂ → ℂ} (h : Differentiable ℂ f) (τ : ℂ) : Differentiable ℂ fun s => f (s, τ) :=
  h.comp (differentiable_id.prodMk (differentiable_const τ))
theorem differentiable_invArchL_extend (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (m e : ℕ) :
    Differentiable ℂ (fun p : ℂ × ℂ => iL l μ n (extendWeights l' m) (extendExponents μ' m (uT p.2)) e p.1) := by
  unfold iL iZ
  have h1 : ∀ c a, Differentiable ℂ fun p : ℂ × ℂ => RankinSelbergTheory.iC (l a + extendWeights l' m c) (p.1 + extendExponents μ' m (uT p.2) c + μ a) := fun c a => by
    refine (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.differentiable_invGammaFactor _).comp ?_
    have : Differentiable ℂ fun p : ℂ × ℂ => extendExponents μ' m (uT p.2) c := by
      by_cases h : c < m
      · simp only [extendExponents, h, if_true]; exact differentiable_const _
      · simp only [extendExponents, h, if_false, uT]; fun_prop
    exact (differentiable_fst.add this).add (differentiable_const _)
  exact dprod _ fun c => dprod _ fun a => h1 c a
theorem exists_entire_iL_eq_iL_mul (l : ℕ → ℤ) (μ : ℕ → ℂ) (n : ℕ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (m d : ℕ) (u : ℕ → ℂ) :
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s, iL l μ n (extendWeights l' m) (extendExponents μ' m u) (m + d) s = iL l μ n l' μ' m s * E s := by
  refine ⟨fun s => ∏ x ∈ Finset.range d, iZ l μ n (extendWeights l' m (m + x)) (s + extendExponents μ' m u (m + x)), ?_, fun s => ?_⟩
  · refine dprod _ fun c => ?_
    unfold iZ
    exact dprod _ fun a => (RankinSelbergTheory.PoleAnalysis.HalfPlaneSeparation.differentiable_invGammaFactor _).comp ((differentiable_id.add_const _).add_const _)
  · unfold iL
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun c hc => ?_
    have := Finset.mem_range.1 hc
    simp [extendWeights, extendExponents, this]
abbrev ContinuedLocalFunction (l : ℕ → ℤ) (μ : ℕ → ℂ) (l' : ℕ → ℤ) (μ' : ℕ → ℂ) (m d : ℕ) (W : Fn (m + d + 1)) (w : Fn m) (Φ : Tw ℂ) (s τ : ℂ) : ℂ :=
  iL l μ (m + d + 1) (extendWeights l' m) (extendExponents μ' m (uT τ)) (m + d) s * AdjacentRankRankinSelbergIntegral s W (unramifiedPadding (uT τ) w (fun j => Φ j) d)
theorem sm_exm_uT_of_norm_lt {μ : ℕ → ℂ} {α : ℝ} {d : ℕ} (a : Sm α μ m) {τ : ℂ} (h : ‖τ‖ < 1 / (4 * ((d : ℝ) + 1))) :
    Sm ((α + 1 / 2) / 2) (extendExponents μ m (uT τ)) (m + d + 1) := by
  have := a.1
  have := a.2.1
  refine ⟨by linarith, by linarith, fun i hi => ?_⟩
  by_cases c : i < m
  · simp only [extendExponents, c, if_true]
    have := a.2.2 i c
    linarith
  · simp only [extendExponents, c, if_false, uT]
    have e : (τ * (((i - m : ℕ) : ℂ) + 1)).re = τ.re * (((i - m : ℕ) : ℝ) + 1) := by simp
    rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((i - m : ℕ) : ℝ) + 1)]
    have h1 : ((i - m : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : i - m ≤ d)
    have h2 : |τ.re| ≤ ‖τ‖ := Complex.abs_re_le_norm τ
    have d0 : (0 : ℝ) < 4 * ((d : ℝ) + 1) := by positivity
    have h3 : ‖τ‖ * (4 * ((d : ℝ) + 1)) < 1 := by rwa [lt_div_iff₀ d0] at h
    have h4 : |τ.re| * (((i - m : ℕ) : ℝ) + 1) ≤ ‖τ‖ * ((d : ℝ) + 1) := by gcongr
    nlinarith
theorem exists_hartogs_continuation (hI : IwasawaMeasureFormula) (hB : SB) (hL : Loc) (hH : PaddingHolomorphy) (hHar : HartogsExtension₃) {l l' : ℕ → ℤ} {μ μ' : ℕ → ℂ} {α α' : ℝ} {d : ℕ}
    (a : Sm α μ (m + d + 1)) (a' : Sm α' μ' m) {W : Fn (m + d + 1) × Fn (m + d + 1)} (hW : W ∈ S true l μ (m + d + 1))
    {w : Fn m × Fn m} (hw : w ∈ S false l' μ' m) (Φ : Tw ℂ) (hΦ : ∀ j < d, PG (Φ (m + j))) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (G : ℂ → ℂ → ℂ) (x₁ : ℝ), (∀ s, DifferentiableOn ℂ (G s) (Metric.ball 0 R)) ∧ ∀ τ ∈ Metric.ball (0 : ℂ) R,
      Differentiable ℂ (G · τ) ∧ DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W.2 (unramifiedPadding (uT τ) w.2 (fun j => Φ j) d)) {s | x₁ < s.re} ∧
      ∀ s : ℂ, x₁ < s.re → G s τ = ContinuedLocalFunction l μ l' μ' m d W.2 w.2 Φ s τ := by
  have wW := (hB true l μ α _ a W hW).2.1
  have ww := (hB false l' μ' α' m a' w hw).2.1
  obtain ⟨x₁, h1, h2, C, h3⟩ := hH m d α α' R (fun _ => 0) (fun j => (j : ℂ) + 1) W.2 w.2 Φ a.1 a'.1 wW ww
  have e : ∀ τ : ℂ, (fun j : ℕ => (fun _ : ℕ => (0 : ℂ)) j + τ * ((fun j : ℕ => (j : ℂ) + 1) j)) = uT τ := fun τ => funext fun j => by simp [uT]
  simp only [e] at h1 h2 h3
  have dI := differentiable_invArchL_extend l μ (m + d + 1) l' μ' m (m + d)
  have sl₁ : ∀ s : ℂ, Differentiable ℂ fun τ : ℂ => iL l μ (m + d + 1) (extendWeights l' m) (extendExponents μ' m (uT τ)) (m + d) s := fun s => sl1 dI s
  have sl₂ : ∀ τ : ℂ, Differentiable ℂ fun s : ℂ => iL l μ (m + d + 1) (extendWeights l' m) (extendExponents μ' m (uT τ)) (m + d) s := fun τ => sl2 dI τ
  obtain ⟨Ci, hCi⟩ := ((isCompact_closedBall ((x₁ + 1 : ℝ) : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) R)).exists_bound_of_continuousOn
    dI.continuous.continuousOn
  have hd : (0 : ℝ) < 1 / (4 * ((d : ℝ) + 1)) := by positivity
  have hr : 1 / (4 * ((d : ℝ) + 1)) ≤ R := by
    have : 1 / (4 * ((d : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ d := d.cast_nonneg; linarith
    linarith
  have bd : ∀ s ∈ Metric.ball ((x₁ + 1 : ℝ) : ℂ) 1, x₁ < s.re ∧ s.re < x₁ + 2 := fun s hs => by
    have := (Complex.abs_re_le_norm (s - ((x₁ + 1 : ℝ) : ℂ))).trans_lt (by simpa [dist_eq_norm] using hs : ‖s - ((x₁ + 1 : ℝ) : ℂ)‖ < 1)
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    have := abs_lt.1 this
    constructor <;> linarith [this.1, this.2]
  have dF : ∀ τ ∈ Metric.ball (0 : ℂ) R, DifferentiableOn ℂ (ContinuedLocalFunction l μ l' μ' m d W.2 w.2 Φ · τ) {s | x₁ < s.re} := fun τ hτ =>
    (sl₂ τ).differentiableOn.mul (h2 τ hτ)
  have B2 : ∀ τ ∈ Metric.ball (0 : ℂ) R, ∀ s ∈ Metric.ball ((x₁ + 1 : ℝ) : ℂ) 1, ‖ContinuedLocalFunction l μ l' μ' m d W.2 w.2 Φ s τ‖ ≤ Ci * C := fun τ hτ s hs => by
    rw [ContinuedLocalFunction, norm_mul]
    have b1 := hCi (s, τ) ⟨Metric.ball_subset_closedBall hs, Metric.ball_subset_closedBall hτ⟩
    have b2 := h3 τ hτ s (bd s hs).1 (bd s hs).2
    exact mul_le_mul b1 b2 (norm_nonneg _) ((norm_nonneg _).trans b1)
  have B3 : ∀ τ ∈ Metric.ball (0 : ℂ) (1 / (4 * ((d : ℝ) + 1))), ∃ g, Differentiable ℂ g ∧ ∀ s ∈ Metric.ball ((x₁ + 1 : ℝ) : ℂ) 1,
      g s = ContinuedLocalFunction l μ l' μ' m d W.2 w.2 Φ s τ := fun τ hτ => by
    have hτ' : ‖τ‖ < 1 / (4 * ((d : ℝ) + 1)) := by simpa using hτ
    have hτR : τ ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hr hτ
    obtain ⟨p, hp, ep⟩ := pad_mem hw (uT τ) Φ d hΦ
    obtain ⟨g, gd, ge⟩ := (hL (m + d) l μ α _ _ _ a (sm_exm_uT_of_norm_lt a' hτ')).1.1 W hW p hp
    rw [ep] at ge
    exact ⟨g, gd, fun s hs => (id_two (dF τ hτR) gd (fun s hs => (ge s hs).symm) s (bd s hs).1).symm⟩
  obtain ⟨G, g1, g2⟩ := hHar (ContinuedLocalFunction l μ l' μ' m d W.2 w.2 Φ) ((x₁ + 1 : ℝ) : ℂ) R (1 / (4 * ((d : ℝ) + 1))) (Ci * C) hd hr
    (fun s hs => (sl₁ s).differentiableOn.mul (h1 s (bd s hs).1))
    (fun τ hτ => ⟨(dF τ hτ).mono fun s hs => (bd s hs).1, B2 τ hτ⟩) B3
  refine ⟨G, x₁, g1, fun τ hτ => ⟨(g2 τ hτ).1, h2 τ hτ, fun s hs => ?_⟩⟩
  exact (id_ball (dF τ hτ) (g2 τ hτ).1 (fun s hs => ((g2 τ hτ).2 s hs).symm) s hs).symm
end CyclicBaseChange.I.ComplexArchimedeanExponents
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.ComplexArchimedeanExponents
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections GaussianPairInduction
open SymplecticTransfer (rt)
variable {n m : ℕ}
theorem emb_c (h : m ≤ n) : Continuous (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h : Gc m → Gc n) :=
  have c : Continuous fun g : Matrix (Fin m) (Fin m) ℂ => LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix n g := by unfold LocalHarmonicAnalysis.MirabolicRankinSelberg.upperLeftEmbedMatrix; fun_prop
  Units.continuous_iff.2 ⟨c.comp Units.continuous_val, c.comp Units.continuous_coe_inv⟩
theorem ab_le (t : Gc m) {a b : ℝ} {s δ : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) :
    ‖ab (dt t) (s - δ)‖ₑ ≤ ‖ab (dt t) ((a : ℂ) - δ)‖ₑ + ‖ab (dt t) ((b : ℂ) - δ)‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_norm, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_norm, ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_norm]
  have hX : 0 < ‖dt t‖ := norm_pos_iff.2 (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ t)
  have hd : (0 : ℝ) ≤ dk ℂ := by positivity
  simp only [Complex.sub_re, Complex.ofReal_re]
  have p1 := Real.rpow_nonneg hX.le (dk ℂ * (a - δ.re))
  have p2 := Real.rpow_nonneg hX.le (dk ℂ * (b - δ.re))
  rcases le_total 1 ‖dt t‖ with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (by gcongr : dk ℂ * (s.re - δ.re) ≤ dk ℂ * (b - δ.re))
    linarith
  · have := Real.rpow_le_rpow_of_exponent_ge hX h (by gcongr : dk ℂ * (a - δ.re) ≤ dk ℂ * (s.re - δ.re))
    linarith
theorem enorm_zetaIntegral_le_majorant_add (h : m ≤ n) {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) {W : Fn n} {w : Fn m} (cW : Continuous W) (cw : Continuous w) :
    ‖PsiM h s W w‖ₑ ≤ SM' h a W w + SM' h b W w := by
  have hm : Measurable fun t : Gc m => ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ab (dt t) ((a : ℂ) - ((n : ℂ) - m) / 2)‖ₑ :=
    (((cW.comp (emb_c h)).mul cw).mul (ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_cont _)).enorm.measurable
  unfold PsiM SM'
  rw [← lintegral_add_left hm]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
  simp only [enorm_mul]
  rw [← mul_add]
  gcongr
  exact ab_le t ha hb
theorem measurable_majorant_translate (hI : IwasawaMeasureFormula) (h : m ≤ n) (σ : ℝ) {W : Fn n} {w : Fn m} (cW : Continuous W) (cw : Continuous w) :
    Measurable fun z : Gc n => SM' h σ (rt z W) w := by
  have : SFinite (νS ℂ m) := (hI ℂ m).1
  unfold SM'
  have c : Continuous fun p : Gc n × Gc m => ‖rt p.1 W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h p.2) * w p.2 * ab (dt p.2) ((σ : ℂ) - ((n : ℂ) - m) / 2)‖ₑ := by
    simp only [rt]
    exact (((cW.comp (((emb_c h).comp continuous_snd).mul continuous_fst)).mul (cw.comp continuous_snd)).mul
      ((ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.ab_cont _).comp continuous_snd)).enorm
  exact c.measurable.lintegral_prod_right'
def TranslatedZetaIntegral (h : m ≤ n) (W : Fn n) (w : Fn m) (s : ℂ) (z : Gc n) : ℂ := PsiM h s (rt z W) w
def TranslatedZetaMajorant (h : m ≤ n) (x : ℝ) (W : Fn n) (w : Fn m) (σ : ℝ) (z : Gc n) : ℝ≥0∞ := SM' h σ (rt z W) w + SM' h (x + 1 / 2) (rt z W) w
theorem measurable_translatedZetaMajorant (hI : IwasawaMeasureFormula) (h : m ≤ n) (x σ : ℝ) {W : Fn n} {w : Fn m} (cW : Continuous W) (cw : Continuous w) : Measurable (TranslatedZetaMajorant h x W w σ) :=
  (measurable_majorant_translate hI h σ cW cw).add (measurable_majorant_translate hI h _ cW cw)
theorem integralRepresentation_translatedZetaIntegral (hI : IwasawaMeasureFormula) {h : m ≤ n} {W : Fn n} {w : Fn m} (cW : Continuous W) (cw : Continuous w) {x η ρ : ℝ} {P : ℂ → ℂ} (hη : 1 / 2 ≤ η)
    (raw : ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y) (X : Y → Gc n) (κ : Y → ℂ) (D H : Y → ℝ) (ρ' : ℝ), SFinite ν ∧
      Measurable X ∧ Measurable κ ∧ Measurable D ∧ Measurable H ∧ 0 ≤ ρ' ∧ ρ' ≤ ρ ∧ (∀ y, 0 < D y ∧ 1 ≤ H y ∧ hM (X y) ≤ H y) ∧
      (∀ s : ℂ, x < s.re → s.re ≤ x + η → P s = ∫ y, κ y * (D y : ℂ) ^ s * PsiM h s (rt (X y) W) w ∂ν) ∧
      ∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η →
        ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * SM' h σ (rt (X y) W) w ∂ν < ∞ ∧
        Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν) :
    Pd x η ρ P (TranslatedZetaIntegral h W w) (TranslatedZetaMajorant h x W w) hM := by
  obtain ⟨Y, mY, ν, X, κ, D, H, ρ', sf, mX, mκ, mD, mH, r0, r1, p, e, b⟩ := raw
  refine ⟨Y, mY, ν, X, κ, D, H, sf, mX, mκ, mD, mH, p, e, fun σ σ' hσ hσ' hd => ⟨?_, ?_⟩⟩
  · have A1 := (b σ σ' hσ hσ' hd).1
    have A2 := (b (x + 1 / 2) σ' (by linarith) (by linarith) hd).1
    have mB : Measurable fun y => ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * SM' h σ (rt (X y) W) w :=
      (ENNReal.measurable_ofReal.comp ((mκ.norm.mul (mD.pow_const _)).mul (mH.pow_const _))).mul ((measurable_majorant_translate hI h σ cW cw).comp mX)
    simp only [TranslatedZetaMajorant, mul_add]
    rw [lintegral_add_left mB]
    exact ENNReal.add_lt_top.2 ⟨A1, A2⟩
  · refine (b σ σ' hσ hσ' hd).2.mono' ((mκ.norm.mul (mD.pow_const _)).mul (mH.pow_const _)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have q := p y
    have n0 : 0 ≤ ‖κ y‖ * D y ^ σ' := by have := q.1; positivity
    have n1 : 0 ≤ H y := zero_le_one.trans q.2.1
    rw [Real.norm_of_nonneg (mul_nonneg n0 (Real.rpow_nonneg n1 _))]
    gcongr
    · exact q.2.1
theorem fin_sup {ι : Type} [Finite ι] (f : ι → ℝ) (h : ∀ i, f i < 1 / 2) : ∃ α : ℝ, 0 ≤ α ∧ α < 1 / 2 ∧ ∀ i, f i ≤ α := by
  rcases isEmpty_or_nonempty ι with e | e
  · exact ⟨0, le_rfl, by norm_num, fun i => isEmptyElim i⟩
  · obtain ⟨i, hi⟩ := Finite.exists_max f
    exact ⟨max 0 (f i), le_max_left _ _, max_lt (by norm_num) (h i), fun j => (hi j).trans (le_max_right _ _)⟩
theorem enorm_fprod {ι : Type} (T : Finset ι) (f : ι → ℂ) : ‖∏ i ∈ T, f i‖ₑ = ∏ i ∈ T, ‖f i‖ₑ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, enorm_mul, ih]
def TCη (c R : ℝ) (r : ℕ) (η : ℝ) : Prop := ∀ x ρ' : ℝ, 0 ≤ ρ' → ρ' ≤ c * (1 + η) → ∀ (Y : Type) [MeasurableSpace Y] (ν : Measure Y) (κ : Y → ℂ) (D H : Y → ℝ)
  (I : Y → ℂ → ℂ) (B : ℝ → Y → ℝ≥0∞) (C : ℝ), Measurable κ → Measurable D → Measurable H → (∀ σ, Measurable (B σ)) →
  (∀ s, Measurable (I · s)) → (∀ y, 0 < D y ∧ 1 ≤ H y ∧ Differentiable ℂ (I y) ∧ (∀ s : ℂ, ‖s - (x + 1)‖ ≤ R → ‖I y s‖ ≤ C * H y ^ r) ∧
    ∀ s : ℂ, ‖s - (x + 1)‖ ≤ 1 / 2 → ‖I y s‖ₑ ≤ B (x + 1 / 2) y + B (x + 3 / 2) y) →
  (∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η → ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * B σ y ∂ν < ∞ ∧
    Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν) →
  DifferentiableOn ℂ (fun s => ∫ y, κ y * (D y : ℂ) ^ s * I y s ∂ν) (Metric.ball (x + 1 : ℂ) 2) ∧
    ∀ s ∈ Metric.ball (x + 1 : ℂ) 2, Integrable (fun y => κ y * (D y : ℂ) ^ s * I y s) ν
theorem weighted_kernel_moment_consequence {c R₀ : ℝ} {r : ℕ} {η : ℝ} (hT : TCη c R₀ r η) {x ρ : ℝ} (z₀ : ℂ) (hz : z₀.re = 0) {C C₁ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ c * (1 + η))
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {κ : Y → ℂ} {D H : Y → ℝ} (mκ : Measurable κ) (mD : Measurable D) (mH : Measurable H)
    {Ip : Y → ℂ → ℂ} {Fc : ℂ → ℂ} {Mq : ℂ → Y → ℂ} {Bb : ℝ → Y → ℝ≥0∞} (hBm : ∀ σ, Measurable (Bb σ)) (hIm : ∀ s, Measurable (Ip · s))
    (hp : ∀ y, 0 < D y ∧ 1 ≤ H y) (hId : ∀ y, Differentiable ℂ (Ip y))
    (hIb : ∀ y s, ‖s - ((x + 1 : ℂ) + z₀)‖ ≤ R₀ → ‖Ip y s‖ ≤ C * H y ^ r)
    (hIe : ∀ y (s : ℂ), x < s.re → Ip y s = Fc s * Mq s y)
    (hFb : ∀ s, ‖s - ((x + 1 : ℂ) + z₀)‖ ≤ 1 / 2 → ‖Fc s‖ ≤ C₁)
    (hMb : ∀ y (s : ℂ), x + 1 / 2 ≤ s.re → s.re ≤ x + 3 / 2 → ‖Mq s y‖ₑ ≤ Bb (x + 3 / 2) y)
    (hInt : ∀ σ σ' : ℝ, x < σ → σ ≤ x + η → |σ' - x| ≤ η → ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * Bb σ y ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ)) ν) :
    ∃ J, DifferentiableOn ℂ J (Metric.ball ((x + 1 : ℂ) + z₀) 2) ∧ ∀ s : ℂ, x < s.re → J s = Fc s * ∫ y, κ y * (D y : ℂ) ^ s * Mq s y ∂ν := by
  have nk : ∀ y, ‖κ y * (D y : ℂ) ^ z₀‖ = ‖κ y‖ := fun y => by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp y).1, hz, Real.rpow_zero, mul_one]
  have mK : Measurable fun y => κ y * (D y : ℂ) ^ z₀ := mκ.mul ((Complex.measurable_ofReal.comp mD).pow_const _)
  have out := hT x ρ h0 h1 Y ν (fun y => κ y * (D y : ℂ) ^ z₀) D H (fun y s => Ip y (s + z₀)) (fun σ y => ENNReal.ofReal C₁ * Bb σ y) C mK mD mH
    (fun σ => (hBm σ).const_mul _) (fun s => hIm _) (fun y => ⟨(hp y).1, (hp y).2, (hId y).comp (differentiable_id.add_const _),
      fun s hs => hIb y _ (by rwa [add_sub_add_right_eq_sub]), fun s hs => ?_⟩) (fun σ σ' hσ hσ' hd => ⟨?_, ?_⟩)
  · refine ⟨fun s => ∫ y, κ y * (D y : ℂ) ^ z₀ * (D y : ℂ) ^ (s - z₀) * Ip y (s - z₀ + z₀) ∂ν, ?_, fun s hs => ?_⟩
    · refine out.1.comp (differentiable_id.sub_const _).differentiableOn fun s hs => ?_
      simp only [Metric.mem_ball, dist_eq_norm] at hs ⊢
      rwa [show s - z₀ - ((x : ℂ) + 1) = s - ((x + 1 : ℂ) + z₀) by ring]
    · rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hD : ((D y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hp y).1.ne'
      simp only [sub_add_cancel]
      rw [hIe y s hs, mul_assoc (κ y), ← Complex.cpow_add _ _ hD, add_sub_cancel]
      ring
  · have hd : ‖s - ((x : ℂ) + 1)‖ ≤ 1 / 2 := hs
    have hre := (Complex.abs_re_le_norm _).trans hd
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.one_re] at hre
    have := abs_le.1 hre
    have e : (s + z₀).re = s.re := by simp [hz]
    have l1 : x + 1 / 2 ≤ (s + z₀).re := by rw [e]; linarith [this.1]
    have l2 : (s + z₀).re ≤ x + 3 / 2 := by rw [e]; linarith [this.2]
    rw [hIe y _ (by linarith), enorm_mul]
    have f1 : ‖Fc (s + z₀)‖ₑ ≤ ENNReal.ofReal C₁ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hFb _ (by rwa [add_sub_add_right_eq_sub]))
    exact (mul_le_mul' f1 (hMb y _ l1 l2)).trans le_add_self
  · have := (hInt σ σ' hσ hσ' hd).1
    simp only [nk]
    have e : ∀ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * (ENNReal.ofReal C₁ * Bb σ y) =
        ENNReal.ofReal C₁ * (ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * Bb σ y) := fun y => mul_left_comm _ _ _
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top this
  · simp only [nk]
    exact (hInt σ σ' hσ hσ' hd).2
end CyclicBaseChange.I.ComplexArchimedeanExponents
end
end
