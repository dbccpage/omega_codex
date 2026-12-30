import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.UnitaryGroup
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section

namespace ArtinGaloisProofs.DerivativeWordDecay

def clmOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] E) :
    E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap f

theorem int_hasFDeriv {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Y → E →L[ℝ] E} (hL : Continuous L) {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ y, ∀ x ∈ U, L y x ∈ V) {a : E → ℂ} {c : Y → ℂ} (ha : ContDiffOn ℝ ∞ a V) (hc : Continuous c)
    (x : E) (hx : x ∈ U) :
      HasFDerivAt (fun x => ∫ y, a (L y x) * c y ∂μ) (∫ y, c y • (fderiv ℝ a (L y x)).comp (L y) ∂μ) x ∧
      Continuous fun y => c y • (fderiv ℝ a (L y x)).comp (L y) := by
  have cL : Continuous fun p : E × Y => L p.2 p.1 := (hL.comp continuous_snd).clm_apply continuous_fst
  have intg : ∀ {F : Type} [NormedAddCommGroup F] {g : Y → F}, Continuous g → Integrable g μ := fun hg =>
    integrableOn_univ.1 (hg.continuousOn.integrableOn_compact isCompact_univ)
  have cV : ∀ {F : Type} [TopologicalSpace F] {g : E → F}, ContinuousOn g V → ∀ x ∈ U,
      Continuous fun y => g (L y x) := fun hg x hx =>
    hg.comp_continuous (hL.clm_apply continuous_const) (fun y => hUV y x hx)
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hx
  have hK : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (by linarith)).trans hrU
  have cfa : ContinuousOn (fderiv ℝ a) V := ha.continuousOn_fderiv_of_isOpen hV (by simp)
  have cF : ContinuousOn (fun p : E × Y => c p.2 • (fderiv ℝ a (L p.2 p.1)).comp (L p.2)) (U ×ˢ Set.univ) :=
    (hc.comp continuous_snd).continuousOn.smul
      ((cfa.comp cL.continuousOn fun p hp => hUV p.2 p.1 hp.1).clm_comp (hL.comp continuous_snd).continuousOn)
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x (r / 2)).prod isCompact_univ).exists_bound_of_continuousOn
    (cF.mono (Set.prod_mono hK subset_rfl))
  have cFx : ∀ x' ∈ U, Continuous fun y => c y • (fderiv ℝ a (L y x')).comp (L y) := fun x' hx' =>
    continuousOn_univ.1 (cF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y _ => ⟨hx', trivial⟩)
  have cG : ∀ x' ∈ U, Continuous fun y => a (L y x') * c y := fun x' hx' => (cV ha.continuousOn x' hx').mul hc
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (bound := fun _ => C)
    (F' := fun x y => c y • (fderiv ℝ a (L y x)).comp (L y)) (Metric.ball_mem_nhds x (half_pos hr))
    ?_ ?_ ?_ ?_ ?_ ?_, cFx x hx⟩
  · filter_upwards [hU.mem_nhds hx] with x' hx' using (intg (cG x' hx')).aestronglyMeasurable
  · exact intg (cG x hx)
  · exact (intg (cFx x hx)).aestronglyMeasurable
  · exact .of_forall fun y x' hx' => hC (x', y) ⟨Metric.ball_subset_closedBall hx', trivial⟩
  · exact integrable_const C
  · refine .of_forall fun y x' hx' => ?_
    have hx'U : x' ∈ U := hrU (Metric.ball_subset_ball (by linarith) hx')
    exact (((ha.differentiableOn (by simp)).differentiableAt
      (hV.mem_nhds (hUV y x' hx'U))).hasFDerivAt.comp x' (L y).hasFDerivAt).mul_const (c y)

theorem contDiffOn_parametric_integral₂ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (μ : Measure Y) [IsFiniteMeasure μ]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Y → E →L[ℝ] E} (hL : Continuous L) {U V : Set E} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ y, ∀ x ∈ U, L y x ∈ V) (m : ℕ) :
    ∀ {a : E → ℂ} {c : Y → ℂ}, ContDiffOn ℝ ∞ a V → Continuous c →
      ContDiffOn ℝ m (fun x => ∫ y, a (L y x) * c y ∂μ) U := by
  have intg : ∀ {F : Type} [NormedAddCommGroup F] {g : Y → F}, Continuous g → Integrable g μ := fun hg =>
    integrableOn_univ.1 (hg.continuousOn.integrableOn_compact isCompact_univ)
  have cV : ∀ {F : Type} [TopologicalSpace F] {g : E → F}, ContinuousOn g V → ∀ x ∈ U,
      Continuous fun y => g (L y x) := fun hg x hx =>
    hg.comp_continuous (hL.clm_apply continuous_const) (fun y => hUV y x hx)
  have key := fun {a : E → ℂ} {c : Y → ℂ} (ha : ContDiffOn ℝ ∞ a V) (hc : Continuous c) (x : E) (hx : x ∈ U) =>
    int_hasFDeriv μ hL hU hV hUV ha hc x hx
  induction m with
  | zero =>
    intro a c ha hc
    exact contDiffOn_zero.2 fun x hx => (key ha hc x hx).1.continuousAt.continuousWithinAt
  | succ m ih =>
    intro a c ha hc
    let b := Module.finBasis ℝ E
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun x hx => (key ha hc x hx).1.differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    refine contDiffOn_clm_apply.2 fun z => ?_
    have cc : ∀ i, Continuous fun y => ((b.repr (L y z) i : ℝ) : ℂ) * c y := fun i =>
      (Complex.continuous_ofReal.comp ((b.coord i).continuous_of_finiteDimensional.comp
        (hL.clm_apply continuous_const))).mul hc
    have da : ∀ i, ContDiffOn ℝ ∞ (fun x => fderiv ℝ a x (b i)) V := fun i =>
      (ha.fderiv_of_isOpen hV (by simp)).clm_apply contDiffOn_const
    refine (ContDiffOn.sum (s := Finset.univ) fun i _ => ih (da i) (cc i)).congr fun x hx => ?_
    rw [(key ha hc x hx).1.fderiv, ContinuousLinearMap.integral_apply (intg (key ha hc x hx).2),
      ← integral_finsetSum (f := fun i y => fderiv ℝ a (L y x) (b i) * (((b.repr (L y z) i : ℝ) : ℂ) * c y)) _
        fun i _ => intg ((cV (da i).continuousOn x hx).mul (cc i))]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    conv_lhs => rw [← b.sum_repr (L y z)]
    simp only [map_sum, map_smul, Finset.mul_sum, Complex.real_smul]
    exact Finset.sum_congr rfl fun i _ => by ring

end ArtinGaloisProofs.DerivativeWordDecay
