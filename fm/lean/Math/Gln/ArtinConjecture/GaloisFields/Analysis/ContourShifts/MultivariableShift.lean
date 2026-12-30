import Gln.ArtinConjecture.GaloisFields.Analysis.ContourShifts.KernelOnLine
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Analysis.IntegralEstimates.RectangleResidue
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial Topology
noncomputable section
namespace ArtinGaloisProofs.PairingLineShift
open ArtinGalois.AW ArtinGalois.BadPairingLineShift

variable {h : ℕ}

def G1 (K : (Fin h → ℝ) → ℂ) (g : (Fin h → ℂ) → (Fin h → ℂ) → ℂ) (b : ℝ) (z : Fin h → ℂ) : ℂ :=
  ∫ t, K t * g z (ln b t)

section
variable (A : Finset (Fin h)) {a b C M Bd : ℝ} {K : (Fin h → ℝ) → ℂ}
  {g : (Fin h → ℂ) → (Fin h → ℂ) → ℂ}
  (hab : a ≤ b) (hC : 0 ≤ C) (hBd : 0 ≤ Bd) (hK : Continuous K)
  (hKb : ∀ t, ‖K t‖ * ∏ k, (1 + ‖ln b t k‖) ^ C ≤ M * ∏ k, (1 + t k ^ 2)⁻¹)
  (hgc : ContinuousOn (fun z : (Fin h → ℂ) × (Fin h → ℂ) => g z.1 z.2) (StripLineRegion A a b ×ˢ StripLineRegion ∅ a b))
  (hgb : ∀ z ∈ StripLineRegion A a b, ∀ z' ∈ StripLineRegion ∅ a b,
    ‖g z z'‖ ≤ Bd * (∏ k, (1 + ‖z k‖) ^ C) * ∏ k, (1 + ‖z' k‖) ^ C)

include hab hK hgc in
theorem meas {z : Fin h → ℂ} (hz : z ∈ StripLineRegion A a b) :
    AEStronglyMeasurable (fun t => K t * g z (ln b t)) volume :=
  (hK.mul (hgc.comp_continuous (continuous_const.prodMk (continuous_linePoint₂ b))
    fun t => ⟨hz, line_mem_region a b hab ∅ t⟩)).aestronglyMeasurable

include hab hBd hKb hgb in
theorem bd {z : Fin h → ℂ} (hz : z ∈ StripLineRegion A a b) {P : ℝ}
    (hP : ∏ k, (1 + ‖z k‖) ^ C ≤ P) (t : Fin h → ℝ) :
    ‖K t * g z (ln b t)‖ ≤ Bd * P * (M * ∏ k, (1 + t k ^ 2)⁻¹) := by
  rw [norm_mul]
  have h0 : (0 : ℝ) ≤ ∏ k, (1 + ‖z k‖) ^ C := Finset.prod_nonneg fun k _ => by positivity
  calc ‖K t‖ * ‖g z (ln b t)‖
      ≤ ‖K t‖ * (Bd * (∏ k, (1 + ‖z k‖) ^ C) * ∏ k, (1 + ‖ln b t k‖) ^ C) :=
        mul_le_mul_of_nonneg_left (hgb z hz _ (line_mem_region a b hab ∅ t)) (norm_nonneg _)
    _ = Bd * (∏ k, (1 + ‖z k‖) ^ C) * (‖K t‖ * ∏ k, (1 + ‖ln b t k‖) ^ C) := by ring
    _ ≤ Bd * P * (M * ∏ k, (1 + t k ^ 2)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hP hBd) (hKb t)
          (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => by positivity))
          (mul_nonneg hBd (h0.trans hP))

include hab hC hBd hK hKb hgc hgb in
theorem continuousOn_G1 : ContinuousOn (G1 K g b) (StripLineRegion A a b) := by
  intro z₀ hz₀
  set P := (∏ k, (1 + ‖z₀ k‖) ^ C) + 1 with hP
  have hcont : Continuous fun z : Fin h → ℂ => ∏ k, (1 + ‖z k‖) ^ C :=
    continuous_finsetProd _ fun k _ => Continuous.rpow_const (by fun_prop) fun _ => Or.inr hC
  have hint : Integrable fun t : Fin h → ℝ => Bd * P * (M * ∏ k, (1 + t k ^ 2)⁻¹) :=
    (ArtinGaloisProofs.DeterminantLineShift.integrable_prod_inv_one_add_sq.const_mul M).const_mul (Bd * P)
  change ContinuousWithinAt (fun z => ∫ t, K t * g z (ln b t)) (StripLineRegion A a b) z₀
  refine continuousWithinAt_of_dominated (F := fun z t => K t * g z (ln b t))
    (bound := fun t => Bd * P * (M * ∏ k, (1 + t k ^ 2)⁻¹)) ?_ ?_ hint (ae_of_all _ fun t => ?_)
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact meas A hab hK hgc hz
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hcont.tendsto z₀).eventually_le_const (by linarith : _ < P))] with z hz hzP
    exact ae_of_all _ fun t => bd A hab hBd hKb hgb hz hzP t
  · have h1 : ContinuousOn (fun z : Fin h → ℂ => (z, ln b t)) (StripLineRegion A a b) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have h2 : ContinuousOn (fun z : Fin h → ℂ => g z (ln b t)) (StripLineRegion A a b) :=
      ContinuousOn.comp (g := fun z : (Fin h → ℂ) × (Fin h → ℂ) => g z.1 z.2) hgc h1
        fun z hz => ⟨hz, line_mem_region a b hab ∅ t⟩
    exact (continuousWithinAt_const (b := K t)).mul (h2 z₀ hz₀)

include hab hC hBd hK hKb hgc hgb in
theorem differentiableOn_G1_update
    (hgd : ∀ z ∈ StripLineRegion A a b, ∀ z' ∈ StripLineRegion ∅ a b, ∀ k ∈ A,
      DifferentiableOn ℂ (fun w => g (Function.update z k w) z') {w | a < w.re ∧ w.re < b})
    {z : Fin h → ℂ} (hz : z ∈ StripLineRegion A a b) {k : Fin h} (hk : k ∈ A) :
    DifferentiableOn ℂ (fun w => G1 K g b (Function.update z k w)) {w | a < w.re ∧ w.re < b} := by
  intro w₀ hw₀
  have ho : IsOpen {w : ℂ | a < w.re ∧ w.re < b} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho w₀ hw₀
  have hsub : Metric.closedBall w₀ (2 * (δ / 4)) ⊆ {w : ℂ | a < w.re ∧ w.re < b} :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hmem : ∀ w ∈ Metric.closedBall w₀ (2 * (δ / 4)), Function.update z k w ∈ StripLineRegion A a b := by
    intro w hw l
    rcases eq_or_ne l k with rfl | hl
    · simp [hk, (hsub hw).1.le, (hsub hw).2.le]
    · simpa [hl] using hz l
  set P := ∏ l, (1 + ‖z l‖ + ‖w₀‖ + δ) ^ C with hP
  refine (hasDerivAt_param (fun w t => K t * g (Function.update z k w) (ln b t)) w₀
    (by linarith : 0 < δ / 4) (fun t => Bd * P * (M * ∏ l, (1 + t l ^ 2)⁻¹))
    ((ArtinGaloisProofs.DeterminantLineShift.integrable_prod_inv_one_add_sq.const_mul M).const_mul _)
    (fun w hw => meas A hab hK hgc (hmem w hw))
    ?_
    fun t => ((hgd z hz _ (line_mem_region a b hab ∅ t) k hk).mono hsub).const_mul _).differentiableWithinAt
  intro t w hw
  refine bd A hab hBd hKb hgb (hmem w hw) ?_ t
  refine Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
  refine Real.rpow_le_rpow (by positivity) ?_ hC
  rcases eq_or_ne l k with rfl | hl
  · have h1 : ‖w - w₀‖ ≤ 2 * (δ / 4) := mem_closedBall_iff_norm.mp hw
    have h2 := norm_le_norm_add_norm_sub' w w₀
    rw [Function.update_self]
    linarith [norm_nonneg (z l)]
  · rw [Function.update_of_ne hl]
    linarith [norm_nonneg w₀]

end

end ArtinGaloisProofs.PairingLineShift

namespace ArtinGalois.BadPairingLineShift
open ArtinGaloisProofs.PairingLineShift ArtinGalois.AW

theorem dMove_holds : TwoBlockContourShift := by
  intro h d r C hC0 hC
  obtain ⟨K, hZ⟩ := ArtinGalois.MeanValueTheory.zMove_holds ArtinGalois.MeanValueTheory.vShift_holds vandermonde_det_claim h d r C hC0 hC
  refine ⟨K * K, ?_⟩
  intro vdm a b Bd j p p' η η' F G hvd ha hab hb1 hj hp hdeg hp' hdeg' hη hG
  have hb0 : 0 ≤ b := ha.trans hab
  have hη1 := fun k => (hη k).1
  have hη2 := fun k => (hη k).2
  have hBd : 0 ≤ Bd := by
    have h0 := (hG ∅ ∅).2.1 _ (line_mem_region a b hab ∅ 0) _ (line_mem_region a b hab ∅ 0)
    have hp0 : 0 < ∏ k : Fin h, (1 + ‖ln b 0 k‖) ^ C := Finset.prod_pos fun _ _ => by positivity
    exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) hp0) hp0
  set E := Real.exp (a * j * h + (b - a) * j * d) with hE
  set G₁ := fun A => G1 (kp vdm η' b j) (G A ∅) b with hG₁
  have hkp := continuous_kernelOnLine vdm hη2 b j
  have hkb := norm_kernelOnLine_mul_le hC hb0 hb1 hj vdm hη2
  have inner : ∀ A, ∀ z ∈ StripLineRegion A a b, ‖G₁ A z‖ ≤ K * (Bd * ∏ k, (1 + ‖z k‖) ^ C) * E := by
    intro A z hz
    exact hZ vdm a b (Bd * ∏ k, (1 + ‖z k‖) ^ C) j p' η' (G A ∅ z) (fun A' => G A A' z)
      hvd ha hab hb1 hj hp' hdeg' hη2 fun A' =>
      ⟨(hG A A').1.comp (continuousOn_const.prodMk continuousOn_id) fun z' hz' => ⟨hz, hz'⟩,
        fun z' hz' => (hG A A').2.1 z hz z' hz',
        fun z' hz' k hk => ((hG A A').2.2.1 z hz z' hz').2 k hk,
        fun z' hz' => (hG A A').2.2.2.2 z hz z' hz'⟩
  have outer := hZ vdm a b (K * Bd * E) j p η (fun z => ∫ t, kp vdm η' b j t * F z (ln b t)) G₁
    hvd ha hab hb1 hj hp hdeg hη1 fun A =>
    ⟨continuousOn_G1 A hab hC0 hBd hkp hkb (hG A ∅).1 (hG A ∅).2.1,
      fun z hz => (inner A z hz).trans (le_of_eq (by ring)),
      fun z hz k hk => differentiableOn_G1_update A hab hC0 hBd hkp hkb (hG A ∅).1 (hG A ∅).2.1
        (fun z hz z' hz' k hk => ((hG A ∅).2.2.1 z hz z' hz').1 k hk) hz hk,
      fun z hz => by
        rw [hG₁, ← integral_mul_const]
        refine integral_congr_ae (ae_of_all _ fun t => ?_)
        simp only [(hG A ∅).2.2.2.1 z (ln b t) hz (fun k => by simp [ln])]
        ring⟩
  have hF : ∀ s t, G ∅ ∅ (ln b s) (ln b t) = F (ln b s) (ln b t) := fun s t => by
    rw [(hG ∅ ∅).2.2.2.1 _ _ (fun k => by simp [ln]) (fun k => by simp [ln])]
    simp
  have hI : Integrable (fun t : (Fin h → ℝ) × (Fin h → ℝ) =>
      kp vdm η b j t.1 * kp vdm η' b j t.2 * F (ln b t.1) (ln b t.2)) (volume.prod volume) := by
    refine ((ArtinGaloisProofs.DeterminantLineShift.integrable_prod_inv_one_add_sq.const_mul (Bd * KernelBoundConstant h r j)).mul_prod
      (ArtinGaloisProofs.DeterminantLineShift.integrable_prod_inv_one_add_sq.const_mul (KernelBoundConstant h r j))).mono'
      (Continuous.aestronglyMeasurable ?_) (ae_of_all _ fun t => ?_)
    · simp only [← hF]
      exact (((continuous_kernelOnLine vdm hη1 b j).comp continuous_fst).mul (hkp.comp continuous_snd)).mul
        ((hG ∅ ∅).1.comp_continuous (((continuous_linePoint₂ b).comp continuous_fst).prodMk
          ((continuous_linePoint₂ b).comp continuous_snd))
          fun t => ⟨line_mem_region a b hab ∅ t.1, line_mem_region a b hab ∅ t.2⟩)
    · rw [← hF, norm_mul, norm_mul]
      refine (mul_le_mul_of_nonneg_left ((hG ∅ ∅).2.1 _ (line_mem_region a b hab ∅ t.1) _
        (line_mem_region a b hab ∅ t.2)) (by positivity)).trans ?_
      calc _ = Bd * ((‖kp vdm η b j t.1‖ * ∏ k, (1 + ‖ln b t.1 k‖) ^ C) *
            (‖kp vdm η' b j t.2‖ * ∏ k, (1 + ‖ln b t.2 k‖) ^ C)) := by ring
        _ ≤ Bd * ((KernelBoundConstant h r j * ∏ k, (1 + t.1 k ^ 2)⁻¹) * (KernelBoundConstant h r j * ∏ k, (1 + t.2 k ^ 2)⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (norm_kernelOnLine_mul_le hC hb0 hb1 hj vdm hη1 t.1) (hkb t.2)
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun k _ => by positivity))
            (mul_nonneg (kernelBoundConstant_nonneg h r j) (Finset.prod_nonneg fun k _ => by positivity))) hBd
        _ = _ := by ring
  refine le_trans (le_of_eq ?_) (outer.trans (le_of_eq ?_))
  · congr 1
    rw [Measure.volume_eq_prod]
    refine (integral_prod _ hI).trans ?_
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [mul_assoc]
    rw [integral_const_mul]
    simp only [kp, ln, mul_assoc]
    rfl
  · have e : Real.exp (2 * (a * j * h + (b - a) * j * d)) = E * E := by
      rw [hE, ← Real.exp_add, two_mul]
    rw [e, hE]
    ring

end ArtinGalois.BadPairingLineShift
