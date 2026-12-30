import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open MeasureTheory
open scoped ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteInfiniteSplitting

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]

theorem key (p : G →* G) (hp : Measurable p) (hpp : ∀ y, p (p y) = p y) (u β : G → ℝ≥0∞) (hu : Measurable u) (hβ : Measurable β)
    (hul : ∀ x y, u (p x * y) = u y) (hur : ∀ x y, u (y * p x) = u y) (hβp : ∀ y, β (p y) = β y)
    (f : G × G → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, ∫⁻ y, u z * β y * f (p z, (p y)⁻¹ * y) ∂μ ∂μ
      = (∫⁻ z, u z * β ((p z)⁻¹) ∂μ) * ∫⁻ y, f (p y, (p y)⁻¹ * y) ∂μ := by
  calc ∫⁻ z, ∫⁻ y, u z * β y * f (p z, (p y)⁻¹ * y) ∂μ ∂μ
      = ∫⁻ y, ∫⁻ z, u z * β y * f (p z, (p y)⁻¹ * y) ∂μ ∂μ :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
    _ = ∫⁻ y, ∫⁻ z, u z * β y * f (p z * p y, (p y)⁻¹ * y) ∂μ ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [← lintegral_mul_right_eq_self _ (p y)]
        simp only [hur, hpp, map_mul]
    _ = ∫⁻ z, ∫⁻ y, u z * β y * f (p z * p y, (p y)⁻¹ * y) ∂μ ∂μ :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
    _ = ∫⁻ z, ∫⁻ y, u z * β ((p z)⁻¹ * y) * f (p y, (p y)⁻¹ * y) ∂μ ∂μ := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_mul_left_eq_self (fun y => u z * β ((p z)⁻¹ * y) * f (p y, (p y)⁻¹ * y)) (p z)]
        refine lintegral_congr fun y => ?_
        simp only [hpp, map_mul, mul_inv_rev, inv_mul_cancel_left, mul_assoc]
    _ = ∫⁻ y, ∫⁻ z, u z * β ((p z)⁻¹ * y) * f (p y, (p y)⁻¹ * y) ∂μ ∂μ :=
        lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))
    _ = ∫⁻ y, (∫⁻ z, u z * β ((p z)⁻¹) ∂μ) * f (p y, (p y)⁻¹ * y) ∂μ := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _ (by fun_prop)]
        congr 1
        rw [← lintegral_mul_left_eq_self (fun z => u z * β ((p z)⁻¹)) ((p y)⁻¹)]
        refine lintegral_congr fun z => ?_
        have e1 : u ((p y)⁻¹ * z) = u z := by rw [← map_inv, hul]
        rw [e1, ← hβp ((p z)⁻¹ * y)]
        simp only [hpp, map_mul, map_inv, mul_inv_rev, inv_inv]
    _ = _ := lintegral_const_mul _ (by fun_prop)

theorem restr (s : Set G) (hs : MeasurableSet s) (F : G → ℝ≥0∞) :
    ∫⁻ z in s, F z ∂μ = ∫⁻ z, s.indicator 1 z * F z ∂μ := by
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ s <;> simp [hz]

theorem prodEq (p : G →* G) (hp : Measurable p) (hpp : ∀ y, p (p y) = p y) (K B : Set G) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hKl : ∀ x y, p x * y ∈ K ↔ y ∈ K) (hKr : ∀ x y, y * p x ∈ K ↔ y ∈ K) (hBp : ∀ y, p y ∈ B ↔ y ∈ B) :
    ((μ.restrict K).map p).prod ((μ.restrict B).map fun y => (p y)⁻¹ * y)
      = μ (K ∩ {z | (p z)⁻¹ ∈ B}) • μ.map fun y => (p y, (p y)⁻¹ * y) := by
  have hr : Measurable fun y : G => (p y)⁻¹ * y := by fun_prop
  have hΦ : Measurable fun y : G => (p y, (p y)⁻¹ * y) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_prod _ hf.aemeasurable, lintegral_smul_measure, lintegral_map hf hΦ, lintegral_map hf.lintegral_prod_right' hp]
  have h1 : ∀ a : G, ∫⁻ b, f (a, b) ∂((μ.restrict B).map fun y => (p y)⁻¹ * y) = ∫⁻ y, B.indicator 1 y * f (a, (p y)⁻¹ * y) ∂μ := by
    intro a
    have hfa : Measurable fun b : G => f (a, b) := hf.comp measurable_prodMk_left
    rw [lintegral_map hfa hr, restr μ B hB]
  simp only [h1]
  rw [restr μ K hK]
  have hu : Measurable (K.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hK
  have hβ : Measurable (B.indicator (1 : G → ℝ≥0∞)) := measurable_one.indicator hB
  have h2 := key μ p hp hpp (K.indicator 1) (B.indicator 1) hu hβ
    (fun x y => by by_cases h : y ∈ K <;> simp [h, hKl]) (fun x y => by by_cases h : y ∈ K <;> simp [h, hKr])
    (fun y => by by_cases h : y ∈ B <;> simp [h, hBp]) f hf
  have h3 : ∫⁻ z, K.indicator (1 : G → ℝ≥0∞) z * B.indicator (1 : G → ℝ≥0∞) ((p z)⁻¹) ∂μ = μ (K ∩ {z | (p z)⁻¹ ∈ B}) := by
    have hm : MeasurableSet (K ∩ {z | (p z)⁻¹ ∈ B}) := hK.inter (hp.inv hB)
    rw [← lintegral_indicator_one hm]
    refine lintegral_congr fun z => ?_
    by_cases h : z ∈ K <;> by_cases h' : (p z)⁻¹ ∈ B <;> simp [h, h']
  rw [h3] at h2
  rw [smul_eq_mul, ← h2]
  refine lintegral_congr fun z => ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  simp only [mul_assoc]

theorem split (p : G →* G) (hp : Measurable p) (hpp : ∀ y, p (p y) = p y) (K B : Set G) (hK : MeasurableSet K) (hB : MeasurableSet B)
    (hKl : ∀ x y, p x * y ∈ K ↔ y ∈ K) (hKr : ∀ x y, y * p x ∈ K ↔ y ∈ K) (hBp : ∀ y, p y ∈ B ↔ y ∈ B)
    (h0 : μ (K ∩ {z | (p z)⁻¹ ∈ B}) ≠ 0) (h1 : μ (K ∩ {z | (p z)⁻¹ ∈ B}) ≠ ⊤)
    (W g : G → ℂ) (hW : Measurable W) (hg : Measurable g) (hWi : ∀ x y, W (p x * y) = W y) :
    ∫ y, W y * g (p y) ∂μ = ((μ (K ∩ {z | (p z)⁻¹ ∈ B})).toReal⁻¹ : ℝ) * (∫ y in B, W y ∂μ) * ∫ y in K, g (p y) ∂μ := by
  have hr : Measurable fun y : G => (p y)⁻¹ * y := by fun_prop
  have hΦ : Measurable fun y : G => (p y, (p y)⁻¹ * y) := by fun_prop
  have hWr : ∀ y, W ((p y)⁻¹ * y) = W y := fun y => by rw [← map_inv, hWi]
  have hm := prodEq μ p hp hpp K B hK hB hKl hKr hBp
  set c := μ (K ∩ {z | (p z)⁻¹ ∈ B}) with hc
  have hm' : (μ.map fun y => (p y, (p y)⁻¹ * y)) = c⁻¹ • ((μ.restrict K).map p).prod ((μ.restrict B).map fun y => (p y)⁻¹ * y) := by
    rw [hm, smul_smul, ENNReal.inv_mul_cancel h0 h1, one_smul]
  have hF : Measurable fun ab : G × G => g ab.1 * W ab.2 := by fun_prop
  calc ∫ y, W y * g (p y) ∂μ = ∫ y, (fun ab : G × G => g ab.1 * W ab.2) (p y, (p y)⁻¹ * y) ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [hWr, mul_comm]
    _ = ∫ ab, g ab.1 * W ab.2 ∂(μ.map fun y => (p y, (p y)⁻¹ * y)) :=
        (integral_map hΦ.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
        rw [hm', integral_smul_measure, integral_prod_mul, integral_map hp.aemeasurable hg.aestronglyMeasurable,
          integral_map hr.aemeasurable hW.aestronglyMeasurable]
        simp only [hWr, ENNReal.toReal_inv, Complex.real_smul]
        ring

end GeneralLinearForms.Proofs₂.FiniteInfiniteSplitting
