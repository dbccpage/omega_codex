import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.ThetaValueEquivariance
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ComplexOrder ENNReal
noncomputable section
namespace ArtinGaloisProofs.ThetaIntegralHolomorphy
open ArtinGalois.Z ArtinGaloisProofs.StabilizerFiniteness
set_option linter.unusedSectionVars false

instance haar2 {N : ℕ} : (volume : Measure (Fin N → Fin N → ℝ)).IsAddHaarMeasure := by
  show (Measure.pi fun _ => (volume : Measure (Fin N → ℝ))).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure _

instance haar3 {N : ℕ} (Φ : Type) [Fintype Φ] : (volume : Measure (Φ → Fin N → Fin N → ℝ)).IsAddHaarMeasure := by
  show (Measure.pi fun _ => (volume : Measure (Fin N → Fin N → ℝ))).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure _

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

instance measurableSingletonClass_quotient : MeasurableSingletonClass (FiniteAdelicGeneralLinear₂ K N ⧸ X.U) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def NormDetJacobianFactor (g : GL (Fin N) K) : ℝ≥0∞ := ENNReal.ofReal (|(Algebra.norm ℚ g.val.det : ℚ)| ^ N)

lemma normDetJacobianFactor_mul (g h : GL (Fin N) K) : NormDetJacobianFactor (N := N) (g * h) = NormDetJacobianFactor g * NormDetJacobianFactor h := by
  simp only [NormDetJacobianFactor, Units.val_mul, det_mul, map_mul, abs_mul, mul_pow, Rat.cast_mul]
  exact ENNReal.ofReal_mul (by positivity)

lemma jacobian_Jg_ne_top (g : GL (Fin N) K) : NormDetJacobianFactor (N := N) g ≠ ∞ := ENNReal.ofReal_ne_top

lemma quo' (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (F : X.Z → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z in {z : X.Z | z.1 ∈ X.cone}, F z ∂X.μ = ∫⁻ z in D, ∑' g, NormDetJacobianFactor g * F (mv X g z) ∂X.μ :=
  hL K N X D hD F hF

theorem cmp (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (G : X.Z → ℝ≥0∞) (hG : Measurable G) {E : Set X.Z}
    (hE : MeasurableSet E) (hEc : ∀ z ∈ E, z.1 ∈ X.cone)
    (hinv : ∀ g : GL (Fin N) K, ∀ z : X.Z, z.1 ∈ X.cone → G z = NormDetJacobianFactor g * G (mv X g z))
    (hsupp : ∀ z ∈ D, G z ≠ 0 → ∃ g, mv X g z ∈ E) : ∫⁻ z in D, G z ∂X.μ ≤ ∫⁻ z in E, G z ∂X.μ := by
  have hq := quo' X hL hD (E.indicator G) (hG.indicator hE)
  have hl : ∫⁻ z in {z : X.Z | z.1 ∈ X.cone}, E.indicator G z ∂X.μ = ∫⁻ z in E, G z ∂X.μ := by
    rw [lintegral_indicator hE, Measure.restrict_restrict hE]
    congr 2
    exact Set.inter_eq_left.mpr fun z hz => hEc z hz
  rw [← hl, hq]
  refine lintegral_mono_ae ((ae_restrict_iff' hD.1).2 (Filter.Eventually.of_forall fun z hz => ?_))
  by_cases h0 : G z = 0
  · simp [h0]
  obtain ⟨g, hg⟩ := hsupp z hz h0
  calc G z = NormDetJacobianFactor g * G (mv X g z) := hinv g z (hD.2.1 z hz)
    _ = NormDetJacobianFactor g * E.indicator G (mv X g z) := by rw [Set.indicator_of_mem hg]
    _ ≤ ∑' g, NormDetJacobianFactor g * E.indicator G (mv X g z) := ENNReal.le_tsum (f := fun g => NormDetJacobianFactor g * E.indicator G (mv X g z)) g

lemma actLinearMap_mul (g h : GL (Fin N) K) : actLinearMap₃ X (g * h) = actLinearMap₃ X g ∘ₗ actLinearMap₃ X h :=
  LinearMap.ext fun x => by simp only [LinearMap.comp_apply, actLinearMap_apply, act_mul]

lemma det_actLinearMap_inv_mul (g : GL (Fin N) K) : LinearMap.det (actLinearMap₃ X g⁻¹) * LinearMap.det (actLinearMap₃ X g) = 1 := by
  rw [← LinearMap.det_comp, ← actLinearMap_mul, inv_mul_cancel]
  have : actLinearMap₃ X 1 = LinearMap.id := LinearMap.ext fun x => by rw [actLinearMap_apply, act_one]; rfl
  rw [this, LinearMap.det_id]

lemma det_actLinearMap_ne_zero (g : GL (Fin N) K) : LinearMap.det (actLinearMap₃ X g) ≠ 0 := fun h => by
  simpa [h] using det_actLinearMap_inv_mul X g

lemma one_cone : (fun (_ : X.Φ) (a b : Fin N) => if a = b then (1 : ℝ) else 0) ∈ X.cone := fun σ => by
  have : hm (fun a b : Fin N => if a = b then (1 : ℝ) else 0) = 1 := by
    ext a b
    simp only [hermitianMatrix_apply, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [this]; exact Matrix.PosDef.one

lemma lint_box {T : Set X.H} (hT : MeasurableSet T) (hTc : T ⊆ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∫⁻ z in {z : X.Z | z.1 ∈ X.cone}, (T ×ˢ {q}).indicator 1 z ∂X.μ = volume T := by
  haveI := countable_ga_quotient X
  have hm : MeasurableSet (T ×ˢ ({q} : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U))) := hT.prod (MeasurableSpace.measurableSet_top)
  rw [lintegral_indicator_one hm, Measure.restrict_apply hm]
  have : T ×ˢ ({q} : Set (FiniteAdelicGeneralLinear₂ K N ⧸ X.U)) ∩ {z : X.Z | z.1 ∈ X.cone} = T ×ˢ {q} :=
    Set.inter_eq_left.mpr fun z hz => hTc hz.1
  rw [this, Setup.μ, Measure.prod_prod, Measure.count_singleton, mul_one]

lemma Jg_inv_eq_ofReal_abs_inv_det (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (h : GL (Fin N) K) {B : Set X.H} (hBo : IsOpen B)
    (hBc : B ⊆ X.cone) (hV0 : volume B ≠ 0) (hVt : volume B ≠ ∞) :
    NormDetJacobianFactor h⁻¹ = ENNReal.ofReal |(LinearMap.det (actLinearMap₃ X h))⁻¹| := by
  have hBm := hBo.measurableSet
  have hm0 : Measurable ((B ×ˢ ({(QuotientGroup.mk 1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)} : Set _)).indicator (1 : X.Z → ℝ≥0∞)) :=
    measurable_one.indicator (hBm.prod MeasurableSpace.measurableSet_top)
  have hq1 := quo' X hL hD _ hm0
  rw [lint_box X hBm hBc] at hq1
  have hBm' : MeasurableSet (actLinearMap₃ X h ⁻¹' B) :=
    hBm.preimage (actLinearMap₃ X h).continuous_of_finiteDimensional.measurable
  have hm1 : Measurable (((actLinearMap₃ X h ⁻¹' B) ×ˢ {(iK K N h)⁻¹ • (QuotientGroup.mk 1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)}).indicator
      (1 : X.Z → ℝ≥0∞)) := measurable_one.indicator (hBm'.prod MeasurableSpace.measurableSet_top)
  have hq2 := quo' X hL hD _ hm1
  rw [lint_box X hBm' (fun x hx => (act_cone_iff X h).1 (hBc hx)),
    Measure.addHaar_preimage_linearMap _ (det_actLinearMap_ne_zero X h)] at hq2
  have hpre : ∀ w : X.Z, ((actLinearMap₃ X h ⁻¹' B) ×ˢ {(iK K N h)⁻¹ • (QuotientGroup.mk 1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)}).indicator
      (1 : X.Z → ℝ≥0∞) w = (B ×ˢ ({(QuotientGroup.mk 1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)} : Set _)).indicator 1 (mv X h w) := fun w => by
    simp only [mv, Set.indicator, Set.mem_prod, Set.mem_singleton_iff, Set.mem_preimage, actLinearMap_apply,
      ← smul_eq_iff_eq_inv_smul, Pi.one_apply]
  have hsum : ∀ z : X.Z, (∑' g : GL (Fin N) K, NormDetJacobianFactor g *
      ((actLinearMap₃ X h ⁻¹' B) ×ˢ {(iK K N h)⁻¹ • (QuotientGroup.mk 1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)}).indicator 1 (mv X g z)) =
      NormDetJacobianFactor h⁻¹ * ∑' g : GL (Fin N) K, NormDetJacobianFactor g *
        (B ×ˢ ({(QuotientGroup.mk 1 : FiniteAdelicGeneralLinear₂ K N ⧸ X.U)} : Set _)).indicator 1 (mv X g z) := fun z => by
    conv_rhs => rw [← ENNReal.tsum_mul_left, ← (Equiv.mulLeft h).tsum_eq]
    refine tsum_congr fun g => ?_
    simp only [Equiv.coe_mulLeft, hpre, ← mv_mul]
    rw [← mul_assoc, ← normDetJacobianFactor_mul, inv_mul_cancel_left]
  simp only [hsum] at hq2
  rw [lintegral_const_mul' _ _ (jacobian_Jg_ne_top _), ← hq1] at hq2
  exact ((ENNReal.mul_left_inj hV0 hVt).1 hq2).symm

theorem Jg_eq_ofReal_abs_det (hL : QuotientUnfoldingLintegral) {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) (g : GL (Fin N) K) :
    NormDetJacobianFactor g = ENNReal.ofReal |LinearMap.det (actLinearMap₃ X g)| := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (cone_open X) _ (one_cone X)
  have h := Jg_inv_eq_ofReal_abs_inv_det X hL hD g⁻¹ Metric.isOpen_ball hball (Metric.measure_ball_pos volume _ hr).ne'
    measure_ball_lt_top.ne
  rw [inv_inv] at h
  rw [h, eq_inv_of_mul_eq_one_left (det_actLinearMap_inv_mul X g), inv_inv]

end ArtinGaloisProofs.ThetaIntegralHolomorphy
