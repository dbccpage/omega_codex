import Gln.AbcConjecture.NumberFields.Torelli.Curve.Integral.Measure

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {P : S.C} {a b h k : S.C → ℂ} {p q : ℤ}

theorem integralB_openEmb (hψ : S.Param ψ U) : Topology.IsOpenEmbedding (U.restrict ψ) := by
  refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_restrict.1 hψ.cont)
    (fun x y e => Subtype.ext (hψ.inj x.2 y.2 e)) ?_
  intro W hW
  have h1 : IsOpen ((↑) '' W : Set ℂ) := hψ.isOpen.isOpenMap_subtype_val W hW
  have h2 : (U.restrict ψ) '' W = ψ '' ((↑) '' W) := by rw [image_image]; rfl
  rw [h2]
  exact (hψ.mono h1 (Subtype.coe_image_subset U W)).isOpen_image

theorem integralB_measEmb (hψ : S.Param ψ U) : MeasurableEmbedding (U.restrict ψ) :=
  (integralB_openEmb hψ).measurableEmbedding

theorem Param.measurableSet_image (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U) :
    MeasurableSet (ψ '' V) := by
  have : ψ '' V = (U.restrict ψ) '' ((↑) ⁻¹' V : Set U) := by
    ext P; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨⟨z, hs hz⟩, hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  rw [this]
  exact (integralB_measEmb hψ).measurableSet_image.2 (measurable_subtype_coe hV)

theorem integralB_meas_pre (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U)
    {X : Set S.C} (hX : MeasurableSet X) : MeasurableSet (V ∩ ψ ⁻¹' X) := by
  classical
  have hm : Measurable (U.piecewise ψ fun _ => ψ 0) :=
    ContinuousOn.measurable_piecewise hψ.cont continuousOn_const hψ.isOpen.measurableSet
  have : V ∩ ψ ⁻¹' X = V ∩ (U.piecewise ψ fun _ => ψ 0) ⁻¹' X := by
    ext z; simp only [mem_inter_iff, mem_preimage]
    constructor <;> rintro ⟨hz, h⟩ <;> refine ⟨hz, ?_⟩ <;> simpa [Set.piecewise, hs hz] using h
  rw [this]; exact hV.inter (hm hX)

theorem integralB_jac (hψ : S.Param ψ U) {z : ℂ} (hz : z ∈ U) {Q : S.C}
    (hQ : ψ z ∈ (chartAt ℂ Q).source) :
    S.jac ψ z = S.jac (S.loc Q) (chartAt ℂ Q (ψ z)) * deriv (chartAt ℂ Q ∘ ψ) z := by
  have hd : DifferentiableAt ℂ (chartAt ℂ Q ∘ ψ) z := (hψ.analyticAt_chart_comp_param hz hQ).differentiableAt
  have hc : ContinuousAt ψ z := hψ.cont.continuousAt (hψ.isOpen.mem_nhds hz)
  calc S.jac ψ z = S.jac (S.loc Q ∘ (chartAt ℂ Q ∘ ψ)) z := by
        refine integralA_jac_congr ?_
        filter_upwards [hc.preimage_mem_nhds ((chartAt ℂ Q).open_source.mem_nhds hQ)] with w hw
        exact (integralA_loc_chart hw).symm
    _ = _ := (param_loc Q).jac_comp hd ((chartAt ℂ Q).map_source hQ)

theorem integralB_pull (h : S.C → ℂ) (ψ : ℂ → S.C) (z : ℂ) :
    S.pull 1 1 h ψ z = h (ψ z) * ((‖S.jac ψ z‖ ^ 2 : ℝ) : ℂ) := by
  simp only [pull, zpow_one]
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def integralB_rho (S : Surf) (ψ : ℂ → S.C) (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (‖deriv (chartAt ℂ (S.base (ψ z)) ∘ ψ) z‖ ^ 2)

theorem integralB_rho_lt (ψ : ℂ → S.C) (z : ℂ) : integralB_rho S ψ z < ⊤ := ENNReal.ofReal_lt_top

theorem integralB_rho_spec (hψ : S.Param ψ U) {z : ℂ} (hz : z ∈ U) (h : S.C → ℂ) :
    (integralB_rho S ψ z).toReal • S.dens h (ψ z) = S.pull 1 1 h ψ z := by
  have hQ := integralA_mem_source (ψ z)
  rw [integralB_pull, dens_eq, integralB_rho, ENNReal.toReal_ofReal (by positivity),
    integralB_jac hψ hz hQ, wt]
  simp only [norm_mul, mul_pow, Complex.real_smul]
  push_cast; ring

theorem aemeasurable_param_rho_restrict (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U) :
    AEMeasurable (integralB_rho S ψ) (volume.restrict V) := by
  classical
  refine (Finset.measurable_sum (integralA_T S) fun Q _ =>
    (((measurable_deriv (chartAt ℂ Q ∘ ψ)).norm.pow_const 2).ennreal_ofReal.indicator
      (integralB_meas_pre hψ hV hs (integralA_meas_B Q)))).aemeasurable.congr ?_
  refine ae_restrict_of_forall_mem hV fun z hz => ?_
  beta_reduce
  rw [Finset.sum_eq_single (S.base (ψ z))]
  · rw [indicator_of_mem (show z ∈ V ∩ ψ ⁻¹' (S.base ⁻¹' {S.base (ψ z)}) from ⟨hz, rfl⟩)]
    rfl
  · intro Q _ hQ
    exact indicator_of_notMem (fun h => hQ (mem_singleton_iff.1 h.2).symm) _
  · intro h; exact (h (integralA_mem_T _)).elim

theorem integralB_piece (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U)
    {X : Set S.C} (hX : MeasurableSet X) (Q : S.C) :
    volume (chartAt ℂ Q '' (S.base ⁻¹' {Q} ∩ (X ∩ ψ '' V))) =
      ∫⁻ z in V ∩ ψ ⁻¹' (S.base ⁻¹' {Q} ∩ X), integralB_rho S ψ z := by
  have hW := integralB_meas_pre hψ hV hs ((integralA_meas_B Q).inter hX)
  have hsrc : ∀ z ∈ V ∩ ψ ⁻¹' (S.base ⁻¹' {Q} ∩ X), ψ z ∈ (chartAt ℂ Q).source :=
    fun z hz => integralA_sub_source Q hz.2.1
  have hd : ∀ z ∈ V ∩ ψ ⁻¹' (S.base ⁻¹' {Q} ∩ X), HasFDerivWithinAt (chartAt ℂ Q ∘ ψ)
      (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv (chartAt ℂ Q ∘ ψ) z)).restrictScalars ℝ)
      (V ∩ ψ ⁻¹' (S.base ⁻¹' {Q} ∩ X)) z :=
    fun z hz => ((hψ.analyticAt_chart_comp_param (hs hz.1) (hsrc z hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  have hinj : InjOn (chartAt ℂ Q ∘ ψ) (V ∩ ψ ⁻¹' (S.base ⁻¹' {Q} ∩ X)) :=
    fun x hx y hy e => hψ.inj (hs hx.1) (hs hy.1) ((chartAt ℂ Q).injOn (hsrc x hx) (hsrc y hy) e)
  have himg : chartAt ℂ Q '' (S.base ⁻¹' {Q} ∩ (X ∩ ψ '' V)) =
      (chartAt ℂ Q ∘ ψ) '' (V ∩ ψ ⁻¹' (S.base ⁻¹' {Q} ∩ X)) := by
    ext w; constructor
    · rintro ⟨_, ⟨hB, hXP, z, hz, rfl⟩, rfl⟩; exact ⟨z, ⟨hz, hB, hXP⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hB, hXP⟩, rfl⟩; exact ⟨ψ z, ⟨hB, hXP, z, hz, rfl⟩, rfl⟩
  rw [himg, ← lintegral_abs_det_fderiv_eq_addHaar_image volume hW hd hinj]
  refine setLIntegral_congr_fun hW fun z hz => ?_
  rw [integralA_det, abs_of_nonneg (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, integralB_rho,
    show S.base (ψ z) = Q from hz.2.1]

theorem integralB_restrict (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U) :
    S.area.restrict (ψ '' V) = Measure.map (U.restrict ψ)
      (Measure.comap Subtype.val ((volume.restrict V).withDensity (integralB_rho S ψ))) := by
  ext X hX
  have hU := hψ.isOpen.measurableSet
  have hUX := integralB_meas_pre hψ hU subset_rfl hX
  have e : ((↑) '' (U.restrict ψ ⁻¹' X) : Set ℂ) = U ∩ ψ ⁻¹' X := by
    ext z; simp [Set.restrict, and_comm]
  rw [Measure.restrict_apply hX, (integralB_measEmb hψ).map_apply, comap_subtype_coe_apply hU, e,
    withDensity_apply _ hUX, Measure.restrict_restrict hUX,
    integralA_area_apply' (hX.inter (hψ.measurableSet_image hV hs))]
  have e2 : U ∩ ψ ⁻¹' X ∩ V = ⋃ Q ∈ integralA_T S, V ∩ ψ ⁻¹' (S.base ⁻¹' {Q} ∩ X) := by
    ext z; simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff, exists_prop]
    constructor
    · rintro ⟨⟨_, hX'⟩, hV'⟩; exact ⟨S.base (ψ z), integralA_mem_T _, hV', rfl, hX'⟩
    · rintro ⟨Q, _, hV', _, hX'⟩; exact ⟨⟨hs hV', hX'⟩, hV'⟩
  rw [e2, lintegral_biUnion_finset ?_ (fun Q _ => integralB_meas_pre hψ hV hs ((integralA_meas_B Q).inter hX))]
  · exact Finset.sum_congr rfl fun Q _ => integralB_piece hψ hV hs hX Q
  · intro Q _ R _ hQR
    exact disjoint_left.2 fun z h1 h2 =>
      hQR ((mem_singleton_iff.1 h1.2.1).symm.trans (mem_singleton_iff.1 h2.2.1))

theorem integralB_nu_restrict (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U) :
    ((volume.restrict V).withDensity (integralB_rho S ψ)).restrict U =
      (volume.restrict V).withDensity (integralB_rho S ψ) :=
  Measure.restrict_eq_self_of_ae_mem ((withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem hV).mono fun z hz => hs hz))

theorem integralB_sub_lint {F : ℂ → ℝ≥0∞} (ν : Measure ℂ) (hU : MeasurableSet U) (hν : ν.restrict U = ν) :
    ∫⁻ x : U, F x ∂ν.comap Subtype.val = ∫⁻ z, F z ∂ν := by
  rw [← (MeasurableEmbedding.subtype_coe hU).lintegral_map, map_comap_subtype_coe hU, hν]

theorem integralB_sub_int {F : ℂ → ℂ} (ν : Measure ℂ) (hU : MeasurableSet U) (hν : ν.restrict U = ν) :
    ∫ x : U, F x ∂ν.comap Subtype.val = ∫ z, F z ∂ν := by
  rw [← (MeasurableEmbedding.subtype_coe hU).integral_map, map_comap_subtype_coe hU, hν]

theorem integralB_sub_intble {F : ℂ → ℂ} (ν : Measure ℂ) (hU : MeasurableSet U) (hν : ν.restrict U = ν) :
    Integrable (fun x : U => F x) (ν.comap Subtype.val) ↔ Integrable F ν := by
  show Integrable (F ∘ Subtype.val) _ ↔ _
  rw [← (MeasurableEmbedding.subtype_coe hU).integrable_map_iff, map_comap_subtype_coe hU, hν]

theorem integralB_lintegral (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U)
    (F : S.C → ℝ≥0∞) : ∫⁻ P in ψ '' V, F P ∂S.area = ∫⁻ z in V, integralB_rho S ψ z * F (ψ z) := by
  rw [integralB_restrict hψ hV hs, (integralB_measEmb hψ).lintegral_map]
  refine (integralB_sub_lint (F := fun z => F (ψ z)) _ hψ.isOpen.measurableSet
    (integralB_nu_restrict hψ hV hs)).trans ?_
  exact lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ (aemeasurable_param_rho_restrict hψ hV hs)
    (ae_of_all _ fun _ => integralB_rho_lt _ _) _

theorem integralB_integral (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U)
    (F : S.C → ℂ) : ∫ P in ψ '' V, F P ∂S.area = ∫ z in V, (integralB_rho S ψ z).toReal • F (ψ z) := by
  rw [integralB_restrict hψ hV hs, (integralB_measEmb hψ).integral_map]
  refine (integralB_sub_int (F := fun z => F (ψ z)) _ hψ.isOpen.measurableSet
    (integralB_nu_restrict hψ hV hs)).trans ?_
  exact integral_withDensity_eq_integral_toReal_smul₀ (aemeasurable_param_rho_restrict hψ hV hs)
    (ae_of_all _ fun _ => integralB_rho_lt _ _) _

theorem integralB_integrableOn (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U)
    (F : S.C → ℂ) : IntegrableOn F (ψ '' V) S.area ↔
      IntegrableOn (fun z => (integralB_rho S ψ z).toReal • F (ψ z)) V := by
  unfold IntegrableOn
  rw [integralB_restrict hψ hV hs, (integralB_measEmb hψ).integrable_map_iff]
  refine (integralB_sub_intble (F := fun z => F (ψ z)) _ hψ.isOpen.measurableSet
    (integralB_nu_restrict hψ hV hs)).trans ?_
  exact integrable_withDensity_iff_integrable_smul₀' (aemeasurable_param_rho_restrict hψ hV hs)
    (ae_of_all _ fun _ => integralB_rho_lt _ _)

theorem Param.lintegral (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U) (h : S.C → ℂ) :
    ∫⁻ P in ψ '' V, ‖S.dens h P‖ₑ ∂S.area = ∫⁻ z in V, ‖S.pull 1 1 h ψ z‖ₑ := by
  rw [integralB_lintegral hψ hV hs]
  refine setLIntegral_congr_fun hV fun z hz => ?_
  rw [← integralB_rho_spec hψ (hs hz) h, enorm_smul, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (integralB_rho_lt _ _).ne]

theorem Param.integrableOn_iff (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U)
    (h : S.C → ℂ) : IntegrableOn (S.dens h) (ψ '' V) S.area ↔ IntegrableOn (S.pull 1 1 h ψ) V := by
  rw [integralB_integrableOn hψ hV hs]
  exact integrableOn_congr_fun (fun z hz => integralB_rho_spec hψ (hs hz) h) hV

theorem Param.setIntegral (hψ : S.Param ψ U) {V : Set ℂ} (hV : MeasurableSet V) (hs : V ⊆ U) (h : S.C → ℂ) :
    ∫ P in ψ '' V, S.dens h P ∂S.area = ∫ z in V, S.pull 1 1 h ψ z := by
  rw [integralB_integral hψ hV hs]
  exact setIntegral_congr_fun hV fun z hz => integralB_rho_spec hψ (hs hz) h

theorem Param.int_eq (hψ : S.Param ψ U) (h0 : ∀ P ∉ ψ '' U, h P = 0) :
    S.int h = ∫ z in U, S.pull 1 1 h ψ z := by
  rw [← hψ.setIntegral hψ.isOpen.measurableSet subset_rfl h, int]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun P hP => ?_).symm
  rw [dens_eq, h0 P hP, zero_mul]

instance : S.area.IsOpenPosMeasure := by
  refine ⟨fun O hO hne h0 => ?_⟩
  obtain ⟨P, hP⟩ := hne
  have hψ := param_loc P
  have hVo : IsOpen ((chartAt ℂ P) '' ((chartAt ℂ P).source ∩ O)) :=
    (chartAt ℂ P).isOpen_image_source_inter hO
  have hVU : (chartAt ℂ P) '' ((chartAt ℂ P).source ∩ O) ⊆ (chartAt ℂ P).target := by
    rintro _ ⟨x, hx, rfl⟩; exact (chartAt ℂ P).map_source hx.1
  have hsub : S.loc P '' ((chartAt ℂ P) '' ((chartAt ℂ P).source ∩ O)) ⊆ O := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; rw [integralA_loc_chart hx.1]; exact hx.2
  have h1 := integralB_lintegral hψ hVo.measurableSet hVU (fun _ => 1)
  rw [Measure.restrict_eq_zero.2 (measure_mono_null hsub h0), lintegral_zero_measure] at h1
  simp only [mul_one] at h1
  have h2 := (lintegral_eq_zero_iff' (aemeasurable_param_rho_restrict hψ hVo.measurableSet hVU)).1 h1.symm
  have hpos : ∀ z ∈ (chartAt ℂ P) '' ((chartAt ℂ P).source ∩ O), integralB_rho S (S.loc P) z ≠ 0 := by
    intro z hz
    have hj := hψ.jac_ne (hVU hz)
    rw [integralB_jac hψ (hVU hz) (integralA_mem_source (S.loc P z))] at hj
    rw [integralB_rho, Ne, ENNReal.ofReal_eq_zero, not_le]
    exact pow_pos (norm_pos_iff.2 (right_ne_zero_of_mul hj)) 2
  have h3 : ∀ᵐ z ∂(volume.restrict ((chartAt ℂ P) '' ((chartAt ℂ P).source ∩ O))), False := by
    filter_upwards [h2, ae_restrict_mem hVo.measurableSet] with z hz hzV using hpos z hzV hz
  rw [ae_iff] at h3
  simp only [not_false_eq_true, setOf_true, Measure.restrict_apply_univ] at h3
  exact (hVo.measure_pos volume ⟨_, P, ⟨mem_chart_source ℂ P, hP⟩, rfl⟩).ne' h3

end Surf
end AbcNumberFields.Torelli
