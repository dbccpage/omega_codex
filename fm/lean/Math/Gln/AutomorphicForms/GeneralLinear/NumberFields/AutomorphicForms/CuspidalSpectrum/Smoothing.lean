import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.CentralCharacterTwist
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal Topology GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
open GeneralLinearForms.GodementJacquet (ct)
open GeneralLinearForms.ClassicalMaassForms (tw)
open GeneralLinearForms.Main.Top
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {μ : Measure (G k n ⧸ RationalTimesCentre k n)} {η : (Ad k)ˣ →* ℂ}

namespace CuspidalSpectrumSmoothing
theorem sq2 {X : Type} [MeasurableSpace X] (ρ : Measure X) (f : X → ℂ) (h : AEStronglyMeasurable f ρ) : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ρ = eLpNorm f 2 ρ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp) h, ← ENNReal.rpow_mul]
  simp

theorem mem2 {X : Type} [MeasurableSpace X] {ρ : Measure X} {f : X → ℂ} (h : AEStronglyMeasurable f ρ) (h' : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ρ < ∞) : MemLp f 2 ρ := by
  rw [sq2 _ _ h] at h'
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1 h'

theorem fin2 {X : Type} [MeasurableSpace X] {ρ : Measure X} {f : X → ℂ} (h : MemLp f 2 ρ) : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂ρ < ∞ := by
  rw [sq2 _ _ h.aestronglyMeasurable]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.eLpNorm_lt_top.ne

theorem cs {X : Type} [MeasurableSpace X] (ρ : Measure X) {a b : X → ℂ} (ha : Measurable a) (hb : Measurable b) :
    ‖∫ x, a x * b x ∂ρ‖ₑ ^ (2 : ℝ) ≤ (∫⁻ x, ‖a x‖ₑ ^ (2 : ℝ) ∂ρ) * ∫⁻ x, ‖b x‖ₑ ^ (2 : ℝ) ∂ρ := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ Real.HolderConjugate.two_two ha.enorm.aemeasurable hb.enorm.aemeasurable
  have h : ‖∫ x, a x * b x ∂ρ‖ₑ ≤ _ := (enorm_integral_le_lintegral_enorm _).trans (le_of_eq_of_le (by simp only [enorm_mul, Pi.mul_apply]) this)
  refine (ENNReal.rpow_le_rpow h (by norm_num)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

section
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableMul₂ X] (m : Measure X) [SFinite m] [m.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts m] {f β : X → ℂ}

theorem res (a : X → ℂ) : ∫ y, β y * a y ∂m = ∫ y in tsupport β, β y * a y ∂m :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]).symm

theorem cont (hf : LocallyIntegrable f m) (hβ : Continuous β) (hc : HasCompactSupport β) : Continuous fun g => ∫ y, β y * f (g * y) ∂m := by
  have e : ∀ g, ∫ y, β y * f (g * y) ∂m = ∫ y, ContinuousLinearMap.mul ℂ ℂ (f y) (β (g⁻¹ * y)) ∂m := fun g => by
    rw [← integral_mul_left_eq_self _ g⁻¹]
    simp [mul_comm]
  simp only [e]
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨s, hs, hg⟩ := exists_compact_mem_nhds g
  have hK := hs.mul hc.isCompact
  refine (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support (f := fun g y => β (g⁻¹ * y)) _ hK
    (hβ.comp (continuous_fst.inv.mul continuous_snd)).continuousOn (fun p x hp hx => ?_) (hf.integrableOn_isCompact hK)).continuousAt hg
  exact image_eq_zero_of_notMem_tsupport fun h => hx ⟨p, hp, _, h, mul_inv_cancel_left p x⟩

theorem bdd {Y : Type} [MeasurableSpace Y] {ρ : Measure (Y × X)} {a : Y × X → ℂ} (ha : Integrable a ρ) (hβ : Continuous β) (hc : HasCompactSupport β) :
    Integrable (fun p => β p.2 * a p) ρ := by
  obtain ⟨M, hM⟩ := hβ.bounded_above_of_compact_support hc
  exact ha.bdd_mul (hβ.measurable.comp measurable_snd).aestronglyMeasurable (.of_forall fun p => hM _)

theorem term (ν : Measure X) [SFinite ν] (hf : Measurable f) (hβ : Continuous β) (hc : HasCompactSupport β)
    (B : ∀ C, IsCompact C → ∫⁻ g in C, ∫⁻ u, ‖f (u * g)‖ₑ ∂ν ∂m < ∞) (z : ∀ᵐ g ∂m, ∫ u, f (u * g) ∂ν = 0) (g : X) :
    ∫ u, ∫ y, β y * f (u * g * y) ∂m ∂ν = 0 := by
  have hM : Measurable fun p : X × X => f (p.1 * g * p.2) := hf.comp ((measurable_fst.mul_const g).mul measurable_snd)
  have I : Integrable (fun p : X × X => f (p.1 * g * p.2)) (ν.prod (m.restrict (tsupport β))) := by
    refine ⟨hM.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hM.enorm.aemeasurable]
    have := B _ (hc.isCompact.image (continuous_const_mul g))
    rw [← (measurePreserving_mul_left m g).setLIntegral_comp_emb (measurableEmbedding_mulLeft g)] at this
    simpa only [mul_assoc] using this
  simp only [res m]
  rw [integral_integral_swap (bdd I hβ hc)]
  refine integral_eq_zero_of_ae (ae_restrict_of_ae ?_)
  filter_upwards [(measurePreserving_mul_left m g).quasiMeasurePreserving.ae z] with y hy
  simp only [integral_const_mul, mul_assoc, hy, mul_zero, Pi.zero_apply]

variable (ρ : Measure X) [SFinite ρ]
theorem memLp_two_mul_prod_restrict_compact (hf : Measurable f) (h : MemLp f 2 ρ) (hR : ∀ y, eLpNorm (fun g => f (g * y)) 2 ρ = eLpNorm f 2 ρ) {K : Set X} (hK : IsCompact K) :
    MemLp (fun p : X × X => f (p.1 * p.2)) 2 (ρ.prod (m.restrict K)) := by
  have hM : Measurable fun p : X × X => f (p.1 * p.2) := hf.comp measurable_mul
  refine mem2 hM.aestronglyMeasurable ?_
  rw [lintegral_prod_symm _ (hM.enorm.pow_const _).aemeasurable]
  simp only [fun y => sq2 ρ (fun g => f (g * y)) (hf.comp (measurable_mul_const y)).aestronglyMeasurable, hR, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h.eLpNorm_lt_top.ne) hK.measure_lt_top

theorem mem (hf : Measurable f) (h : MemLp f 2 ρ) (hR : ∀ y, eLpNorm (fun g => f (g * y)) 2 ρ = eLpNorm f 2 ρ) (hβ : Continuous β) (hc : HasCompactSupport β)
    (hm : Measurable fun g => ∫ y, β y * f (g * y) ∂m) : MemLp (fun g => ∫ y, β y * f (g * y) ∂m) 2 ρ := by
  have hM : Measurable fun p : X × X => f (p.1 * p.2) := hf.comp measurable_mul
  refine mem2 hm.aestronglyMeasurable ?_
  have A := fin2 ((hβ.memLp_of_hasCompactSupport (p := 2) (μ := m) hc).restrict (tsupport β))
  have B := fin2 (memLp_two_mul_prod_restrict_compact m ρ hf h hR hc.isCompact)
  rw [lintegral_prod _ (hM.enorm.pow_const _).aemeasurable] at B
  simp only [res m]
  refine (lintegral_mono fun g => cs _ hβ.measurable (hf.comp (measurable_const_mul g))).trans_lt ?_
  rw [lintegral_const_mul' _ _ A.ne]
  exact ENNReal.mul_lt_top A B

theorem pair (hf : Measurable f) (h : MemLp f 2 ρ) (hR : ∀ y, eLpNorm (fun g => f (g * y)) 2 ρ = eLpNorm f 2 ρ) (hβ : Continuous β) (hc : HasCompactSupport β)
    {f' : X → ℂ} (h' : MemLp f' 2 ρ) : ∫ g, (∫ y, β y * f (g * y) ∂m) * f' g ∂ρ = ∫ y, β y * ∫ g, f (g * y) * f' g ∂ρ ∂m := by
  haveI : IsFiniteMeasure (m.restrict (tsupport β)) := ⟨by rw [Measure.restrict_apply_univ]; exact hc.isCompact.measure_lt_top⟩
  have I : Integrable (fun p : X × X => f (p.1 * p.2) * f' p.1) (ρ.prod (m.restrict (tsupport β))) :=
    (memLp_two_mul_prod_restrict_compact m ρ hf h hR hc.isCompact).integrable_mul (h'.comp_fst _)
  simp only [res m]
  simp only [← integral_mul_const, ← integral_const_mul, mul_assoc]
  exact integral_integral_swap (bdd I hβ hc)
end
end CuspidalSpectrumSmoothing
open CuspidalSpectrumSmoothing

theorem cuspidalSmoothing_of_complete (hn : 0 < n) (hμ : IsInvariant μ) (hη : IsUnitary η) (h2 : QuotientProbabilityMeasure μ) (h3 : SquareIntegrableConstantTerms n η) (h5 : CuspidalSquareIntegrableComplete n η) : CuspidalSmoothing n η := by
  intro f β hf hβ
  haveI := h2.1
  obtain ⟨hl, -, hR⟩ := h3.1 f hf.1
  have hc : Continuous (rightConvolution₆ β f) := cont Measure.haar hl hβ.1 hβ.2
  have hq : IsInvariantRationalUnipotentFromRow n (rightConvolution₆ β f) := fun γ g q => by simp only [rightConvolution₆, mul_assoc, fun g => hf.1.2.1 γ g q]
  have h0 : ∀ i, 0 < i → i < n → ∀ g, ct i (rightConvolution₆ β f) g = 0 := fun i a b g => by
    obtain ⟨ν, _, e, -, B⟩ := h3.2 i
    rw [e _ hc.measurable]
    refine term Measure.haar ν hf.1.1 hβ.1 hβ.2 (fun C hC => ?_) ?_ g
    · obtain ⟨c, hc, B⟩ := B C hC
      exact (B f hf.1).trans_lt (ENNReal.mul_lt_top hc hf.1.2.2.2.eLpNorm_lt_top)
    · filter_upwards [hf.2 i a b] with g hg
      rw [← e f hf.1.1, hg, Pi.zero_apply]
  refine ⟨hc, ⟨hq, h0⟩, ⟨⟨hc.measurable, hq, fun z g => ?_, mem Measure.haar _ hf.1.1 hf.1.2.2.2 (fun y => (hR y).2) hβ.1 hβ.2 hc.measurable⟩,
    fun i a b => .of_forall (h0 i a b)⟩, fun f' h' => pair Measure.haar _ hf.1.1 hf.1.2.2.2 (fun y => (hR y).2) hβ.1 hβ.2 h'.2.2.2.star⟩
  simp only [rightConvolution₆, mul_assoc, fun g => hf.1.2.2.1 z g, ← integral_const_mul, mul_left_comm]
end GeneralLinearForms.Spectrum
