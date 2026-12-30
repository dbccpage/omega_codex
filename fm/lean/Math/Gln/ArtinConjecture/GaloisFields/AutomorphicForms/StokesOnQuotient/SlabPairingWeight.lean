import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StokesOnQuotient.ConeScaling
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory Complex Filter
open scoped Classical ContDiff
noncomputable section
namespace ArtinGaloisProofs.SlabStokes
open ArtinGalois.Z

def normedSmoothBump : ℝ → ℝ := (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)).normed volume

theorem contDiff_bmp : ContDiff ℝ ∞ normedSmoothBump := ContDiffBump.contDiff_normed _
theorem continuous_bmp : Continuous normedSmoothBump := contDiff_bmp.continuous
theorem zero_le_bmp (t : ℝ) : 0 ≤ normedSmoothBump t := ContDiffBump.nonneg_normed _ t
theorem integral_bmp_eq_one : ∫ t, normedSmoothBump t = 1 := ContDiffBump.integral_normed _
theorem integrable_bmp : Integrable normedSmoothBump :=
  continuous_bmp.integrable_of_hasCompactSupport (ContDiffBump.hasCompactSupport_normed _)

theorem bmp_eq_zero_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : normedSmoothBump t = 0 := by
  have : t ∉ Function.support normedSmoothBump := by
    rw [normedSmoothBump, ContDiffBump.support_normed_eq]
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact ht
  simpa using this

def rho (s : ℝ) : ℝ := ∫ t in Set.Icc (s - 1) s, normedSmoothBump t

def bumpPrimitive (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, normedSmoothBump t

theorem bumpPrimitive_smooth : ContDiff ℝ ∞ bumpPrimitive := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s => (continuous_bmp.integral_hasStrictDerivAt 0 s).hasDerivAt.differentiableAt, ?_⟩
  have : deriv bumpPrimitive = normedSmoothBump := funext fun s => Continuous.deriv_integral normedSmoothBump continuous_bmp 0 s
  rw [this]
  exact contDiff_bmp

theorem rho_eq (s : ℝ) : rho s = bumpPrimitive s - bumpPrimitive (s - 1) := by
  rw [rho, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), bumpPrimitive, bumpPrimitive,
    intervalIntegral.integral_interval_sub_left (continuous_bmp.intervalIntegrable _ _) (continuous_bmp.intervalIntegrable _ _)]

theorem rho_smooth : ContDiff ℝ ∞ rho := by
  have : rho = fun s => bumpPrimitive s - bumpPrimitive (s - 1) := funext rho_eq
  rw [this]
  exact bumpPrimitive_smooth.sub (bumpPrimitive_smooth.comp (contDiff_id.sub contDiff_const))

theorem rho_zero {s : ℝ} (hs : s ∉ Set.Icc (-2 : ℝ) 3) : rho s = 0 := by
  rw [rho]
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => bmp_eq_zero_of_two_le_abs ?_
  simp only [Set.mem_Icc, not_and_or, not_le] at hs
  rcases hs with hs | hs
  · rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
  · rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]

theorem rho_cpt : HasCompactSupport rho := HasCompactSupport.intro isCompact_Icc fun s hs => rho_zero hs

theorem rho_nonneg (s : ℝ) : 0 ≤ rho s := setIntegral_nonneg measurableSet_Icc fun t _ => zero_le_bmp t

theorem rho_le_one (s : ℝ) : rho s ≤ 1 := by
  rw [rho, ← integral_bmp_eq_one]
  exact setIntegral_le_integral integrable_bmp (ae_of_all _ zero_le_bmp)

section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def scE {r : ℝ} (hr : r ≠ 0) : X.Z ≃ᵐ X.Z := (MeasurableEquiv.smul₀ r hr).prodCongr (MeasurableEquiv.refl _)

theorem scalingEquiv_coe {r : ℝ} (hr : r ≠ 0) : ⇑(scE X hr) = sc X r := rfl

theorem haar_H : (volume : Measure X.H).IsAddHaarMeasure := by
  have h1 : (volume : Measure (Fin N → ℝ)).IsAddHaarMeasure := inferInstance
  have h2 : (volume : Measure (Fin N → Fin N → ℝ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  exact Measure.pi.isAddHaarMeasure _

theorem map_sc {r : ℝ} (hr : 0 < r) :
    Measure.map (sc X r) X.μ = ENNReal.ofReal ((r ^ (1 + X.q' + X.q))⁻¹) • X.μ := by
  have := ArtinGaloisProofs.StabilizerFiniteness.countable_ga_quotient X
  have := haar_H X
  have e : sc X r = Prod.map (fun x : X.H => r • x) id := rfl
  rw [e, Setup.μ, ← Measure.map_prod_map _ _ (measurable_const_smul r) measurable_id, Measure.map_id,
    Measure.map_addHaar_smul _ hr.ne', Measure.prod_smul_left, finrank_H, abs_inv, abs_pow, abs_of_pos hr]

theorem integral_sc {r : ℝ} (hr : 0 < r) (f : X.Z → ℂ) :
    ∫ z, f (sc X r z) ∂X.μ = (((r ^ (1 + X.q' + X.q))⁻¹ : ℝ) : ℂ) * ∫ z, f z ∂X.μ := by
  have h := integral_map_equiv (μ := X.μ) (scE X hr.ne') f
  rw [scalingEquiv_coe, map_sc X hr, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at h
  rw [← h, Complex.real_smul]

theorem integrable_sc {r : ℝ} (hr : 0 < r) (f : X.Z → ℂ) : Integrable (f ∘ sc X r) X.μ ↔ Integrable f X.μ := by
  rw [← scalingEquiv_coe X hr.ne', ← integrable_map_equiv (scE X hr.ne'), scalingEquiv_coe, map_sc X hr,
    integrable_smul_measure (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]

def logWindowSet (D : Set X.Z) (t : ℝ) : Set X.Z := {z ∈ D | t ≤ Real.log (X.m z) ∧ Real.log (X.m z) ≤ t + 1}

theorem logWindowSet_meas {D : Set X.Z} (hD : MeasurableSet D) (t : ℝ) : MeasurableSet (logWindowSet X D t) :=
  hD.inter ((measurableSet_le measurable_const (Real.measurable_log.comp (m_meas X))).inter
    (measurableSet_le (Real.measurable_log.comp (m_meas X)) measurable_const))

theorem measurableSet_slab₆ {D : Set X.Z} (hD : MeasurableSet D) : MeasurableSet (X.slab D) :=
  hD.inter ((measurableSet_le measurable_const (m_meas X)).inter (measurableSet_le (m_meas X) measurable_const))

theorem mem_slab_preimage_sc_iff_mem_logWindowSet {D : Set X.Z} (hD : X.IsStrictFundamentalDomain D) {r : ℝ} (hr : 0 < r) (z : X.Z) :
    z ∈ X.slab (sc X r ⁻¹' D) ↔ sc X r z ∈ logWindowSet X D ((N * Fintype.card X.Φ : ℕ) * Real.log r) := by
  simp only [Setup.slab, logWindowSet, Set.mem_ofPred_eq, Set.mem_preimage]
  refine and_congr_right fun h1 => ?_
  have hm := m_pos X ((fd_sc X hD hr).2.1 z h1)
  rw [m_sc, Real.log_mul (pow_ne_zero _ hr.ne') hm.ne', Real.log_pow, ← Real.log_nonneg_iff hm,
    ← Real.log_le_iff_le_exp hm]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

end
end ArtinGaloisProofs.SlabStokes
