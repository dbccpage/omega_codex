import Gln.ArtinConjecture.GaloisFields.Topology.TwistedChains.ScalingLemmas
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedSlabComparison
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {X : Setup K N}

theorem finrank_H (X : Setup K N) : Module.finrank ℝ X.H = N * Fintype.card X.Φ * N := by
  simp [Module.finrank_pi_fintype, Module.finrank_fintype_fun_eq_card]
  ring

theorem det_smul_cpow_neg (r : ℝ) (y : X.H) :
    (X.detProduct₂ (r • y) : ℂ) ^ (-(N : ℂ)) = ((r : ℂ) ^ (N * Fintype.card X.Φ * N))⁻¹ * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
  rw [Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_natCast, Complex.cpow_natCast, dete_smul_eq_pow_mul]
  push_cast
  rw [mul_pow, ← pow_mul, mul_inv]

theorem integral_smul_mul_det_cpow_neg {r : ℝ} (hr : 0 < r) (G : X.H → ℂ) :
    ∫ y, G (r • y) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) = ∫ y, G y * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
  have hr0 : (r : ℂ) ^ (N * Fintype.card X.Φ * N) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hr.ne')
  have e : (fun y => G (r • y) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) = fun y =>
      (r : ℂ) ^ (N * Fintype.card X.Φ * N) * (fun y' => G y' * (X.detProduct₂ y' : ℂ) ^ (-(N : ℂ))) (r • y) := by
    funext y
    simp only [det_smul_cpow_neg r]
    field_simp
  have h := Measure.integral_comp_smul (volume : Measure X.H) (fun y' => G y' * (X.detProduct₂ y' : ℂ) ^ (-(N : ℂ))) r
  beta_reduce at h
  rw [e]
  beta_reduce
  rw [integral_const_mul, h, finrank_H, abs_of_pos (by positivity), Complex.real_smul]
  push_cast
  rw [← mul_assoc, mul_inv_cancel₀ hr0, one_mul]

theorem setIntH {r : ℝ} (hr : 0 < r) (G : X.H → ℂ) (S : Set X.H) (hS : MeasurableSet S) :
    ∫ y in (r • ·) ⁻¹' S, G (r • y) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) = ∫ y in S, G y * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
  have hS' : MeasurableSet ((r • ·) ⁻¹' S : Set X.H) := hS.preimage (measurable_const_smul r)
  rw [← integral_indicator hS', ← integral_indicator hS]
  have e : (((r • ·) ⁻¹' S : Set X.H).indicator fun y => G (r • y) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) =
      fun y => (S.indicator G) (r • y) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
    funext y
    by_cases hy : r • y ∈ S <;> simp [Set.indicator, hy]
  have e2 : (S.indicator fun y => G y * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) =
      fun y => S.indicator G y * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) := by
    funext y
    by_cases hy : y ∈ S <;> simp [Set.indicator, hy]
  rw [e, e2]
  exact integral_smul_mul_det_cpow_neg hr _

def scE (X : Setup K N) (r : ℝ) (hr : r ≠ 0) : X.Z ≃ᵐ X.Z where
  toFun z := (r • z.1, z.2)
  invFun z := (r⁻¹ • z.1, z.2)
  left_inv z := by simp [smul_smul, hr]
  right_inv z := by simp [smul_smul, hr]
  measurable_toFun := (measurable_fst.const_smul r).prodMk measurable_snd
  measurable_invFun := (measurable_fst.const_smul r⁻¹).prodMk measurable_snd

theorem map_scaling_measure {r : ℝ} (hr : 0 < r) :
    X.μ.map (scE X r hr.ne') = ENNReal.ofReal |(r ^ Module.finrank ℝ X.H)⁻¹| • X.μ := by
  show X.μ.map (Prod.map (r • ·) id) = _
  rw [Setup.μ, ← Measure.map_prod_map _ _ (measurable_const_smul r) measurable_id, Measure.map_addHaar_smul _ hr.ne',
    Measure.map_id, Measure.prod_smul_left]

theorem setIntZ {r : ℝ} (hr : 0 < r) (F : X.Z → ℂ) (S : Set X.Z) :
    ∫ z in scE X r hr.ne' ⁻¹' S, F (scE X r hr.ne' z) ∂X.μ =
      ((r : ℂ) ^ (N * Fintype.card X.Φ * N))⁻¹ * ∫ z in S, F z ∂X.μ := by
  rw [← setIntegral_map_equiv, map_scaling_measure hr, Measure.restrict_smul, integral_smul_measure, finrank_H,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (by positivity), Complex.real_smul]
  push_cast
  rfl

end ArtinGaloisProofs.TwistedSlabComparison
