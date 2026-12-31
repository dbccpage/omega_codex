import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.WeightedMeasure

open Filter MeasureTheory
open scoped ENNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.WeightedL1Norm

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
  (ν : Measure H) [ν.IsMulLeftInvariant] {N : H → ℝ}
  (hN : Continuous N) (h0 : ∀ x, 0 ≤ N x) (hm : ∀ x y, N (x * y) ≤ N x * N y)
include hN h0 hm

def opc (y : H) : Lp ℂ 1 (wm ν N) →L[ℂ] Lp ℂ 1 (wm ν N) := (op ν hN h0 hm y).mkContinuous (N y) (norm_leftTranslate_le ν hN h0 hm y)

theorem spec (y : H) (f : Lp ℂ 1 (wm ν N)) : opc ν hN h0 hm y f =ᵐ[wm ν N] fun x => f (y⁻¹ * x) := leftTranslate_ae_eq ν hN h0 hm y f

theorem nrm (y : H) : ‖opc ν hN h0 hm y‖ ≤ N y := LinearMap.mkContinuous_norm_le _ (h0 y) _

def rho : H →* (Lp ℂ 1 (wm ν N) →L[ℂ] Lp ℂ 1 (wm ν N)) where
  toFun := opc ν hN h0 hm
  map_one' := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [spec ν hN h0 hm 1 f] with x a
    rw [a]; simp
  map_mul' y z := by
    ext1 f
    refine Lp.ext ?_
    rw [ContinuousLinearMap.mul_apply]
    filter_upwards [spec ν hN h0 hm (y * z) f, spec ν hN h0 hm y (opc ν hN h0 hm z f), pull ν hN h0 hm y (spec ν hN h0 hm z f)] with x a b c
    rw [a, b, c, mul_inv_rev, mul_assoc]

theorem dist_eq (b : H → ℂ) (hb : MemLp b 1 (wm ν N)) (g : H) :
    ‖opc ν hN h0 hm g (hb.toLp b) - hb.toLp b‖ = ∫ x, ‖b (g⁻¹ * x) - b x‖ ∂(wm ν N) := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (opc ν hN h0 hm g (hb.toLp b)) (hb.toLp b), spec ν hN h0 hm g (hb.toLp b), hb.coeFn_toLp,
    pull ν hN h0 hm g hb.coeFn_toLp] with x a c d e
  rw [a, Pi.sub_apply, c, d, e]

theorem continuousAt_leftTranslate_one_of_hasCompactSupport [T2Space H] [LocallyCompactSpace H] [FirstCountableTopology H] [IsLocallyFiniteMeasure ν]
    (b : H → ℂ) (hb : MemLp b 1 (wm ν N)) (hc : Continuous b) (hs : HasCompactSupport b) :
    ContinuousAt (fun g => opc ν hN h0 hm g (hb.toLp b)) 1 := by
  haveI : IsLocallyFiniteMeasure (wm ν N) := IsLocallyFiniteMeasure.withDensity_ofReal hN
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds (1 : H)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  have hK : IsCompact (V * tsupport b) := hV.mul hs
  have e1 : opc ν hN h0 hm 1 (hb.toLp b) = hb.toLp b := by
    have := (rho ν hN h0 hm).map_one
    exact congrArg (fun T => T (hb.toLp b)) this
  have key : ContinuousAt (fun g => ∫ x, ‖b (g⁻¹ * x) - b x‖ ∂(wm ν N)) 1 := by
    refine continuousAt_of_dominated (bound := (V * tsupport b).indicator fun _ => 2 * C) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun g => ?_
      exact (((hc.comp (continuous_const.mul continuous_id)).sub hc).norm).aestronglyMeasurable
    · filter_upwards [hV1] with g hg
      refine Eventually.of_forall fun x => ?_
      rw [norm_norm]
      by_cases hx : x ∈ V * tsupport b
      · rw [Set.indicator_of_mem hx]
        have := norm_sub_le (b (g⁻¹ * x)) (b x)
        linarith [hC (g⁻¹ * x), hC x]
      · rw [Set.indicator_of_notMem hx]
        have a1 : b (g⁻¹ * x) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨g, hg, _, h, by simp⟩
        have a2 : b x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨1, mem_of_mem_nhds hV1, _, h, by simp⟩
        simp [a1, a2]
    · exact (integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne)
    · refine Eventually.of_forall fun x => ?_
      exact (((hc.comp (continuous_inv.mul continuous_const)).sub continuous_const).norm).continuousAt
  rw [ContinuousAt, e1, tendsto_iff_norm_sub_tendsto_zero]
  have k2 : Tendsto (fun g => ∫ x, ‖b (g⁻¹ * x) - b x‖ ∂(wm ν N)) (𝓝 1) (𝓝 0) := by
    have := key.tendsto
    simpa using this
  exact k2.congr fun g => (dist_eq ν hN h0 hm b hb g).symm

theorem cont [T2Space H] [LocallyCompactSpace H] [FirstCountableTopology H] [IsLocallyFiniteMeasure ν]
    (b : H → ℂ) (hb : MemLp b 1 (wm ν N)) (hc : Continuous b) (hs : HasCompactSupport b) :
    Continuous (fun g => rho ν hN h0 hm g (hb.toLp b)) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have e : (fun g => rho ν hN h0 hm g (hb.toLp b)) = fun g => rho ν hN h0 hm g₀ (opc ν hN h0 hm (g₀⁻¹ * g) (hb.toLp b)) := by
    funext g
    have := (rho ν hN h0 hm).map_mul g₀ (g₀⁻¹ * g)
    rw [mul_inv_cancel_left] at this
    rw [this]; rfl
  rw [e]
  refine (rho ν hN h0 hm g₀).continuous.continuousAt.comp ?_
  have h1 := continuousAt_leftTranslate_one_of_hasCompactSupport ν hN h0 hm b hb hc hs
  have h2 : ContinuousAt (fun g => g₀⁻¹ * g) g₀ := (continuous_const.mul continuous_id).continuousAt
  have h3 : (fun g => g₀⁻¹ * g) g₀ = 1 := by simp
  rw [← h3] at h1
  exact ContinuousAt.comp (g := fun g => opc ν hN h0 hm g (hb.toLp b)) h1 h2

end GeneralLinearForms.Proofs₂.WeightedL1Norm
