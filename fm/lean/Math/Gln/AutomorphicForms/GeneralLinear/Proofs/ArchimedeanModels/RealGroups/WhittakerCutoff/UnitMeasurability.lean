import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.TorusElements

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RealWhittakerCutoff
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜]

noncomputable def un (t : 𝕜) : 𝕜ˣ := if h : t = 0 then 1 else Units.mk0 t h

theorem toUnit_of_ne_zero {t : 𝕜} (h : t ≠ 0) : un t = Units.mk0 t h := by rw [un, dif_neg h]

theorem md_pos {t : 𝕜} (h : t ≠ 0) : 0 < md t := by unfold md; exact pow_pos (norm_pos_iff.2 h) _

theorem modulus_unit_mul_of_norm_eq_one (c : 𝕜ˣ) (hc : ‖c.val‖ = 1) (t : 𝕜) : md (c.val * t) = md t := by
  unfold md; rw [norm_mul, hc, one_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem measurable_const_mul_toUnit (c : 𝕜ˣ) : Measurable (fun t : 𝕜 => c * un t) := by
  refine measurable_comap_iff.2 ?_
  have e : (Units.val ∘ fun t : 𝕜 => c * un t) = fun t => c.val * (if t = 0 then 1 else t) := by
    funext t
    by_cases h : t = 0
    · simp [un, h]
    · simp [un, h]
  rw [e]
  exact (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id).const_mul _

theorem gen (hMc : St_Mc) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (V : 𝕜 × Y → ℂ) (c : 𝕜ˣ) (hc : ‖c.val‖ = 1) (e σ : ℝ) (k : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity k)
    (hint : Integrable (fun q => if q.1 = 0 then 0 else V q * (md q.1 ^ (e + σ) : ℝ)) (μ.prod ν)) (z : CharacterEntry) (hz : z.2.re = σ) :
    UnitsMellinTransform μ (fun a => ∫ q, V q * uk (fun t => k (c * a * t)) q.1 * (md q.1 ^ e : ℝ) ∂μ.prod ν) z =
      (∫ q, V q * uk (fun t => ch z (c * t)) q.1 * (md q.1 ^ e : ℝ) ∂μ.prod ν) * UnitsMellinTransform μ k z := by
  have := hμ
  have key : ∀ (F : 𝕜ˣ → ℂ) (q : 𝕜 × Y), (if q.1 = 0 then 0 else V q * (md q.1 ^ e : ℝ)) * F (c * un q.1) = V q * uk (fun t => F (c * t)) q.1 * (md q.1 ^ e : ℝ) := by
    intro F q
    by_cases h : q.1 = 0
    · simp [uk, h]
    · rw [if_neg h, toUnit_of_ne_zero h, uk, dif_neg h]; ring
  have h1 := hMc 𝕜 μ hμ (𝕜 × Y) (μ.prod ν) (fun q => c * un q.1) (fun q => if q.1 = 0 then 0 else V q * (md q.1 ^ e : ℝ)) k
    ((measurable_const_mul_toUnit c).comp measurable_fst) hk σ (by
      refine hint.congr (Eventually.of_forall fun q => ?_)
      by_cases h : q.1 = 0
      · simp [h]
      · simp only [if_neg h, toUnit_of_ne_zero h, Units.val_mul, Units.val_mk0, modulus_unit_mul_of_norm_eq_one c hc]
        rw [Real.rpow_add (md_pos h)]; push_cast; ring)
  have h2 := (h1.2.2 z hz).2
  have e1 : (fun a : 𝕜ˣ => ∫ q, V q * uk (fun t => k (c * a * t)) q.1 * (md q.1 ^ e : ℝ) ∂μ.prod ν) =
      fun a : 𝕜ˣ => ∫ q, (if q.1 = 0 then 0 else V q * (md q.1 ^ e : ℝ)) * k (a * (c * un q.1)) ∂μ.prod ν := by
    funext a
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    have := key (fun t => k (a * t)) q
    show _ = (if q.1 = 0 then 0 else V q * (md q.1 ^ e : ℝ)) * k (a * (c * un q.1))
    rw [this]
    have e2 : (fun t : 𝕜ˣ => k (c * a * t)) = fun t => k (a * (c * t)) := by funext t; rw [mul_comm c a, mul_assoc]
    rw [e2]
  rw [e1, h2]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun q => key (ch z) q)

end GeneralLinearForms.Proofs₂.RealWhittakerCutoff
