import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.UnitMeasurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RealWhittakerCutoff
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem ch0 (s : ℂ) (t : 𝕜ˣ) : ch (0, s) t = exp (s * Real.log (md t.val)) := by simp [ch]

theorem modulus_rpow_eq_exp_mul_log (r : ℝ) (t : 𝕜ˣ) : ((md t.val ^ r : ℝ) : ℂ) = exp (r * Real.log (md t.val)) := by
  rw [Real.rpow_def_of_pos (md_pos t.ne_zero), ofReal_exp]; push_cast; ring_nf

theorem md1 (t : 𝕜ˣ) : ((md t.val : ℝ) : ℂ) = exp (Real.log (md t.val)) := by
  rw [← ofReal_exp, Real.exp_log (md_pos t.ne_zero)]

theorem eps_n (n : ℕ) : ‖(eps 𝕜 n).val‖ = 1 := by simp [eps]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem right (hMc : St_Mc) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (W : GL (Fin (1 + l)) 𝕜 → ℂ) (kR : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity kR) (Bh : ℂ → ℂ)
    (hI : ∀ σ : ℝ, Integrable (fun q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜) => W (sg (1 + l) * uj 0 q.1 q.2) * (md q.1 ^ σ : ℝ)) (μ.prod (Measure.pi fun _ => μ)))
    (hB : ∀ s, ∫ q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜), W (sg (1 + l) * uj 0 q.1 q.2) * uk (fun t => ch (0, s) (eps 𝕜 (1 + l) * t)) q.1 * (md q.1 ^ (-(l : ℝ) / 2 - 1) : ℝ) ∂μ.prod (Measure.pi fun _ => μ) = Bh s)
    (s : ℂ) : UnitsMellinTransform μ (fun a => ∫ q, R3 W kR a 1 0 q ∂μ.prod (Measure.pi fun _ => μ)) (0, s) = Bh s * UnitsMellinTransform μ kR (0, s) := by
  have := hμ
  have he : (-(((1 + l : ℕ) : ℝ) - 1) / 2 + ((0 : ℕ) : ℝ) - 1) = -(l : ℝ) / 2 - 1 := by push_cast; ring
  have hS : MeasurableSet {q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜) | q.1 ≠ 0} := ((measurableSet_singleton (0 : 𝕜)).compl).preimage measurable_fst
  have h := gen hMc μ hμ (Measure.pi fun _ : Fin (1 + l - 2 - 0) => μ) (fun q => W (sg (1 + l) * uj 0 q.1 q.2)) (eps 𝕜 (1 + l)) (eps_n _) (-(l : ℝ) / 2 - 1) s.re kR hk
    (((hI (-(l : ℝ) / 2 - 1 + s.re)).indicator hS).congr (Eventually.of_forall fun q => by
      by_cases h : q.1 = 0
      · simp [h]
      · have hq : q ∈ {q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜) | q.1 ≠ 0} := h
        simp only [Set.indicator_of_mem hq, if_neg h])) (0, s) rfl
  rw [hB] at h
  rw [← h]
  simp only [R3, mul_one, he]

theorem left (hMc : St_Mc) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (W : GL (Fin (1 + l)) 𝕜 → ℂ) (kL : 𝕜ˣ → ℂ) (hk : IsRapidDecayAtZeroAndInfinity kL) (s : ℂ)
    (hI : IUc μ fun t => W (a1 t) * ch (0, ((s.re - (l : ℝ) / 2 : ℝ) : ℂ)) t) :
    UnitsMellinTransform μ (fun a => ∫ q, L3 W kL a 1 0 q ∂μ.prod (Measure.pi fun _ => μ)) (0, s) = UnitsIntegral μ (fun t => W (a1 t) * ch (0, s - (l : ℂ) / 2) t) * UnitsMellinTransform μ kL (0, s) := by
  have := hμ
  have he : (-(((1 + l : ℕ) : ℝ) - 1) / 2 - 1) = -(l : ℝ) / 2 - 1 := by push_cast; ring
  have hν : (Measure.pi fun _ : Fin 0 => μ) = Measure.dirac 0 := Measure.pi_of_empty _ 0
  have h := gen hMc μ hμ (Measure.pi fun _ : Fin 0 => μ) (fun q => W (cj 0 q.1 q.2)) 1 (by simp) (-(l : ℝ) / 2 - 1) s.re kL hk (by
      rw [hν]
      refine (Integrable.comp_fst hI (Measure.dirac 0)).congr (Eventually.of_forall fun q => ?_)
      by_cases h : q.1 = 0
      · simp [h]
      · have e1 := cj_zero_eq_a1 (l := l) (Units.mk0 q.1 h) q.2
        rw [Units.val_mk0] at e1
        have e2 := modulus_rpow_eq_exp_mul_log (-(l : ℝ) / 2 - 1 + s.re) (Units.mk0 q.1 h)
        have e3 := md1 (Units.mk0 q.1 h)
        rw [Units.val_mk0] at e2 e3
        simp only [dif_neg h, if_neg h, e1, e2, e3, ch0, Units.val_mk0]
        rw [mul_div_assoc, ← exp_sub]; congr 2; push_cast; ring) (0, s) rfl
  have e0 : (fun a => ∫ q, L3 W kL a 1 0 q ∂μ.prod (Measure.pi fun _ => μ)) = fun a => ∫ q : 𝕜 × (Fin 0 → 𝕜), W (cj 0 q.1 q.2) * uk (fun t => kL (1 * a * t)) q.1 * (md q.1 ^ (-(l : ℝ) / 2 - 1) : ℝ) ∂μ.prod (Measure.pi fun _ => μ) := by
    simp only [L3, mul_one, he, one_mul]
  rw [e0, h]
  congr 1
  rw [hν, UnitsIntegral, ← one_smul ℝ (∫ t : 𝕜, _ ∂μ)]
  have e4 := integral_fun_fst (μ := μ) (ν := Measure.dirac (0 : Fin 0 → 𝕜)) (fun t : 𝕜 => (if h : t = 0 then 0 else W (a1 (Units.mk0 t h)) * ch (0, s - (l : ℂ) / 2) (Units.mk0 t h)) / (md t : ℂ))
  rw [show (Measure.dirac (0 : Fin 0 → 𝕜)).real Set.univ = 1 by simp] at e4
  rw [← e4]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  by_cases h : q.1 = 0
  · simp [h, uk]
  · have e1 := cj_zero_eq_a1 (l := l) (Units.mk0 q.1 h) q.2
    rw [Units.val_mk0] at e1
    have e2 := modulus_rpow_eq_exp_mul_log (-(l : ℝ) / 2 - 1) (Units.mk0 q.1 h)
    have e3 := md1 (Units.mk0 q.1 h)
    rw [Units.val_mk0] at e2 e3
    simp only [dif_neg h, uk, e1, e2, e3, ch0, Units.val_mk0, one_mul]
    rw [mul_div_assoc, ← exp_sub, mul_assoc, ← exp_add]; congr 2; push_cast; ring

end GeneralLinearForms.Proofs₂.RealWhittakerCutoff
