import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InductiveStep.KernelContinuity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters

theorem bump_data (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] (l : Measure Y)
    [IsLocallyFiniteMeasure l] [l.IsOpenPosMeasure] (c : Y) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ : Y → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ (∀ y, 0 ≤ φ y) ∧ tsupport φ ⊆ Metric.closedBall c (ε / 2) ∧ Integrable φ l ∧ 0 < ∫ y, φ y ∂l := by
  let φ : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, fun y => φ.nonneg, ?_, φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport, φ.integral_pos⟩
  rw [φ.tsupport_eq]

theorem supp_lt {Y : Type} [PseudoMetricSpace Y] (φ : Y → ℝ) (c : Y) (ε : ℝ) (hε : 0 < ε) (h : tsupport φ ⊆ Metric.closedBall c (ε / 2)) (y : Y)
    (hy : φ y ≠ 0) : dist y c < ε := by
  have := h (subset_tsupport φ hy)
  rw [Metric.mem_closedBall] at this
  linarith

theorem tsupport_ofReal₂ {Y : Type} [TopologicalSpace Y] (φ : Y → ℝ) : tsupport (fun y => (φ y : ℂ)) = tsupport φ := by
  unfold tsupport
  congr 1
  ext y
  simp

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {m n : ℕ}

theorem core (hpar : St_par) (hsurv : WeightedIntegralOfEntireFamilyNonzero) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (h : m + 1 ≤ n) (E : GL (Fin n) 𝕜 → GL (Fin m) 𝕜 → ℂ → ℂ)
    (hE : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin m) 𝕜 × ℂ => E p.1 p.2.1 p.2.2) (hEd : ∀ y z, Differentiable ℂ (E y z))
    (cf : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → ℂ) (mu : (Fin m → 𝕜) → GL (Fin (m + 1)) 𝕜 → GL (Fin m) 𝕜) (U : Set (GL (Fin (m + 1)) 𝕜)) (S : Set (Fin m → 𝕜))
    (hU : IsOpen U) (h1U : (1 : GL (Fin (m + 1)) 𝕜) ∈ U) (hS : IsCompact S)
    (hcf : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => cf p.1 p.2) (Set.univ ×ˢ U))
    (hmu : ContinuousOn (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => mu p.1 p.2) (S ×ˢ U)) (a : ℂ) (c : ℝ) (hc : 0 < c) (s₁ : ℂ)
    (F₁ : ℂ → ℂ) (hF : ∀ s, ∫ x in S, InductiveStepKernel h E cf mu x (Pi.single (Fin.last m) 1) s ∂(Measure.pi fun _ => μ) = F₁ s) (hF1 : analyticOrderAt F₁ s₁ ≠ ⊤) :
    ∃ Φ : (Fin (m + 1) → 𝕜) → ℝ, ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧ tsupport Φ ⊆ LastRowPreimage U ∧
      Differentiable ℂ (fun s => ∫ y, ((c * Φ y : ℝ) : ℂ) * (mp (y (Fin.last m)) (s - a) * ∫ x in S, InductiveStepKernel h E cf mu x y s ∂(Measure.pi fun _ => μ)) ∂(Measure.pi fun _ => μ)) ∧
      analyticOrderAt (fun s => ∫ y, ((c * Φ y : ℝ) : ℂ) * (mp (y (Fin.last m)) (s - a) * ∫ x in S, InductiveStepKernel h E cf mu x y s ∂(Measure.pi fun _ => μ)) ∂(Measure.pi fun _ => μ)) s₁ ≤
        analyticOrderAt F₁ s₁ := by
  have hUo := isOpen_UY U hU
  obtain ⟨hc2, hd2⟩ := hpar (Fin m → 𝕜) (Fin (m + 1) → 𝕜) (Measure.pi fun _ => μ) S (LastRowPreimage U) (InductiveStepKernel h E cf mu) hS hS.measure_lt_top hUo
    (continuousOn_inductiveStepKernel h E cf mu U S hE hcf hmu) (fun x _ y _ => (hEd _ _).const_mul _)
  set e : Fin (m + 1) → 𝕜 := Pi.single (Fin.last m) 1 with he
  have heU : e ∈ LastRowPreimage U := ⟨by simp [he], by show eta e ∈ U; rw [he, eta_e]; exact h1U⟩
  let K₃ : (Fin (m + 1) → 𝕜) → ℂ → ℂ := fun y s => mp (y (Fin.last m)) (s - a) * ∫ x in S, InductiveStepKernel h E cf mu x y s ∂(Measure.pi fun _ => μ)
  have hK3e : K₃ e = F₁ := by
    funext s
    show mp (e (Fin.last m)) (s - a) * _ = _
    rw [hF s, he, Pi.single_eq_same, mp_one, one_mul]
  have hK3c : ContinuousOn (fun p : (Fin (m + 1) → 𝕜) × ℂ => K₃ p.1 p.2) (LastRowPreimage U ×ˢ Set.univ) := by
    have hg : Continuous (fun p : (Fin (m + 1) → 𝕜) × ℂ => ((p.1 (Fin.last m), p.2 - a) : 𝕜 × ℂ)) :=
      ((continuous_apply (Fin.last m)).comp continuous_fst).prodMk (continuous_snd.sub continuous_const)
    have hmp : ContinuousOn (fun p : (Fin (m + 1) → 𝕜) × ℂ => mp (p.1 (Fin.last m)) (p.2 - a)) (LastRowPreimage U ×ˢ Set.univ) :=
      ContinuousOn.comp (g := fun q : 𝕜 × ℂ => mp q.1 q.2) (f := fun p : (Fin (m + 1) → 𝕜) × ℂ => ((p.1 (Fin.last m), p.2 - a) : 𝕜 × ℂ))
        (t := {q | q.1 ≠ 0}) continuousOn_modulus_pow hg.continuousOn (fun p hp => hp.1.1)
    exact hmp.mul hc2
  obtain ⟨ε, hε, hs⟩ := hsurv (Fin (m + 1) → 𝕜) (Measure.pi fun _ => μ) (LastRowPreimage U) e K₃ s₁ hUo heU hK3c
    (fun y hy => (mp_diff _ a).mul (hd2 y hy)) (by rw [hK3e]; exact hF1)
  obtain ⟨ε', hε', hb⟩ := Metric.isOpen_iff.1 hUo e heU
  obtain ⟨Φ, hΦ1, hΦ2, hΦ3, hΦ4, hΦ5, hΦ6⟩ := bump_data (Fin (m + 1) → 𝕜) (Measure.pi fun _ => μ) e (min ε ε') (lt_min hε hε')
  have hlt := supp_lt Φ e _ (lt_min hε hε') hΦ4
  obtain ⟨r1, r2⟩ := hs (fun y => c * Φ y) (hΦ1.continuous.measurable.const_mul c) (fun y => mul_nonneg hc.le (hΦ3 y))
    (fun y hy => (hlt y (right_ne_zero_of_mul hy)).trans_le (min_le_left _ _)) (hΦ5.const_mul c) (by
      rw [integral_const_mul]; exact mul_pos hc hΦ6)
  refine ⟨Φ, hΦ1, hΦ2, fun y hy => hb ?_, r1, hK3e ▸ r2⟩
  have := hΦ4 hy
  rw [Metric.mem_closedBall] at this
  rw [Metric.mem_ball]
  have h2 : min ε ε' ≤ ε' := min_le_right _ _
  have h3 : 0 < min ε ε' := lt_min hε hε'
  linarith

end GeneralLinearForms.Proofs₂.FiniteVanishingOrderStep
