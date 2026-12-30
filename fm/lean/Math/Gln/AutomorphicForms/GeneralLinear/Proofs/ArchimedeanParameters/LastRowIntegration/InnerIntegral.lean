import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.UnipotentAverage

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

theorem inner_integral_aux {Ω1 Ω2 : Type} [MeasurableSpace Ω1] [MeasurableSpace Ω2] (m1 : Measure Ω1) (m2 : Measure Ω2) (G1 : Ω1 → ℂ) (G2 : Ω2 → ℂ)
    (w1 : Ω1 → ℝ≥0) (w2 : Ω2 → ℝ≥0) (hG1 : Measurable G1) (hG2 : Measurable G2) (hw1 : Measurable w1) (hw2 : Measurable w2) (c : ℝ) (hc : 0 < c)
    (h : ∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → ∫⁻ p, ψ (G1 p) * w1 p ∂m1 = ENNReal.ofReal c * ∫⁻ p, ψ (G2 p) * w2 p ∂m2) :
    (Integrable (fun p => w1 p • G1 p) m1 ↔ Integrable (fun p => w2 p • G2 p) m2) ∧ ∫ p, w1 p • G1 p ∂m1 = c * ∫ p, w2 p • G2 p ∂m2 := by
  have key : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (G : Ω → ℂ) (w : Ω → ℝ≥0), Measurable G → Measurable w →
      (∀ ψ : ℂ → ℝ≥0∞, Measurable ψ → ∫⁻ z, ψ z ∂((μ.withDensity fun p => (w p : ℝ≥0∞)).map G) = ∫⁻ p, ψ (G p) * w p ∂μ) ∧
      (Integrable (fun p => w p • G p) μ ↔ Integrable (fun z : ℂ => z) ((μ.withDensity fun p => (w p : ℝ≥0∞)).map G)) ∧
      ∫ p, w p • G p ∂μ = ∫ z, z ∂((μ.withDensity fun p => (w p : ℝ≥0∞)).map G) := by
    intro Ω _ μ G w hG hw
    refine ⟨fun ψ hψ => ?_, ?_, ?_⟩
    · rw [lintegral_map hψ hG]
      exact (lintegral_withDensity_eq_lintegral_mul _ hw.coe_nnreal_ennreal (hψ.comp hG)).trans (lintegral_congr fun p => mul_comm _ _)
    · exact (integrable_withDensity_iff_integrable_smul hw).symm.trans (integrable_map_measure (f := G) (g := fun z : ℂ => z) aestronglyMeasurable_id hG.aemeasurable).symm
    · exact (integral_withDensity_eq_integral_smul hw G).symm.trans (integral_map hG.aemeasurable (f := fun z : ℂ => z) aestronglyMeasurable_id).symm
  obtain ⟨a1, b1, c1⟩ := key m1 G1 w1 hG1 hw1
  obtain ⟨a2, b2, c2⟩ := key m2 G2 w2 hG2 hw2
  have hκ : (m1.withDensity fun p => (w1 p : ℝ≥0∞)).map G1 = ENNReal.ofReal c • (m2.withDensity fun p => (w2 p : ℝ≥0∞)).map G2 :=
    Measure.ext_of_lintegral _ fun ψ hψ => by rw [a1 ψ hψ, lintegral_smul_measure, a2 ψ hψ, h ψ hψ, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · rw [b1, b2, hκ, integrable_smul_measure (ENNReal.ofReal_pos.2 hc).ne' ENNReal.ofReal_ne_top]
  · rw [c1, c2, hκ, integral_smul_measure, ENNReal.toReal_ofReal hc.le, Complex.real_smul]

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem core [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hinf : ArchimedeanRankinSelberg.St_inf) (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hth : ArchimedeanWhittakerIntegrals.St_th) (hnh : ArchimedeanWhittakerIntegrals.UnipotentCoordinatesHaarInvariant) (hhg : ArchimedeanRankinSelberg.St_hg) (hlin : ArchimedeanRankinSelberg.St_lin)
    (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure] (ν : Measure (GL (Fin m) 𝕜)) (ν' : Measure (GL (Fin (m + 1)) 𝕜)) (hν : NuK ν) (hν' : NuK ν') :
    ∃ c : ℝ, 0 < c ∧ ∀ F : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞, Measurable F → (∀ u g, Uni u → F (u * g) = F g) → AA μ ν' F = ENNReal.ofReal c * BB μ ν F := by
  obtain ⟨c, hc0, hc, -⟩ := hinf 𝕜 μ hμ m ν hν
  obtain ⟨c', hc0', hc', -⟩ := hinf 𝕜 μ hμ (m + 1) ν' hν'
  obtain ⟨Θ, hΘm, hΘ0, hΘ⟩ := hth 𝕜 μ hμ (m + 1)
  obtain ⟨hmul, hpos, hcont, -⟩ := hch 𝕜
  obtain ⟨h1, -⟩ := hnh 𝕜 μ hμ m
  obtain ⟨h2, -, hNc, -⟩ := hnh 𝕜 μ hμ (m + 1)
  refine ⟨c' / c, div_pos hc0' hc0, fun F hF hi => ?_⟩
  set H : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞ := fun g => F g * ENNReal.ofReal (Θ g) with hHd
  have hH : Measurable H := hF.mul (ENNReal.measurable_ofReal.comp hΘm)
  have hHN : UnipotentLIntegral μ H = F := by
    funext g
    rw [UnipotentLIntegral, hHd]
    simp only [hi _ g (h2 _).1]
    have hm : Measurable fun u : StrictUpperIndexPair₂ (m + 1) → 𝕜 => ENNReal.ofReal (Θ (nN u * g)) := ENNReal.measurable_ofReal.comp (hΘm.comp (hNc.measurable.mul_const g))
    rw [lintegral_const_mul _ hm,
      ← ofReal_integral_eq_lintegral_ofReal (hΘ g).1 (Eventually.of_forall fun u => hΘ0 _), (hΘ g).2, ENNReal.ofReal_one, mul_one]
  have a := T0 μ ν' c' H (hc' H hH)
  rw [hHN, T1 μ hmul hpos hcont (hhg 𝕜 μ hμ (m + 1)).2.2.2.2 (fun k l => (hlin 𝕜 μ hμ k l).2.1) (hlin 𝕜 μ hμ m (m + 1)).2.2.2 H hH] at a
  have b := T2 μ hpos h1 h2 hNc ν c hc (hhg 𝕜 μ hμ m).2.2.2.2 hcont (hlin 𝕜 μ hμ m m).1 H hH
  rw [hHN] at b
  rw [a, b, ← mul_assoc, ← ENNReal.ofReal_mul (div_pos hc0' hc0).le, div_mul_cancel₀ _ hc0.ne']

theorem mp_real (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x) {t : 𝕜} (ht : t ≠ 0) (r : ℝ) : mp t (r : ℂ) = ((md t ^ r : ℝ) : ℂ) := by
  rw [mp, Real.rpow_def_of_pos (hpos t ht), Complex.ofReal_exp]; push_cast; ring_nf

theorem D_eq {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) : dg (fun i => Units.mk0 _ (h i)) = D t := (gm_eq _ rfl).symm

theorem inner_integrand_eq_weight_smul (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x) (F : GL (Fin n) 𝕜 → ℂ) (o : GL (Fin n) 𝕜) {t : Fin n → 𝕜} (h : ∀ i, t i ≠ 0) :
    inI F o t = (wn n t).toNNReal • F (D t * o) := by
  have e : ∏ i : Fin n, mp (t i) (2 * i.val - n) = ((wn n t : ℝ) : ℂ) := by
    rw [wn, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mp_real hpos (h i)]; push_cast; rfl
  rw [inI, dif_pos h, D_eq h, e, NNReal.smul_def, Real.coe_toNNReal _ (wn_nonneg t), Complex.real_smul, mul_comm]
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
