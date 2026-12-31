import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.UnfoldedIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.Proofs₂.RankinSelbergWhittakerCutoff GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity
open scoped Pointwise

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {M : (Ad k)ˣ} {α : G k n → ℝ}

omit [AdeleTopologyProperties k] in
theorem logNormDet_diagonal (b : ConverseTheoremPreliminaries.St_base) (τ : Fin n → (Ad k)ˣ) : lnd (dg τ : G k n) = ∑ i, ln (τ i) := by
  unfold lnd
  rw [(b.mat _ n).dg.2.1]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => have := (b.ln k).mul 1 1; simpa using this
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, (b.ln k).mul, ih]

theorem ofReal_le_amgm_bound (a W l A L e₁ e₂ : ℝ) (ha : 0 ≤ a) (hA : a ≤ A) (hW : 0 ≤ W) (hl : 0 < l) (hL : Real.exp (-e₂) ≤ L) :
    ENNReal.ofReal (a * W) ≤ ENNReal.ofReal A * (ENNReal.ofReal (l⁻¹ * Real.exp (-e₁) * L) * ENNReal.ofReal (W ^ 2 * Real.exp (e₁ + e₂)) + ENNReal.ofReal l) := by
  have hL0 : 0 ≤ L := (Real.exp_pos _).le.trans hL
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hl.le, ← ENNReal.ofReal_mul (ha.trans hA)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul hA ?_ hW (ha.trans hA))
  have h1 : l⁻¹ * W ^ 2 = l⁻¹ * Real.exp (-e₁) * Real.exp (-e₂) * (W ^ 2 * Real.exp (e₁ + e₂)) := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_neg]; field_simp
  have h2 : W ≤ l⁻¹ * W ^ 2 + l := by
    rw [← sub_nonneg, show l⁻¹ * W ^ 2 + l - W = l⁻¹ * ((W - l / 2) ^ 2 + 3 / 4 * l ^ 2) by field_simp; ring]
    positivity
  refine h2.trans ?_
  rw [h1]
  gcongr

theorem tor (b : ConverseTheoremPreliminaries.St_base) (hnk : RankinSelbergIntegrals.UnipotentCompactSetClopen) (hmod : ReductionTheory.St_mod) (nsf : PoincareParseval.UnipotentQuotientFiniteMeasure) (pos : 0 < n) (K : KernelsHeckeCharacters.Ker M α) (S : Finset (Pl k)) (s : AdelicBoundedContinuous k n) (hs : IsInvariantRationalUnipotentFromRow n s) (x : ℝ)
    (hun : ∀ Φ : (Fin n → EE k) → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → Φ 0 = 0 → (∀ y, 0 ≤ Φ y) →
      ∫⁻ g in {g | (∀ u ∉ S, NK u g) ∧ RankinSelbergIntegrals.cut M (lastRow₄ g)}, ENNReal.ofReal (Φ (pinf ∘ lastRow₄ g) * ‖co 1 0 s g‖ ^ 2 * Real.exp (x * lnd g)) ∂qm k n 0 < ⊤)
    (Y : Set (GL (Fin n) (EE k))) (hY : IsCompact Y) : ∃ C : ℝ, ∀ τ : Fin n → (Ad k)ˣ, τ ⟨n - 1, by omega⟩ = 1 → (∀ v, gv v (dg τ : G k n) = 1) → ∀ y ∈ Y,
      ‖cv α (co 1 0 s) (dg τ * jE y)‖ ≤ C * Real.exp ((∑ i : Fin n, ((n : ℝ) - 1 - 2 * i.val - x) * ln (τ i)) / 2) := by
  have Cm := b.cmp k n
  obtain ⟨Φ, Φd, Φs, Φz, Φ0, Φ1⟩ := bump (lastRow₄ '' (Y * glInfiniteComponent '' tsupport α)) ((hY.mul (K.cpt.isCompact.image Cm.cont.1)).image (continuous_lastRow₅ pos))
    fun ⟨g, _, e⟩ => lastRow_ne_zero₃ (b.mat _ n) pos g e
  have hI := hun Φ Φd Φs Φz Φ0
  rw [← lintegral_indicator (set_meas b hnk pos S)] at hI
  change ∫⁻ g, fU S M Φ s x g ∂qm k n 0 < ⊤ at hI
  have fm := measurable_fU (M := M) b hnk pos S Φd.continuous s x
  have fi := unfoldedIntegrand_invariant (M := M) b pos S Φ hs x
  have hΩ : IsCompact (jE '' Y * tsupport α) := (hY.image Cm.cont.2.1).mul K.cpt.isCompact
  obtain ⟨C₁, hC₁, hns⟩ := (nsf k n _ hΩ).2
  obtain ⟨A, hA⟩ := K.cont.bounded_above_of_compact_support K.cpt
  obtain ⟨L, hL⟩ := hΩ.bddAbove_image (f := fun z : G k n => Real.exp (-(x * lnd z)))
    (Real.continuous_exp.comp (continuous_const.mul (BandIdentitySeriesBounds.continuous_logDet₃ b.ln)).neg).continuousOn
  set D : ℝ≥0∞ := ENNReal.ofReal A * (ENNReal.ofReal L * (C₁ * ∫⁻ g, fU S M Φ s x g ∂qm k n 0) + Measure.haar (jE '' Y * tsupport α)) with hD
  have hDt : D ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hC₁.ne hI.ne), hΩ.measure_lt_top.ne⟩)
  refine ⟨D.toReal, fun τ h1 h2 y hy => ?_⟩
  set l := Real.exp ((∑ i : Fin n, ((n : ℝ) - 1 - 2 * i.val - x) * ln (τ i)) / 2) with hl
  have l0 : 0 < l := Real.exp_pos _
  have k1 : ∫⁻ z in jE '' Y * tsupport α, fU S M Φ s x (dg τ * z) ∂Measure.haar ≤
      C₁ * (ENNReal.ofReal (Real.exp (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (τ i))) * ∫⁻ g, fU S M Φ s x g ∂qm k n 0) := by
    rw [← (hmod k n).1 _ τ fm fi]
    exact (hns _ (fm.comp (measurable_const_mul _)) (invariant_diagonal_translate b fi τ)).trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  have k2 : ENNReal.ofReal (l⁻¹ * Real.exp (-(x * lnd (dg τ : G k n))) * L) * ENNReal.ofReal (Real.exp (∑ i, ((n : ℝ) - 1 - 2 * i.val) * ln (τ i))) = ENNReal.ofReal l * ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ENNReal.ofReal_mul l0.le, mul_right_comm]
    congr 2
    rw [hl, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, logNormDet_diagonal b, Finset.mul_sum]
    congr 1
    simp only [sub_mul _ x, Finset.sum_sub_distrib]
    ring
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hDt, ofReal_norm, convolution_translate₂]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc _ ≤ ∫⁻ z, (jE '' Y * tsupport α).indicator (fun z => ENNReal.ofReal A * (ENNReal.ofReal (l⁻¹ * Real.exp (-(x * lnd (dg τ : G k n))) * L) * fU S M Φ s x (dg τ * z)
        + ENNReal.ofReal l)) z ∂Measure.haar := by
        refine lintegral_mono fun z => ?_
        by_cases hz : α ((jE y)⁻¹ * z) = 0
        · simp [hz]
        have hm : z ∈ jE '' Y * tsupport α := ⟨_, ⟨y, hy, rfl⟩, _, subset_tsupport _ hz, mul_inv_cancel_left _ z⟩
        have hv := fU_apply_eq_ofReal_norm_sq_mul_exp b pos K S Φ s x τ h1 h2 y _ hz (Φ1 _ ⟨_, Set.mul_mem_mul hy ⟨_, subset_tsupport _ hz, rfl⟩, rfl⟩)
        rw [mul_inv_cancel_left] at hv
        rw [Set.indicator_of_mem hm, hv, ← ofReal_norm, norm_mul, BandIdentitySeriesBounds.logDet_mul₄ b.ln, mul_add x]
        exact ofReal_le_amgm_bound _ _ l A L _ _ (norm_nonneg _) (by simpa using hA _) (norm_nonneg _) l0 (hL ⟨z, hm, rfl⟩)
    _ = ENNReal.ofReal A * (ENNReal.ofReal (l⁻¹ * Real.exp (-(x * lnd (dg τ : G k n))) * L) * ∫⁻ z in jE '' Y * tsupport α, fU S M Φ s x (dg τ * z) ∂Measure.haar
        + ENNReal.ofReal l * Measure.haar (jE '' Y * tsupport α)) := by
        rw [lintegral_indicator hΩ.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
    _ ≤ D * ENNReal.ofReal l := by
        rw [hD, mul_assoc (ENNReal.ofReal A)]
        refine mul_le_mul_right ((add_le_add_left (mul_le_mul_right k1 _) _).trans_eq ?_) _
        rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal _), k2]
        ring

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
