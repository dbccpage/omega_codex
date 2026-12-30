import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Unfolding.MajorantSteps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Pointwise Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldedMajorantBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant

theorem main : St_base → GaugeTorusIntegralConverges → UnfoldingNonnegative → RationalConjugateCountBound → UnipotentCosetSumMajorant := by
  intro hB hJ hU hC k _ _ _ m A C' hA hAc
  have ho := hB.om k m
  haveI := (hU k m).1
  have hFm : Measurable (TranslateSupMajorant A C') := measurable_translateSupMajorant A C' fun o' => (hAc o').1
  have hFN := invN_majorant hB A C' fun o' => (hAc o').2
  obtain ⟨σ, hσ0, hI⟩ := l1 hB hJ A C' hA
  have hU1 : (1 : G k m) ∈ interior (BoundedEntriesSet₂ 2 : Set (G k m)) := mem_interior_iff_mem_nhds.2 ho.nhd
  have hμU : Measure.haar (interior (BoundedEntriesSet₂ 2 : Set (G k m))) ≠ 0 := (isOpen_interior.measure_pos _ ⟨1, hU1⟩).ne'
  have hμU' : Measure.haar (interior (BoundedEntriesSet₂ 2 : Set (G k m))) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono interior_subset) (ho.cpt 2).measure_lt_top).ne
  obtain ⟨Cc, rc, hCc⟩ := hC k m ((BoundedEntriesSet₂ 2 : Set (G k m)) * (BoundedEntriesSet₂ 2 : Set (G k m))⁻¹) ((ho.cpt 2).mul (ho.cpt 2).inv)
  obtain ⟨R', -, hR'⟩ := logNormDet_bounded_on_boundedSet ho 2
  refine ⟨max Cc 0 * Real.exp (σ * (R' + Cc)) *
    (∫⁻ h, TranslateSupMajorant A C' h * ENNReal.ofReal (Real.exp (σ * lnd h)) ∂qm k m 0).toReal /
      (Measure.haar (interior (BoundedEntriesSet₂ 2 : Set (G k m)))).toReal, rc + ⌈σ * rc⌉₊, fun h => ?_⟩
  obtain ⟨hlnd, s, hs_card, hs⟩ := hCc h
  have hnn : 1 ≤ 1 + nm h := by
    have : 0 ≤ nm h := add_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hSm : Measurable fun y => ∑' γ : RationalUnipotentCosets k m, TranslateSupMajorant A C' (rat γ.out * y) :=
    Measurable.ennreal_tsum fun γ => hFm.comp (measurable_const_mul _)
  have hSinv : ∀ δ : GL (Fin m) k, ∀ g, (fun y => ∑' γ : RationalUnipotentCosets k m, TranslateSupMajorant A C' (rat γ.out * y)) (rat δ * g) =
      (fun y => ∑' γ : RationalUnipotentCosets k m, TranslateSupMajorant A C' (rat γ.out * y)) g := fun δ g => GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing.reidx _ hFN δ g
  have hE := lintegral_tsum_translateSupMajorant_unfold hB hU A C' hAc ((Set.Icc (lnd (jE h) - R') (lnd (jE h) + R')).indicator 1)
    (measurable_one.indicator measurableSet_Icc)
  have hchain := (tsum_mul_haar_le_lintegral_translateSupMajorant A C' hFm ho (jE h) _ interior_subset).trans
    ((lintegral_translate_le_lintegral_indicator (fun y => ∑' γ : RationalUnipotentCosets k m, TranslateSupMajorant A C' (rat γ.out * y)) (jE h) _ isOpen_interior.measurableSet interior_subset).trans
      ((lintegral_indicator_le_lintegral_slab hB _ hSm hSinv (jE h) s hs _ hs_card R' hR').trans
        ((le_of_eq (congrArg (fun z => ENNReal.ofReal (Cc * (1 + nm h) ^ rc) * z) hE)).trans
          (mul_le_mul' le_rfl (lintegral_slab_le_exp_mul_lintegral A C' σ R' (lnd (jE h)) hσ0)))))
  have hexp : Real.exp (σ * (R' - lnd (jE h))) ≤ Real.exp (σ * (R' + Cc)) * (1 + nm h) ^ ⌈σ * rc⌉₊ := by
    have h1 : σ * (R' - lnd (jE h)) ≤ σ * (R' + Cc) + (⌈σ * rc⌉₊ : ℝ) * Real.log (1 + nm h) := by
      have hl0 : 0 ≤ Real.log (1 + nm h) := Real.log_nonneg hnn
      have h2 : -lnd (jE h) ≤ Cc + rc * Real.log (1 + nm h) := (neg_le_abs _).trans hlnd
      have h3 : σ * rc ≤ (⌈σ * rc⌉₊ : ℝ) := Nat.le_ceil _
      nlinarith [mul_le_mul_of_nonneg_right h3 hl0, mul_le_mul_of_nonneg_left h2 hσ0]
    calc _ ≤ Real.exp (σ * (R' + Cc) + (⌈σ * rc⌉₊ : ℝ) * Real.log (1 + nm h)) := Real.exp_le_exp.2 h1
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by linarith)]
  have hcard' : Cc * (1 + nm h) ^ rc ≤ max Cc 0 * (1 + nm h) ^ rc :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) _)
  set I := ∫⁻ h, TranslateSupMajorant A C' h * ENNReal.ofReal (Real.exp (σ * lnd h)) ∂qm k m 0 with hIdef
  have hI' : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI.ne).symm
  have key2 : (∑' γ : RationalUnipotentCosets k m, ⨆ o' ∈ (BoundedEntriesSet₂ C' : Set (G k (m + 1))), ‖A o' (rat γ.out * jE h)‖ₑ) *
      Measure.haar (interior (BoundedEntriesSet₂ 2 : Set (G k m))) ≤
      ENNReal.ofReal (max Cc 0 * Real.exp (σ * (R' + Cc)) * I.toReal * (1 + nm h) ^ (rc + ⌈σ * rc⌉₊)) := by
    refine hchain.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal hcard')
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hexp) le_rfl)).trans (le_of_eq ?_))
    have hm0 : 0 ≤ max Cc 0 * (1 + nm h) ^ rc := mul_nonneg (le_max_right _ _) (pow_nonneg (by linarith) _)
    have he0 : 0 ≤ Real.exp (σ * (R' + Cc)) * (1 + nm h) ^ ⌈σ * rc⌉₊ :=
      mul_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    rw [hI', ← ENNReal.ofReal_mul he0, ← ENNReal.ofReal_mul hm0]
    congr 1
    rw [pow_add, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; ring
  have hpos : 0 < (Measure.haar (interior (BoundedEntriesSet₂ 2 : Set (G k m)))).toReal := ENNReal.toReal_pos hμU hμU'
  rw [show max Cc 0 * Real.exp (σ * (R' + Cc)) * I.toReal / (Measure.haar (interior (BoundedEntriesSet₂ 2 : Set (G k m)))).toReal *
      (1 + nm h) ^ (rc + ⌈σ * rc⌉₊) = (max Cc 0 * Real.exp (σ * (R' + Cc)) * I.toReal * (1 + nm h) ^ (rc + ⌈σ * rc⌉₊)) /
        (Measure.haar (interior (BoundedEntriesSet₂ 2 : Set (G k m)))).toReal by ring,
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_toReal hμU', ENNReal.le_div_iff_mul_le (Or.inl hμU) (Or.inl hμU')]
  exact key2

end GeneralLinearForms.Proofs₂.UnfoldedMajorantBound
