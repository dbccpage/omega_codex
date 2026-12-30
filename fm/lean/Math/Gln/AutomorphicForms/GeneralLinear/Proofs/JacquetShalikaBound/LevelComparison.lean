import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.PointwiseComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaComparison
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.JacquetShalikaBound

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cut_mono {M N : (Ad k)ˣ} (hN : IsIntegralAdele₂ N.val) {x : Fin n → Ad k} (h : cut (M * N) x) : cut M x := by
  intro i w
  have e : (M⁻¹ : (Ad k)ˣ) = N * (M * N)⁻¹ := by rw [mul_inv, mul_comm M⁻¹, mul_inv_cancel_left]
  rw [e, Units.val_mul, mul_assoc, map_mul, norm_mul]
  exact mul_le_one₀ (hN w) (norm_nonneg _) (h i w)

theorem main : NumberFieldPlaces.St_q1 → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → AdelicAnalysis.TrivialExtensionDatumExists → ReductionTheory.St_mat → ReductionTheory.ReductionTheoryDef3 →
    ReductionTheory.St_eu1 → MirabolicExpansion.St_co1 → MirabolicExpansion.St_co2 → SmoothVectors₃.AllRightTranslationProperties → SmoothVectors₃.St_kf → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → RankinSelbergIntegrals.TranslateMeanProperties → IntegralComparisonCuspForm := by
  intro hq hp hbas hcmp hps havg hdat hmat _ _ hco1 hco2 hrt hkf _ _ k _ _ _ n η φ v a D t M hn hIn hD hB hW hM
  have hb := hbas k
  have hc := hcmp k n
  have hMa := hmat (Ad k) n
  have hco := hco1 k n 1
  have hR := hrt k n
  obtain ⟨hCu, descentField1, hSat⟩ := hIn
  have hS : Sat v φ a := hSat v (by simp)
  have hK : ∀ M, Lev {v} M φ := fun M => level_singleton_of_maximalCompact_invariant hc hS.2.1 M
  obtain ⟨hd1, hd2⟩ := diagonal_components_eq_one_off_place hMa hB
  obtain ⟨M0, hM0, hL0⟩ := lev_d hc hR hS.2.1 hd1 hd2
  obtain ⟨Mb, hMb, hb1, hb2⟩ := deep hq hp hb v ‖pv v D.val‖
  have n0 : ‖pv v M0.val‖ ≤ 1 := hM0.2.1 v
  have nA : ‖pv v (M0 * Mb).val‖ = ‖pv v M0.val‖ * ‖pv v Mb.val‖ := by rw [Units.val_mul, map_mul, norm_mul]
  have hMd : IsModulus₂ {v} (M0 * Mb) := L_c69.isModulus_mul hM0 hMb
  have hlt : ‖pv v (M0 * Mb).val‖ < 1 := by
    rw [nA]; exact (mul_le_of_le_one_left (norm_nonneg _) n0).trans_lt hb1
  have hleD : ‖pv v (M0 * Mb * D).val‖ ≤ 1 := by
    rw [Units.val_mul, map_mul, norm_mul, nA, mul_assoc]
    exact mul_le_one₀ n0 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hb2
  have hL1 : Lev {v} (M0 * Mb) (RightTranslationOperator₂ (dg t) φ) := fun y g hy => hL0 y g (near_mono' hy fun w hw => by
    rw [Set.mem_singleton_iff.1 hw, nA]; exact mul_le_of_le_one_right (norm_nonneg _) hb1.le)
  obtain ⟨e, he, H⟩ := kfS (k := k) hkf hdat hmat hn
  obtain ⟨T, ⟨J, iJ, y, c, hT⟩, hT2⟩ := H v (M0 * Mb) D hD hMd hlt hleD
  have h0 : In η Set.univ (fun _ => 0) (RightTranslationOperator₂ (dg t) φ) :=
    SmoothVectorInvariantSpace.mem_invariantSpace_rightTranslation hc hR (fun w hw => absurd (Set.mem_univ w) hw) ⟨hCu, descentField1, fun w hw => absurd (Set.mem_univ w) hw⟩
  obtain ⟨t1, t2, t3⟩ := hT2 (RightTranslationOperator₂ (dg t) φ) h0.1.1 hL1
  obtain ⟨c1, c2⟩ := in_sum havg hc hR h0.1 h0.2.1 y c
  rw [← hT] at c1 c2
  have hMe : IsModulus₂ {v} ((M0 * Mb) ^ e) := L_c69.isModulus_pow₂ hMd e
  have nM : ‖pv v (M * (M0 * Mb) ^ e).val‖ = ‖pv v ((M0 * Mb) ^ e).val‖ := by
    rw [Units.val_mul, map_mul, norm_mul, hM.2.2 v (by simp), one_mul]
  have nlt : ‖pv v (M * (M0 * Mb) ^ e).val‖ < 1 := by
    rw [nM, Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hlt he.ne'
  refine ⟨T (RightTranslationOperator₂ (dg t) φ), M * (M0 * Mb) ^ e, c1, c2, fun hz => ?_, L_c69.isModulus_mul (L_c69.isModulus_univ hM) (L_c69.isModulus_univ hMe), fun F σ => ?_⟩
  · have h1 := t2 1 (map_one _)
    obtain ⟨L, -, hL⟩ := hco.clm 0
    rw [hz, ← hL 0, map_zero, fourierCoefficient_rightTranslate hco hR, one_mul] at h1
    exact hW h1.symm
  · unfold UnfoldedWhittakerSquareIntegral
    rw [Measure.restrict_univ]
    refine le_trans (lintegral_mono fun g => ?_) (lintegral_indicator_le _ _)
    by_cases hcut : cut (M * (M0 * Mb) ^ e) (lastRow₄ g)
    · rcases pt hb hc hMa hco hco2 hps hR hn v (hmat _ n) t hCu.1 c1.1 hK hd1 hd2 t1 t3 nlt nM.le g hcut with z | ⟨z1, z2⟩
      · rw [one_mul, z]; simp
      · rw [Set.indicator_of_mem (show g ∈ {g | NK v g} from z1), one_mul, ← ofReal_norm, z2, ofReal_norm]
        simp [wt, hcut, cut_mono hMe.2.1 hcut]
    · simp [wt, hcut]

end GeneralLinearForms.Proofs₂.JacquetShalikaComparison
