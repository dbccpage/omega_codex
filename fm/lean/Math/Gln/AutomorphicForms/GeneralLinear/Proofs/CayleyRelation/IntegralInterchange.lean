import Gln.AutomorphicForms.GeneralLinear.CayleyRelation.ZetaIntegralRecursion
import Gln.AutomorphicForms.GeneralLinear.Proofs.DeterminantOperators.ZetaIntegralWeight

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaMatrixCoefficientInterchange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.WhittakerRays GeneralLinearForms.DeterminantOperators GeneralLinearForms.CayleyRelation GeneralLinearForms.Proofs₂.ZetaIntegralWeightLemmas

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem glIntegral_integral_swap (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (m : Measure (G k n)) [IsFiniteMeasure m]
    (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) (hI : IGc μ F) (K : G k n × GL (Fin n) 𝕜 → ℂ) (hK : Continuous K) (C : ℝ) (hC : ∀ p, ‖K p‖ ≤ C) :
    GeneralLinearIntegral μ (fun y => F y * ∫ z, K (z, y) ∂m) = ∫ z, GeneralLinearIntegral μ (fun y => F y * K (z, y)) ∂m := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have s1 : SigmaFinite μ := inferInstance
  have s2 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have : SigmaFinite (muM μ n n) := by unfold muM; infer_instance
  let P : G k n → Mx n 𝕜 → ℂ := fun z X => ex0 (fun y => F y * K (z, y)) X / md (of X).det ^ n
  have hdet : Continuous (fun y : Mx n 𝕜 => (of y).det) :=
    (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) 𝕜 => y.det)
  have hmd : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _
  have hc : Continuous fun p : G k n × GL (Fin n) 𝕜 => F p.2 * K (p.1, p.2) :=
    (hF.comp continuous_snd).mul hK
  have hP : Integrable (Function.uncurry P) (m.prod (muM μ n n)) := by
    refine Integrable.mono' ((hI.norm.mul_const C).comp_snd m) ?_ (.of_forall fun p => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (GeneralLinearForms.Proofs₂.L_j35.measurable_extendByZero_prod _ hc).div ((Complex.measurable_ofReal.comp
        (hmd.measurable.comp (hdet.measurable.comp measurable_snd))).pow_const n)
    · show ‖ex0 (fun y => F y * K (p.1, y)) p.2 / md (of p.2).det ^ n‖ ≤ ‖ex0 F p.2 / md (of p.2).det ^ n‖ * C
      unfold ex0
      by_cases hu : IsUnit (of p.2)
      · simp only [dif_pos hu]
        rw [norm_div, norm_div, norm_mul, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)) (norm_nonneg _)
      · simp only [dif_neg hu]; simp
  have e1 : ∀ X : Mx n 𝕜, ex0 (fun y => F y * ∫ z, K (z, y) ∂m) X / md (of X).det ^ n = ∫ z, P z X ∂m := by
    intro X
    show _ = ∫ z, ex0 (fun y => F y * K (z, y)) X / md (of X).det ^ n ∂m
    unfold ex0
    by_cases hu : IsUnit (of X)
    · simp only [dif_pos hu]
      rw [integral_div, integral_const_mul]
    · simp only [dif_neg hu]; simp
  unfold GeneralLinearIntegral
  simp_rw [e1]
  rw [← integral_integral_swap hP]

theorem zeta_integral_comm_matrixCoefficient (hg : ArchimedeanWhittakerIntegrals.St_hg) (μ : Measure 𝕜) [hμ : μ.IsAddHaarMeasure] (m : Measure (G k n)) [IsFiniteMeasure m] (j : GL (Fin n) 𝕜 →* G k n)
    (hj : Continuous j) (φ : G k n → ℂ) (hφ : SpinorDefinitions.Bc φ) (Ψ : Mx n 𝕜 → ℂ) (hΨ : Cpt Ψ) (x : CharacterEntry) (g : G k n) :
    GodementJacquetIntegralLeft μ j (fun y => ∫ z, φ (z * y) * conj (φ z) ∂m) Ψ x g = ∫ z, GodementJacquetIntegralLeft μ j φ Ψ x (z * g) * conj (φ z) ∂m := by
  obtain ⟨hc, C, hC⟩ := hφ
  obtain ⟨ν, -, -, -, hν⟩ := hg 𝕜 μ hμ n
  simp only [localZetaIntegral_eq_integral_weight]
  have := glIntegral_integral_swap μ m (wF Ψ x) (wF_cont Ψ hΨ.1 x) (wF_int μ Ψ hΨ x) (fun p => φ (p.1 * (g * j p.2)) * conj (φ p.1))
    ((hc.comp (continuous_fst.mul (continuous_const.mul (hj.comp continuous_snd)))).mul (continuous_conj.comp (hc.comp continuous_fst)))
    (C * C) (fun p => by
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hC _) (hC _) (norm_nonneg _) ((norm_nonneg _).trans (hC 1)))
  rw [this]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show GeneralLinearIntegral μ (fun y => wF Ψ x y * (φ (z * (g * j y)) * conj (φ z))) = GeneralLinearIntegral μ (fun y => wF Ψ x y * φ (z * g * j y)) * conj (φ z)
  rw [(hν _).2, (hν _).2, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show wF Ψ x y * (φ (z * (g * j y)) * conj (φ z)) = wF Ψ x y * φ (z * g * j y) * conj (φ z)
  rw [mul_assoc z g, mul_assoc]

theorem weak_parameter_condition_of_matrix_coefficient (hg : ArchimedeanWhittakerIntegrals.St_hg) (hD : DeterminantOperatorTestFunctions) (m : Measure (G k n)) [IsFiniteMeasure m] (j : GL (Fin n) 𝕜 →* G k n)
    (hj : Continuous j) (φ : G k n → ℂ) (hφ : SpinorDefinitions.Bc φ) (l : Multiset ℂ) (h : WAt j φ l) :
    WAt j (fun y => ∫ z, φ (z * y) * conj (φ z) ∂m) l := by
  intro μ hμ β x g hβ
  rw [zeta_integral_comm_matrixCoefficient hg μ m j hj φ hφ _ (hD 𝕜 n β hβ).1.1, zeta_integral_comm_matrixCoefficient hg μ m j hj φ hφ _ hβ.1, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  show GodementJacquetIntegralLeft μ j φ (MatrixDetOperator β) (x + e1 𝕜) (z * g) * conj (φ z) = _ * (GodementJacquetIntegralLeft μ j φ β x (z * g) * conj (φ z))
  rw [h μ hμ β x (z * g) hβ, mul_assoc]

theorem main : AdelicAnalysis.St_cmp → ArchimedeanWhittakerIntegrals.St_hg → ReductionTheory.ReductionTheoryDef4 → GodementJacquet.BandVolumeFinite → DeterminantOperators.ArchimedeanInclusionContinuous → DeterminantOperators.DeterminantOperatorTestFunctions → St_Wpi := by
  intro _ hg _ hb hjC hD k _ _ _ n T M a φ l hn hV hW
  have fin : IsFiniteMeasure ((qm k n n).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1}) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (hb k n hn).1 0 1⟩
  have e : SpinorDefinitions.TranslatedInnerProduct φ φ = fun y => ∫ z, φ (z * y) * conj (φ z) ∂((qm k n n).restrict {g | lnd g ∈ Set.Icc (0 : ℝ) 1}) := by
    funext y
    unfold SpinorDefinitions.TranslatedInnerProduct per
    simp
  rw [e]
  intro σ
  obtain ⟨h1, h2, h3⟩ := hW σ
  exact ⟨h1, fun e => weak_parameter_condition_of_matrix_coefficient hg hD _ _ ((hjC k n σ).1 e) φ hV.bc _ (h2 e),
    fun e he he' => weak_parameter_condition_of_matrix_coefficient hg hD _ _ ((hjC k n σ).2 e he he') φ hV.bc _ (h3 e he he')⟩

end GeneralLinearForms.Proofs₂.ZetaMatrixCoefficientInterchange
