import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.ApproximateIdentity.NormalisedKernel

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanApproximationIteration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw IGc_iff_integrable_cw vl isOpenEmbedding_vl₂ measurableEmbedding_vl)
open GeneralLinearForms.Proofs₂.RealClassPreservation (int_par bd_par cont_par placeConvolution_eq_integral_groupMeasure)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {F : GL (Fin n) 𝕜 → ℂ}

theorem cK (w : AdelicBoundedContinuous k n) (g : G k n) : Continuous fun h : GL (Fin n) 𝕜 => w (g * jA A i h) :=
  w.continuous.comp (continuous_const.mul (GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := n) A i))

theorem S1 (hP : IsNormalisedKernel μ F) (w : AdelicBoundedContinuous k n) : ∃ W : AdelicBoundedContinuous k n, (W : G k n → ℂ) = cJ μ A i F w ∧ ‖W‖ ≤ ‖w‖ := by
  have hj := GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.continuous_place_embedding (n := n) A i
  have hc : Continuous (cJ μ A i F w) := by
    have h := cont_par (X := G k n) (GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ) hP.1 (K := fun g h => w (g * jA A i h))
      (w.continuous.comp (continuous_fst.mul (hj.comp continuous_snd))) (fun g h => w.norm_coe_le_norm _)
    exact h.congr fun g => (placeConvolution_eq_integral_groupMeasure μ A i F w g).symm
  have hb : ∀ g, ‖cJ μ A i F w g‖ ≤ ‖w‖ := by
    intro g
    rw [placeConvolution_eq_integral_groupMeasure]
    have := bd_par (GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ) hP.1 (K := fun h => w (g * jA A i h)) (fun h => w.norm_coe_le_norm _)
    rwa [hP.2.1, one_mul] at this
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc ‖w‖ hb, rfl,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (norm_nonneg _) _⟩

theorem S1' (hP : IsNormalisedKernel μ F) (w : AdelicBoundedContinuous k n) (g : G k n) : ‖cJ μ A i F w g‖ ≤ ‖w‖ := by
  obtain ⟨W, e, h⟩ := S1 A i hP w
  rw [← e]; exact (W.norm_coe_le_norm g).trans h

theorem S2 (hP : IsNormalisedKernel μ F) (u v : AdelicBoundedContinuous k n) (g : G k n) :
    cJ μ A i F ((u - v : AdelicBoundedContinuous k n) : G k n → ℂ) g = cJ μ A i F u g - cJ μ A i F v g := by
  rw [placeConvolution_eq_integral_groupMeasure, placeConvolution_eq_integral_groupMeasure, placeConvolution_eq_integral_groupMeasure, ← integral_sub (int_par _ hP.1 (cK A i u g) fun h => u.norm_coe_le_norm _)
    (int_par _ hP.1 (cK A i v g) fun h => v.norm_coe_le_norm _)]
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]; ring

theorem S3 (hP : IsNormalisedKernel μ F) (v : AdelicBoundedContinuous k n) (δ : ℝ) (hs : ∀ x, F x ≠ 0 → ∀ g, ‖v (g * jA A i x) - v g‖ ≤ δ) (g : G k n) :
    ‖cJ μ A i F v g - v g‖ ≤ δ := by
  have e : cJ μ A i F v g - v g = ∫ h, cw F h * (v (g * jA A i h) - v g) ∂GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ := by
    simp only [mul_sub]
    rw [integral_sub (int_par _ hP.1 (cK A i v g) fun h => v.norm_coe_le_norm _) (hP.1.mul_const _),
      integral_mul_const, hP.2.2, one_mul, placeConvolution_eq_integral_groupMeasure]
  rw [e]
  have := norm_integral_le_of_norm_le (μ := GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ) (f := fun h => cw F h * (v (g * jA A i h) - v g))
    (hP.1.norm.mul_const δ) (Eventually.of_forall fun h => ?_)
  · rwa [integral_mul_const, hP.2.1, one_mul] at this
  · rw [norm_mul]
    by_cases h0 : F h = 0
    · simp [cw, h0]
    · exact mul_le_mul_of_nonneg_left (hs h h0 g) (norm_nonneg _)

theorem fold_bd (b : ι → GL (Fin n) 𝕜 → ℂ) (hP : ∀ i, IsNormalisedKernel μ (b i)) (l : List ι) (w : AdelicBoundedContinuous k n) :
    ∃ W : AdelicBoundedContinuous k n, (W : G k n → ℂ) = l.foldr (fun i w => cJ μ A i (b i) w) w ∧ ‖W‖ ≤ ‖w‖ := by
  induction l with
  | nil => exact ⟨w, rfl, le_rfl⟩
  | cons i l ih =>
    obtain ⟨W, e, h⟩ := ih
    obtain ⟨W', e', h'⟩ := S1 A i (hP i) W
    exact ⟨W', by rw [e', e]; rfl, h'.trans h⟩

theorem exists_foldr_cJ_norm_sub_le (b : ι → GL (Fin n) 𝕜 → ℂ) (hP : ∀ i, IsNormalisedKernel μ (b i)) (v : AdelicBoundedContinuous k n) (δ : ℝ) (hδ : 0 ≤ δ)
    (hv : ∀ i g, ‖cJ μ A i (b i) v g - v g‖ ≤ δ) (l : List ι) :
    ∃ W : AdelicBoundedContinuous k n, (W : G k n → ℂ) = l.foldr (fun i w => cJ μ A i (b i) w) v ∧ ‖W - v‖ ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨v, rfl, by simp⟩
  | cons i l ih =>
    obtain ⟨W, e, h⟩ := ih
    obtain ⟨W', e', -⟩ := S1 A i (hP i) W
    refine ⟨W', by rw [e', e]; rfl, ?_⟩
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro g
    have e2 : (W' - v) g = cJ μ A i (b i) ((W - v : AdelicBoundedContinuous k n) : G k n → ℂ) g + (cJ μ A i (b i) v g - v g) := by
      rw [S2 A i (hP i), BoundedContinuousFunction.coe_sub, Pi.sub_apply, e']; ring
    rw [e2]
    calc _ ≤ ‖cJ μ A i (b i) ((W - v : AdelicBoundedContinuous k n) : G k n → ℂ) g‖ + ‖cJ μ A i (b i) v g - v g‖ := norm_add_le _ _
      _ ≤ l.length * δ + δ := add_le_add ((S1' A i (hP i) _ g).trans h) (hv i g)
      _ = ((i :: l).length : ℝ) * δ := by rw [List.length_cons]; push_cast; ring

theorem continuous_placeInclusion₃ : Continuous (A.infinitePlaceEmbedding₃ i : GL (Fin n) 𝕜 → GL (Fin n) (EE k)) := by
  have h : Continuous (fun x : 𝕜 => (Pi.single i x : ι → 𝕜)) := by
    refine continuous_pi fun l => ?_
    by_cases h : l = i
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id
    · simpa [Pi.single_apply, h] using continuous_const
  exact GeneralLinearForms.Proofs₂.GodementJacquetCoefficients.cont_emb (A.s i) (A.conti.comp h)

end GeneralLinearForms.Proofs₂.ArchimedeanApproximationIteration
