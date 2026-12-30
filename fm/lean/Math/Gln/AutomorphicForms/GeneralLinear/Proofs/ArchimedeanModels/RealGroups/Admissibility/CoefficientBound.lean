import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.InductionStep.EisensteinLinearity

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityCoefficientBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw IGc_iff_integrable_cw lam)
open GeneralLinearForms.Proofs₂.RealClassPreservation
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (continuous_place_embedding)

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {A : UniformInfinitePlaces k 𝕜 ι} {i : ι} {F : GL (Fin n) 𝕜 → ℂ}

theorem continuous_lastCoordinate (p : ℕ) : Continuous (lastEntry : (Fin p → Ad k) → Ad k) := by
  unfold lastEntry
  refine continuous_finsetSum _ fun a _ => ?_
  split_ifs
  · exact continuous_apply a
  · exact continuous_const

theorem step_placeConvolution_comm [μ.IsAddHaarMeasure] (hp : AdelicAnalysis.St_psi) (ha : AdelicAnalysis.St_avg) (hI : Integrable (cw F) (lam μ)) (c : k) (p : ℕ) {w : G k n → ℂ}
    (hw : Continuous w) {C : ℝ} (hC : ∀ g, ‖w g‖ ≤ C) : step c p (cJ μ A i F w) = cJ μ A i F (step c p w) := by
  funext g
  have := sigmaFinite_groupMeasure₂ (n := n) μ
  have := (ha k (Fin p)).prob
  obtain ⟨-, hn, hpc, -⟩ := hp k
  rw [placeConvolution_eq_integral_groupMeasure]
  unfold step avg
  simp only [placeConvolution_eq_integral_groupMeasure]
  have hK : Continuous fun q : (Fin p → Ad k) × GL (Fin n) 𝕜 => w (col p q.1 * g * jA A i q.2) * conj (psi (algebraMap k (Ad k) c * lastEntry q.1)) :=
    (hw.comp ((((GeneralLinearForms.Proofs₂.FourierCoefficientOneStep.cont_col p).comp continuous_fst).mul continuous_const).mul ((continuous_place_embedding A i).comp continuous_snd))).mul
      (continuous_star.comp (hpc.comp (continuous_const.mul ((continuous_lastCoordinate p).comp continuous_fst))))
  have h := swap_par (lam μ) hI ((muP k (Fin p)).restrict (Set.univ.pi fun _ => D0 k))
    (K := fun x h => w (col p x * g * jA A i h) * conj (psi (algebraMap k (Ad k) c * lastEntry x))) (C := C) hK
    (fun x h => by rw [norm_mul, RCLike.norm_conj, hn, mul_one]; exact hC _)
  simp only [mul_assoc] at h ⊢
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact (integral_mul_const _ _).symm.trans (integral_congr_ae (Eventually.of_forall fun y => by ring))

theorem norm_fourierCoefficient_le (hp : AdelicAnalysis.St_psi) (ha : AdelicAnalysis.St_avg) (c : k) {w : G k n → ℂ} {C : ℝ} (hC : ∀ g, ‖w g‖ ≤ C) (j : ℕ) : ∀ g, ‖coF c w j g‖ ≤ C := by
  induction j with
  | zero => exact hC
  | succ j ih =>
    intro g
    refine (ha k _).le _ C fun x => ?_
    rw [norm_mul, RCLike.norm_conj, (hp k).2.1, mul_one]; exact ih _

theorem main : AdelicAnalysis.St_psi → AdelicAnalysis.St_avg → WhittakerCoefficientCommutesWithKernel := by
  intro hp ha k _ _ _ _ 𝕜 _ _ _ μ ι _ A n c i F hμ hF v g
  have hI : Integrable (cw F) (lam μ) := (IGc_iff_integrable_cw μ F).1 (by simpa using hF.2 0)
  have key : ∀ j, coF c (cJ μ A i F v) j = cJ μ A i F (coF c v j) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show step c _ (coF c _ j) = cJ μ A i F (step c _ (coF c _ j))
      rw [ih, step_placeConvolution_comm hp ha hI c _ (GeneralLinearForms.Proofs₂.InductionStepUnfolding.continuous_fourierCoefficient hp ha c v.continuous j) (norm_fourierCoefficient_le hp ha c v.norm_coe_le_norm j)]
  exact congrFun (key _) g

end GeneralLinearForms.Proofs₂.AdmissibilityCoefficientBound
