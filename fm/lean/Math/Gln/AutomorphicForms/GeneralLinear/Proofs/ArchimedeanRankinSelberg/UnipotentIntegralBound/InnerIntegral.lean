import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.UnipotentIntegralBound.TelescopingProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.IntegrandComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.RootProductBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.UnipotentCoordinates
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.IntegrationByParts
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.Measurability

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem unitary_longElement : IsUnitaryGL (wl n : GL (Fin n) 𝕜) := by
  show ((1 : Matrix _ _ 𝕜).submatrix Fin.revPerm (Equiv.refl _)) * ((1 : Matrix _ _ 𝕜).submatrix Fin.revPerm (Equiv.refl _)).conjTranspose = 1
  rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv]; simp

theorem unitary_up (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) : IsUnitaryGL (up n.le_succ o) := by
  have h : ∀ i j, ∑ k, o.val i k * star (o.val j k) = (1 : Matrix (Fin n) (Fin n) 𝕜) i j := fun i j => by
    rw [← ho, Matrix.mul_apply]; rfl
  unfold IsUnitaryGL
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [conjTranspose_apply]
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => simp [LastRowIntegrationFormula.up_lc, LastRowIntegrationFormula.upper_left_embedding_last_last]
    | cast b => simp [LastRowIntegrationFormula.up_lc, LastRowIntegrationFormula.upper_left_embedding_last_last, LastRowIntegrationFormula.up_cl, Matrix.one_apply, (Fin.castSucc_lt_last b).ne']
  | cast a =>
    induction b using Fin.lastCases with
    | last => simp [LastRowIntegrationFormula.up_lc, LastRowIntegrationFormula.upper_left_embedding_last_last, LastRowIntegrationFormula.up_cl, Matrix.one_apply, (Fin.castSucc_lt_last a).ne]
    | cast b => simp only [LastRowIntegrationFormula.up_cc, LastRowIntegrationFormula.up_cl, h]; simp [Matrix.one_apply]

theorem vectorUnipotent_zero : (ur (0 : Fin n → 𝕜)) = 1 := by
  refine Units.ext ?_
  rw [JacquetIntegralRowDerivative.rowUnipotent_val_eq_of]
  ext a b
  induction b using Fin.cases <;> simp [Matrix.one_apply]

theorem mp_one {x : 𝕜} (h : ‖x‖ = 1) (s : ℂ) : mp x s = 1 := by simp [mp, md, h]

theorem nN_meas [MeasurableSpace 𝕜] [BorelSpace 𝕜] : Measurable (nN : ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) → GL (Fin n) 𝕜) := by
  refine LastRowIntegrationFormula.gm_meas.comp ?_
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun b => ?_
  by_cases h1 : a = b
  · simp [h1]
  · by_cases h2 : a < b
    · simp only [h1, h2, if_false, dif_pos]; exact measurable_pi_apply _
    · simp [h1, h2]

theorem norm_det_longElement_mul_unipotent (z : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) : ‖((wl n : GL (Fin n) 𝕜) * nN z).val.det‖ = 1 := by
  rw [Units.val_mul, Matrix.det_mul, IwasawaDeterminantBound.det_uni _ (UnipotentGroupHaarMeasure.nN_uni z), mul_one, IwasawaDeterminantBound.norm_det_eq_one_of_unitary₂ _ unitary_longElement]

theorem inner [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (hk1d : JacquetFunctionals.InducedSpaceStability) (hk2 : JacquetFunctionals.St_k2) (hres : JacquetFunctionals.St_res) (L : List CharacterEntry) (C : ℝ)
    (hC : ∀ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, ∀ B : ℝ, (∀ o, IsUnitaryGL o → ‖f o‖ ≤ B) →
      Integrable (fun x => f (wl n * nN x)) (Measure.pi fun _ => μ) ∧ ∫ x, ‖f (wl n * nN x)‖ ∂(Measure.pi fun _ => μ) ≤ C * B)
    (f : GL (Fin (n + 1)) 𝕜 → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L) (B : ℝ) (hB : ∀ o, IsUnitaryGL o → ‖f o‖ ≤ B) (o : GL (Fin (n + 1)) 𝕜) (ho : IsUnitaryGL o) :
    ∫⁻ z, ‖f (up (Nat.le_succ n) (wl n * nN z) * o)‖ₑ ∂(Measure.pi fun _ => μ) ≤ ENNReal.ofReal (C * B) := by
  have h1 : (fun x => f (x * ((sg (n + 1))⁻¹ * o))) ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n + 1) L := (hk1d 𝕜 (n + 1) L f f hf hf).2.2.2.2 _
  have h2 := (hres 𝕜 n L 0).1 _ h1
  have e : ∀ h : GL (Fin n) 𝕜, ‖h.val.det‖ = 1 → JacquetFunctionals.res (fun x => f (x * ((sg (n + 1))⁻¹ * o))) 0 h = f (up (Nat.le_succ n) h * o) := fun h hh => by
    simp only [JacquetFunctionals.res]
    rw [mp_one hh, mul_one, vectorUnipotent_zero, mul_one, mul_assoc, mul_inv_cancel_left]
  obtain ⟨h3, h4⟩ := hC _ h2 B fun o' ho' => by
    rw [e o' (IwasawaDeterminantBound.norm_det_eq_one_of_unitary₂ _ ho')]
    exact hB _ ((hk2 𝕜 (n + 1)).2.1 _ _ (unitary_up o' ho') ho).2.2
  simp only [e _ (norm_det_longElement_mul_unipotent _)] at h3 h4
  rw [← ofReal_integral_norm_eq_lintegral_enorm h3]
  exact ENNReal.ofReal_le_ofReal h4

end GeneralLinearForms.Proofs₂.TelescopingExponentProduct₂
