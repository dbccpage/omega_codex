import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.TransposeInverseInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.TriangularIntegrals.CyclicConjugation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ENNReal NNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DualZetaIntegralInversion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.LongWeylElement GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {r : ℕ}

theorem block_matrix_eq_embedding (x : GL (Fin r) 𝕜) (Y : Fin r → Fin (r + 1 - r - 1) → 𝕜) : hY (n := r + 1) x Y = up r.le_succ x := by
  unfold hY
  apply GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_eq
  ext a b
  refine Fin.lastCases ?_ (fun i => ?_) a
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [upper_left_embedding_last_last]; simp
    · rw [up_lc]
      have : Fin.last r ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
      simp [this]
  · refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [up_cl]; simp
    · rw [up_cc]; simp

theorem integral_matrixMeasure_empty_columns [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] (g : (Fin r → Fin (r + 1 - r - 1) → 𝕜) → ℂ) (Y₀ : Fin r → Fin (r + 1 - r - 1) → 𝕜) :
    ∫ Y, g Y ∂muM μ r (r + 1 - r - 1) = g Y₀ := by
  haveI : IsEmpty (Fin (r + 1 - r - 1)) := ⟨fun i => by have := i.2; omega⟩
  have h1 : (Measure.pi fun _ : Fin (r + 1 - r - 1) => μ) = Measure.dirac default := Measure.pi_of_empty _ _
  have hp : IsProbabilityMeasure (muM μ r (r + 1 - r - 1)) := by
    unfold muM; rw [h1]; infer_instance
  have hc : g = fun _ => g Y₀ := by funext Y; rw [Subsingleton.elim Y Y₀]
  rw [hc]; simp

lemma longWeylElement_apply₂ {n : ℕ} (a b : Fin n) : (wl n : GL (Fin n) 𝕜).val a b = if Fin.rev a = b then 1 else 0 := by
  simp [wl, one_apply]

theorem sg_pow_mul_up_wl : sg (r + 1) ^ r * up r.le_succ (wl r) = (wl (r + 1) : GL (Fin (r + 1)) 𝕜) := by
  apply Units.ext
  rw [GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability.rotation_pow_mul_val_eq_submatrix]
  ext a b
  rw [submatrix_apply, id, longWeylElement_apply₂]
  refine Fin.cases ?_ (fun i => ?_) a
  · have e : ((finRotate (r + 1)) ^ r) 0 = Fin.last r := Fin.ext (by rw [GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability.rv (Nat.lt_succ_self r)]; simp)
    rw [e, Fin.rev_zero]
    refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [upper_left_embedding_last_last]; simp
    · rw [up_lc, if_neg (Fin.castSucc_lt_last j).ne']
  · have e : ((finRotate (r + 1)) ^ r) i.succ = i.castSucc := Fin.ext (by
      rw [GeneralLinearForms.Proofs₂.TriangularIntegralIntegrability.rv (Nat.lt_succ_self r), if_neg (by simp)]; simp; omega)
    rw [e, Fin.rev_succ]
    refine Fin.lastCases ?_ (fun j => ?_) b
    · rw [up_cl, if_neg (Fin.castSucc_lt_last _).ne]
    · rw [up_cc, longWeylElement_apply₂]; simp

lemma modulus_det_longWeyl_mul_transposeInv (x : GL (Fin r) 𝕜) : md (wl r * transposeInverse₃ x).val.det = (md x.val.det)⁻¹ := by
  have w : md (wl r : GL (Fin r) 𝕜).val.det = 1 := by
    have h := congrArg (fun g : GL (Fin r) 𝕜 => md g.val.det) (longWeylElement_mul_self (R := 𝕜) (n := r))
    simp only [Units.val_mul, det_mul, modulus_mul₅, Units.val_one, det_one] at h
    have h1 : md (1 : 𝕜) = 1 := by simp [md]
    rw [h1] at h
    have h0 : 0 ≤ md (wl r : GL (Fin r) 𝕜).val.det := by unfold md; positivity
    nlinarith
  have t : (transposeInverse₃ x).val.det = (x.val.det)⁻¹ := by
    have h := congrArg Units.val (det_invTranspose x)
    simpa using h
  rw [Units.val_mul, det_mul, modulus_mul₅, w, one_mul, t, modulus_inv₂]

lemma mp_of {t t' : 𝕜} (h : md t' = (md t)⁻¹) (a : ℂ) : mp t' a = mp t (-a) := by
  unfold mp; rw [h, Real.log_inv]; push_cast; ring_nf

theorem key [MeasurableSpace 𝕜] (μ : Measure 𝕜) [SigmaFinite μ] (W : GL (Fin (r + 1)) 𝕜 → ℂ) (W' : GL (Fin r) 𝕜 → ℂ) (s : ℂ) (x : GL (Fin r) 𝕜) :
    archDualZetaIntegrand μ W W' (1 - s) (wl r * transposeInverse₃ x) = archZetaIntegrand r.le_succ (dl W) (dl W') s x := by
  unfold archDualZetaIntegrand archZetaIntegrand dl
  rw [integral_matrixMeasure_empty_columns μ _ 0, block_matrix_eq_embedding, map_mul, ← mul_assoc, sg_pow_mul_up_wl, invTranspose_blockEmbed, mp_of (modulus_det_longWeyl_mul_transposeInv x)]
  congr 2
  push_cast; ring

theorem main : DualLocalIntegralEqIntegralOfDuals := by
  intro 𝕜 _ _ _ μ hμ r ν hν W W' s
  have h := inv μ ν hν (archDualZetaIntegrand μ W W' (1 - s))
  have e : (fun x => archDualZetaIntegrand μ W W' (1 - s) (wl r * transposeInverse₃ x)) = archZetaIntegrand r.le_succ (dl W) (dl W') s := funext (key μ W W' s)
  rw [e] at h
  exact ⟨h.1.symm, h.2.symm⟩

end GeneralLinearForms.Proofs₂.DualZetaIntegralInversion
