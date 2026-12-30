import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.SplitWeight
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertPlaceSpherical.LocalComponent
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.MirabolicSupport
import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.TestFunctionFactorization
import Gln.ArtinConjecture.GaloisFields.TraceFormula.TestFunctionBounds.LocalBoundedness
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.SplitPlaces
set_option autoImplicit false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitRieszShellFunction
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

variable {k : Fld} [NumberField k] [IsCMField k]

theorem det_conj {N : ℕ} {K : Type} [Field K] (t : GL (Fin N) K) (s : Matrix (Fin N) (Fin N) K) :
    ((t⁻¹).val * s * t.val).det = s.det := by
  rw [det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, Units.mul_inv, det_one, one_mul]

theorem scalar_val_eq_smul_one {K : Type} [Field K] {N : ℕ} (z : Kˣ) :
    (RamanujanSelberg.blockScalarDiagonal N z : GL (Fin N) K).val = (z : K) • (1 : Matrix (Fin N) (Fin N) K) := by
  ext i j
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal, Matrix.one_apply]

theorem unitTestFunction_eq_ite_conj_mem_glIntegers (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v) {N : ℕ} (hN : 1 ≤ N)
    (t : (g.Qs v h).x.G N) (s : Matrix (Fin N) (Fin N) (g.Qs v h).x.K)
    (h1 : ((g.Qs v h).x.q : ℝ) ^ (-(N : ℝ)) < ‖s.det‖) (h2 : ‖s.det‖ ≤ 1) :
    ∃ Y : (g.Qs v h).x.G N, Y.val = (t⁻¹).val * s * t.val ∧
      ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator (g.Qs v h) t s = if Y ∈ RamanujanSelberg.KO (g.Qs v h).x.v N then 1 else 0 := by
  have hd0 : s.det ≠ 0 := fun e => by
    rw [e, norm_zero] at h1; exact absurd h1 (not_lt.2 (Real.rpow_nonneg (by positivity) _))
  let Y : (g.Qs v h).x.G N := t⁻¹ * Matrix.GeneralLinearGroup.mkOfDetNeZero s hd0 * t
  have hYv : Y.val = (t⁻¹).val * s * t.val := rfl
  have hYd : ‖Y.val.det‖ = ‖s.det‖ := by rw [hYv, det_conj]
  clear_value Y
  refine ⟨Y, hYv, ?_⟩
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SplitWeightDensity.splitCentreMaximalCompactIndicator
  rw [← hYv]
  by_cases hY : Y ∈ RamanujanSelberg.KO (g.Qs v h).x.v N
  · rw [if_pos hY, if_pos]
    refine ⟨1, fun i j => ?_, ?_⟩
    · simpa using ArtinGaloisProofs.WhittakerVectorSizeBound.norm_entry_le_one_of_mem_maximalCompact hY i j
    · simpa using ArtinGaloisProofs.WhittakerVectorSizeBound.norm_det_eq_one_of_mem_maximalCompact₂ hY
  · rw [if_neg hY, if_neg]
    rintro ⟨z, he, hdz⟩
    obtain ⟨x, hx, hxv⟩ := ArtinGaloisProofs.InertOutsideComparison.exists_mem_KO_of_norm_le_one_of_norm_det_eq_one (g.Qs v h).w _ he hdz
    refine hY (ArtinGaloisProofs.WhittakerVectorSizeBound.mem_maximalCompact_of_norm_det_bounds ⟨z, x, ArtinGaloisProofs.a5_e1b.mem_maximalCompact_iff_mem_integralGL.2 hx, ?_⟩ hN (g.Qs v h).D.unif (hYd ▸ h1) (hYd ▸ h2))
    apply Units.ext
    show Y.val = _
    rw [Units.val_mul, hxv, scalar_val_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (Units.ne_zero z), one_smul]

end ArtinGaloisProofs.SplitRieszShellFunction
