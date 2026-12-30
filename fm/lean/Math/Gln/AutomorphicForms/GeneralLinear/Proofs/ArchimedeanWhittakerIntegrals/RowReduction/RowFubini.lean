import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.Properties

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowTensorIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem split {E : Type} [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] (m : ℕ) (i : Fin (m + 1)) (F : (Fin (m + 1) → E) → ℂ)
    (hF : Integrable F (Measure.pi fun _ => ν)) :
    ∫ x, F x ∂(Measure.pi fun _ => ν) = ∫ x' : Fin m → E, ∫ z, F (i.insertNth z x') ∂ν ∂(Measure.pi fun _ => ν) := by
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) i).symm
  have h1 := mp.integral_comp' F
  have h2 : Integrable (fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => E) i).symm p))
      (ν.prod (Measure.pi fun _ : Fin m => ν)) := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [← h1, integral_prod_symm _ h2]
  rfl

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

theorem extendByZero_div_modulus_det_pow₂ (G : GL (Fin (m + 1)) 𝕜 → ℂ) (x : Mx (m + 1) 𝕜) :
    ex0 (fun x => G x * (md (dt x).val ^ ((m : ℝ) / 2) : ℝ)) x / md (of x).det ^ (m + 1) =
      ex0 (fun x => G x * (md (dt x).val ^ ((m : ℝ) / 2 - (m + 1)) : ℝ)) x := by
  by_cases h : IsUnit (of x)
  · have hd : (dt h.unit).val = (of x).det := rfl
    have hne : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
    have hp : 0 < md (of x).det := GeneralLinearForms.Proofs₂.ArchimedeanCharacterProperties.md_pos hne
    simp only [ex0, dif_pos h, hd]
    have : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_sub hp, Real.rpow_natCast]
    push_cast
    ring
  · simp [ex0, h]

theorem extendByZero_mul₃ (c : Mx (m + 1) 𝕜 → ℂ) (G : GL (Fin (m + 1)) 𝕜 → ℂ) (x : Mx (m + 1) 𝕜) :
    ex0 (fun x => c x.val * G x) x = c x * ex0 G x := by
  by_cases h : IsUnit (of x)
  · simp only [ex0, dif_pos h]; rfl
  · simp [ex0, h]

end GeneralLinearForms.Proofs₂.RowTensorIdentity
