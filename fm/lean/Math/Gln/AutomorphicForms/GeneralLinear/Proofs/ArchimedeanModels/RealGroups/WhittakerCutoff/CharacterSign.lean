import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.ConvolutionValues
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.ReductionToGL1

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.LongWeylElement

open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (ch0 md_pos)

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

lemma d1_val (t : 𝕜) (h : t ≠ 0) (i j : Fin 1) : (d1 t h).val i j = t := by
  rw [Subsingleton.elim i j]; simp [d1, dg]

lemma auxiliaryMatrix_eq_of_ne_zero (t : 𝕜) (h : t ≠ 0) (y : Fin (m + 1 - 1 - 1) → 𝕜) : uj (n := m + 1) 0 t y = hY (d1 t h) (fun _ => y) := by
  unfold uj hY
  congr 1
  funext a b
  by_cases ha : a.val = 0
  · have ha' : a.val < 1 := by omega
    rw [if_pos ha, dif_pos ha']
    by_cases hb : b.val = 0
    · have hb' : b.val < 1 := by omega
      rw [if_pos hb, dif_pos hb', d1_val]
    · have hb' : ¬ b.val < 1 := by omega
      rw [if_neg hb, dif_neg hb']
      by_cases hc : 1 < b.val
      · have hc' : 0 + 2 ≤ b.val := by omega
        rw [dif_pos hc', dif_pos hc]
        congr 1
      · have hc' : ¬ 0 + 2 ≤ b.val := by omega
        rw [dif_neg hc', dif_neg hc]
  · have ha' : ¬ a.val < 1 := by omega
    rw [if_neg ha, dif_neg ha']

lemma mp_real {t : 𝕜} (h : t ≠ 0) (σ : ℝ) : mp t (σ : ℂ) = ((md t ^ σ : ℝ) : ℂ) := by
  unfold mp
  rw [Real.rpow_def_of_pos (md_pos h), Complex.ofReal_exp]
  congr 1
  push_cast
  ring

lemma mp_add (t : 𝕜) (a b : ℂ) : mp t (a + b) = mp t a * mp t b := by
  unfold mp; rw [← Complex.exp_add]; congr 1; ring

lemma character_sign_mul_eq_modulusCpow (s : ℂ) (t : 𝕜) (h : t ≠ 0) (n : ℕ) : ch ((0 : ℤ), s) (eps 𝕜 n * Units.mk0 t h) = mp t s := by
  rw [ch0]
  unfold mp
  have : ‖((eps 𝕜 n : 𝕜ˣ) : 𝕜)‖ = 1 := by simp [eps]
  rw [Units.val_mul, modulus_mul_of_norm_eq_one this]
  rfl

end GeneralLinearForms.Proofs₂.WhittakerCutoffKernel
