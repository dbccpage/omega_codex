import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.FirstRowMatrix

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionLeftSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.RowReductionRightSide

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem point (W : GL (Fin (l + 2)) 𝕜 → ℂ) (hW : IsWhittakerTypeWithGauges 1 W) (k : 𝕜ˣ → ℂ) (a : 𝕜ˣ) (Φ : (Fin (l + 2) → 𝕜) → ℂ) (t : 𝕜) (c : Fin (l + 1) → 𝕜) :
    iLa W k a Φ ShiftedStandardRows (Fin.cons t c) = Φ (Fin.cons t c) * ek (c 0) * L3 W k a 1 0 (t, 0) := by
  unfold iLa
  rw [cons_cons_eq_firstRowMatrix]
  by_cases ht : t = 0
  · subst ht
    have : ¬ IsUnit (of (FirstRowMatrix₆ (0 : 𝕜) c)) := by rw [Matrix.isUnit_iff_isUnit_det, det_firstRowMatrix₂]; simp
    unfold ex0 L3 uk
    rw [dif_neg this]; simp
  · have hv : (FirstRowMatrix₆ t c : Mx (l + 2) 𝕜) = ((gm (FirstRowMatrix₆ t c) : GL (Fin (l + 2)) 𝕜).val : Mx (l + 2) 𝕜) := by
      rw [gm_val _ (by rw [det_firstRowMatrix₂]; exact ht)]; rfl
    have hd : dt (gm (FirstRowMatrix₆ t c) : GL (Fin (l + 2)) 𝕜) = Units.mk0 t ht := by
      apply Units.ext
      show (gm (FirstRowMatrix₆ t c) : GL (Fin (l + 2)) 𝕜).val.det = t
      rw [gm_val _ (by rw [det_firstRowMatrix₂]; exact ht), det_firstRowMatrix₂]
    rw [hv, extendByZero_val₃, hd, fac t c ht, hW.2.1 _ _ (unipotent_firstRowMatrix_one c).1, (unipotent_firstRowMatrix_one c).2, one_mul]
    unfold L3 uk
    rw [dif_neg ht, mul_one]
    have e4 : ((l + 1 : ℕ) : ℝ) / 2 - (((l + 1 : ℕ) : ℝ) + 1) = -(((l + 2 : ℕ) : ℝ) - 1) / 2 - 1 := by push_cast; ring
    rw [e4]
    simp only [Units.val_mk0]
    ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem main : LeftIntegrandIntegrable → LeftIntegralEvaluation := by
  intro hb 𝕜 _ _ _ μ hμ l W k hW hk a Φ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hi := (hb 𝕜 μ hμ (l + 1) 1 W k hW hk a Φ).1 ShiftedStandardRows
  rw [in_cons μ (l + 1) _ hi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [point W hW k a Φ t]
  rw [integral_mul_const]
  rfl

end GeneralLinearForms.Proofs₂.RowReductionLeftSide
