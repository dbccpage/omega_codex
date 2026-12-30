import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.FirstRowVectorFields
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.RowVectorFields

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MellinFirstRowVectorField
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

theorem lieDeriv_firstRow_single (c : 𝕜) (V : GL (Fin (1 + l)) 𝕜 → ℂ) (hV : ∀ y g : GL (Fin (1 + l)) 𝕜, Uni y → V (y * g) = ek (c * sup 0 y) * V g)
    (b : Fin l) (x : 𝕜) (t : 𝕜ˣ) :
    lie (MonoidHom.id _) (single i0 (ArchimedeanModels.lw b) x) V (a1 t) =
      if b.val = 0 then 2 * Real.pi * I * dd 𝕜 * (RCLike.re (c * t.val * x) : ℝ) * V (a1 t) else 0 := by
  have hl : 0 < l := by have := b.2; omega
  have e : (fun s : ℝ => V (a1 t * MonoidHom.id _ (Matrix.isUnit_exp ((s : 𝕜) • (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) x))).unit)) =
      fun s : ℝ => ek (c * (t.val * (if (⟨0, hl⟩ : Fin l) = b then (s : 𝕜) * x else 0))) * V (a1 t) := by
    funext s
    have h1 := exp_single_eq_rowUnipotent b x s
    have h2 : (Matrix.isUnit_exp ((s : 𝕜) • (single (i0 : Fin (1 + l)) (ArchimedeanModels.lw b) x))).unit = hi (wv b ((s : 𝕜) * x)) := h1
    rw [MonoidHom.id_apply, h2, a1_hi, hV _ _ (uni_hi _), sup_hi hl]
    rfl
  unfold lie
  rw [e]
  by_cases hb : b.val = 0
  · have hb' : (⟨0, hl⟩ : Fin l) = b := Fin.ext hb.symm
    simp only [if_pos hb, if_pos hb']
    have e2 : (fun s : ℝ => ek (c * (t.val * ((s : 𝕜) * x))) * V (a1 t)) = fun s : ℝ => ek ((s : 𝕜) * (c * t.val * x)) * V (a1 t) := by
      funext s; congr 2; ring
    rw [e2]
    exact ((hasDerivAt_addChar_mul (c * t.val * x)).mul_const _).deriv
  · have hb' : ¬ (⟨0, hl⟩ : Fin l) = b := fun h => hb (by rw [← h])
    simp only [if_neg hb, if_neg hb']
    exact deriv_const _ _

theorem main : FirstRowFieldsOnWhittakerFunction := by
  intro 𝕜 _ l c V hV b t
  unfold elementaryLieDerivative
  rw [lieDeriv_firstRow_single c V hV, lieDeriv_firstRow_single c V hV]
  by_cases hb : b.val = 0
  · simp only [if_pos hb]
    have hd : ((Module.finrank ℝ 𝕜 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos (R := ℝ) (M := 𝕜)).ne'
    have r1 : RCLike.re (c * t.val * (RCLike.I : 𝕜)) = -RCLike.im (c * t.val) := by
      rw [RCLike.mul_re, RCLike.I_re, RCLike.I_im]; ring
    rw [r1, mul_one]
    unfold cc dd
    push_cast
    field_simp
    ring_nf
  · simp only [if_neg hb]; simp

end GeneralLinearForms.Proofs₂.MellinFirstRowVectorField
