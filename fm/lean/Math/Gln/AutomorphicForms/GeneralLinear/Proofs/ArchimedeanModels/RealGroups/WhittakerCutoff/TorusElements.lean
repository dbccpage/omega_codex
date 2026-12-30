import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.GroupIntegralHolomorphic

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RealWhittakerCutoff
open GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n l : ℕ}

theorem gm_eq (g : GL (Fin n) 𝕜) {M : Mx n 𝕜} (h : of M = g.val) : gm M = g := by
  have hu : IsUnit (of M) := h ▸ g.isUnit
  rw [gm, dif_pos hu]; ext1; rw [IsUnit.unit_spec, h]

theorem cj_zero_eq_a1 (t : 𝕜ˣ) (z : Fin 0 → 𝕜) : (cj 0 t.val z : GL (Fin (1 + l)) 𝕜) = a1 t := by
  refine gm_eq _ ?_
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst hi hj
    have h0 : (Fin.castAdd l (0 : Fin 1) : Fin (1 + l)).val = 0 := by simp [Fin.val_castAdd]
    simp only [of_apply, if_pos h0]
    simp [a1, bl, SymmetricFunctions.dg]
  · have h1 : (Fin.natAdd 1 j : Fin (1 + l)).val ≠ 0 := by simp [Fin.val_natAdd]
    have h2 : (Fin.castAdd l i : Fin (1 + l)) ≠ Fin.natAdd 1 j := by
      intro h; have := congrArg Fin.val h; simp [Fin.val_natAdd, Fin.val_castAdd] at this; omega
    simp only [of_apply, if_neg h1, if_neg h2]
    simp [a1, bl]
  · have h1 : (Fin.natAdd 1 i : Fin (1 + l)).val ≠ 0 := by simp [Fin.val_natAdd]
    have h0 : (Fin.castAdd l j : Fin (1 + l)).val = 0 := by simp [Fin.val_castAdd]
    simp only [of_apply, if_pos h0, if_neg h1, Nat.not_lt_zero, dif_neg, not_false_eq_true]
    simp [a1, bl]
  · have h1 : (Fin.natAdd 1 j : Fin (1 + l)).val ≠ 0 := by simp [Fin.val_natAdd]
    simp only [of_apply, if_neg h1]
    simp [a1, bl, Matrix.one_apply]

end GeneralLinearForms.Proofs₂.RealWhittakerCutoff
