import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.LoweringMatrices

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

variable {d : Bool}

theorem sh_act (h : GL (Fin n) R) (x : RadicalRoot d n → R) : sh (act h x) = h.val *ᵥ sh x := by
  by_cases hd : d = true
  · ext i
    simp [sh, hd, act]
  · have hd' : d = false := by simpa using hd
    rw [sh_false hd', sh_false hd', mulVec_zero]

theorem sk_act (h : GL (Fin n) R) (x : RadicalRoot d n → R) : sk (act h x) = h.val * sk x * h.valᵀ := by
  have hS : h.val * sk x * h.valᵀ = h.val * XX x * h.valᵀ - (h.val * XX x * h.valᵀ)ᵀ := by
    rw [sk_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  ext i j
  rw [show sk (act h x) i j = (if hh : i < j then act h x ⟨(i, j), .inl hh⟩ else if hh : j < i then -act h x ⟨(j, i), .inl hh⟩ else 0) from rfl]
  simp only [act]
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [dif_pos hij, if_neg hij.ne]
  · rw [hS]
    generalize h.val * XX x * h.valᵀ = B
    simp
  · rw [dif_neg hij.not_gt, dif_pos hij, if_neg hij.ne, hS]
    generalize h.val * XX x * h.valᵀ = B
    simp

theorem act_M (H : Rel R n) (hrow : St_row) (T : LeviEmbeddingProperties R n) (h : GL (Fin n) R) (x : RadicalRoot d n → R) :
    (lv h).val * nM x = nM (act h x) * (lv h).val := by
  let γ : Fin n → SpinorMatrix R n := fun i => lc (fM R) ((Pi.single i 1 : Fin n → R) ᵥ* h.val) +
    (((Pi.single i 1 : Fin n → R) ᵥ* h.val) ⬝ᵥ sh x) • pM R n +
    lc (eM R) (((Pi.single i 1 : Fin n → R) ᵥ* h.val) ᵥ* sk x - (((Pi.single i 1 : Fin n → R) ᵥ* h.val) ⬝ᵥ sh x) • sh x)
  refine (hrow R n γ).1 _ _ ?_ ?_ ?_
  · rw [row_fix _ _ (T.leviVacuumVector h), row_fix _ _ (unipotentMatrix_row_empty H _), unipotentMatrix_row_empty H, T.leviVacuumVector h]
  · intro i
    rw [← lc_single (fM R) i, ← mul_assoc, (T.cj h _).2.1, mul_assoc, cjF H x, ← mul_assoc]
  · intro i
    simp only [γ]
    rw [← lc_single (fM R) i, ← mul_assoc, cjF H (act h x), sh_act, sk_act]
    generalize (Pi.single i 1 : Fin n → R) = Y
    have e1 : Y ᵥ* (h.val * sk x * h.valᵀ) - (Y ⬝ᵥ h.val *ᵥ sh x) • h.val *ᵥ sh x =
        h.val *ᵥ ((Y ᵥ* h.val) ᵥ* sk x - ((Y ᵥ* h.val) ⬝ᵥ sh x) • sh x) := by
      rw [mulVec_sub, mulVec_smul, ← vecMul_vecMul, ← vecMul_vecMul, vecMul_transpose, dotProduct_mulVec]
    rw [e1, dotProduct_mulVec]
    have c1 := (T.cj h ((Y ᵥ* h.val) ᵥ* sk x - ((Y ᵥ* h.val) ⬝ᵥ sh x) • sh x)).1
    have c2 := (T.cj h Y).2.1
    have c3 := (T.cj h Y).2.2
    simp only [mul_assoc, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [c2, ← c1, ← c3]

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
