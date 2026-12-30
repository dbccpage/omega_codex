import Gln.AutomorphicForms.GeneralLinear.Proofs.SpinorGroup.UnipotentRadical.Rows

set_option linter.unusedSimpArgs false

open Matrix
open scoped Classical symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup

variable {R : Type} [CommRing R] {n : ℕ}

variable {d : Bool}

theorem row_fix (A B : SpinorMatrix R n) (hA : A (oo n) = Pi.single (oo n) 1) : (A * B) (oo n) = B (oo n) := by
  ext C
  rw [Matrix.mul_apply_eq_vecMul, hA, Matrix.single_one_vecMul]
  rfl

theorem sh_zero : sh (0 : RadicalRoot d n → R) = 0 := by
  ext i; simp [sh]
theorem sh_neg (x : RadicalRoot d n → R) : sh (-x) = -sh x := by
  ext i; simp only [sh, Pi.neg_apply]; split_ifs <;> simp
theorem sh_false (hd : d = false) (x : RadicalRoot d n → R) : sh x = 0 := by
  ext i; simp [sh, hd]
theorem bracket_neg_self (x : RadicalRoot d n → R) : br x (-x) = 0 := by
  ext α; simp only [br, sh_neg, Pi.neg_apply, Pi.zero_apply]; ring
theorem unipotentMatrix_zero : nM (0 : RadicalRoot d n → R) = 1 := by
  simp [nM, sh_zero, lc_zero]

section
variable (H : Rel R n) (hrow : St_row)
include H hrow

theorem nM_mul_nM_eq_nM_add_br (x y : RadicalRoot d n → R) : nM x * nM y = nM (x + y + br x y) := by
  set z := x + y + br x y with hz
  have hsh : sh z = sh x + sh y := by rw [hz, sh_add, sh_add, shortPart_bracket_eq_zero, add_zero]
  have hsk : sk z = sk x + sk y + (vecMulVec (sh y) (sh x) - vecMulVec (sh x) (sh y)) := by
    rw [hz, sk_add, sk_add, skewPart_bracket]
  let γ : Fin n → SpinorMatrix R n := fun i => fM R i + ((Pi.single i 1 : Fin n → R) ⬝ᵥ sh z) • pM R n +
    lc (eM R) ((Pi.single i 1 : Fin n → R) ᵥ* sk z - ((Pi.single i 1 : Fin n → R) ⬝ᵥ sh z) • sh z)
  refine (hrow R n γ).1 _ _ ?_ ?_ ?_
  · rw [row_fix _ _ (unipotentMatrix_row_empty H x), unipotentMatrix_row_empty H, unipotentMatrix_row_empty H]
  · intro i
    have h1 := cjF H x (Pi.single i 1)
    have h2 := cjV H y (Pi.single i 1) ((Pi.single i 1 : Fin n → R) ᵥ* sk x - ((Pi.single i 1 : Fin n → R) ⬝ᵥ sh x) • sh x)
      ((Pi.single i 1 : Fin n → R) ⬝ᵥ sh x)
    rw [lc_single] at h1 h2
    rw [← mul_assoc, h1, mul_assoc, h2, ← mul_assoc]
    congr 1
    simp only [γ, hsh, hsk]
    generalize (Pi.single i 1 : Fin n → R) = Y
    rw [dotProduct_add, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_vecMulVec,
      Matrix.vecMul_vecMulVec]
    congr 2
    module
  · intro i
    have h1 := cjF H z (Pi.single i 1)
    rw [lc_single] at h1
    exact h1

theorem nM_mul_nM_neg_eq_one (x : RadicalRoot d n → R) : nM x * nM (-x) = 1 := by
  rw [nM_mul_nM_eq_nM_add_br H hrow, bracket_neg_self, add_neg_cancel, zero_add, unipotentMatrix_zero]
theorem nM_neg_mul_nM_eq_one (x : RadicalRoot d n → R) : nM (-x) * nM x = 1 := by
  have := nM_mul_nM_neg_eq_one H hrow (-x)
  rwa [neg_neg] at this
theorem nn_val (x : RadicalRoot d n → R) : (nn x).val = nM x := by
  have h : IsUnit (nM x) := ⟨⟨nM x, nM (-x), nM_mul_nM_neg_eq_one H hrow x, nM_neg_mul_nM_eq_one H hrow x⟩, rfl⟩
  unfold nn un
  rw [dif_pos h]
  exact h.unit_spec
theorem nn_mul (x y : RadicalRoot d n → R) : nn x * nn y = nn (x + y + br x y) :=
  Units.ext (by rw [Units.val_mul, nn_val H hrow, nn_val H hrow, nn_val H hrow, nM_mul_nM_eq_nM_add_br H hrow])
theorem nn_zero : nn (0 : RadicalRoot d n → R) = 1 :=
  Units.ext (by rw [nn_val H hrow, unipotentMatrix_zero]; rfl)
theorem nn_inv (x : RadicalRoot d n → R) : (nn x)⁻¹ = nn (-x) :=
  inv_eq_of_mul_eq_one_right (by rw [nn_mul H hrow, bracket_neg_self, add_neg_cancel, zero_add, nn_zero H hrow])

theorem inV_conj_unipotentMatrix (x : RadicalRoot d n → R) (A : SpinorMatrix R n) (hA : InV d A) : InV d (nM (-x) * A * nM x) := by
  obtain ⟨a, b, t, rfl, ht⟩ := hA
  have h := cjV H x b a t
  have e : lc (eM R) a + lc (fM R) b + t • pM R n = lc (fM R) b + t • pM R n + lc (eM R) a := by abel
  rw [mul_assoc, e, h, ← mul_assoc, nM_neg_mul_nM_eq_one H hrow, one_mul]
  refine ⟨_, b, _, by abel, fun hd => ?_⟩
  rw [ht hd, sh_false hd]; simp

theorem nn_mem (x : RadicalRoot d n → R) : nn x ∈ SpinorNormaliser R n d := by
  intro A
  rw [nn_inv H hrow, nn_val H hrow, nn_val H hrow]
  refine ⟨inV_conj_unipotentMatrix H hrow x A, fun h => ?_⟩
  have := inV_conj_unipotentMatrix H hrow (-x) _ h
  rw [neg_neg] at this
  have e : nM x * (nM (-x) * A * nM x) * nM (-x) = (nM x * nM (-x)) * A * (nM x * nM (-x)) := by
    simp only [mul_assoc]
  rwa [e, nM_mul_nM_neg_eq_one H hrow, one_mul, mul_one] at this
end

end GeneralLinearForms.Proofs₂.SpinorUnipotentRadical
