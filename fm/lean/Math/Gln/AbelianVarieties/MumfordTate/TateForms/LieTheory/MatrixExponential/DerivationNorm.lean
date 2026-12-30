import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.InvariantSubspace

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {F : Type} [RCLike F] {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

noncomputable def tensorFinEquiv (F : Type) [RCLike F] (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) :
    Ten F J n ≃ₗ[F] (Fin (Fintype.card (J → Fin n)) → F) where
  toFun w := w ∘ (Fintype.equivFin (J → Fin n)).symm
  invFun v := v ∘ Fintype.equivFin (J → Fin n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by funext I; simp
  right_inv v := by funext p; simp

theorem tensorFinEquiv_apply (w : Ten F J n) (p) :
    tensorFinEquiv F J n w p = w ((Fintype.equivFin (J → Fin n)).symm p) := rfl

noncomputable def tensorDerivationMatrix (J : Type) [Fintype J] [DecidableEq J] (X : Mat F n) :
    Mat F (Fintype.card (J → Fin n)) :=
  LinearMap.toMatrix' ((tensorFinEquiv F J n).toLinearMap ∘ₗ tensorDerivationLinear X ∘ₗ
    (tensorFinEquiv F J n).symm.toLinearMap)

theorem tensorDerivationMatrix_mulVec (X : Mat F n) (w : Ten F J n) :
    tensorDerivationMatrix J X *ᵥ tensorFinEquiv F J n w = tensorFinEquiv F J n (der X w) := by
  rw [tensorDerivationMatrix, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simp [tensorDerivationLinear]

theorem exp_tensorDerivationMatrix_mulVec (X : Mat F n) (w : Ten F J n) :
    NormedSpace.exp (tensorDerivationMatrix J X) *ᵥ tensorFinEquiv F J n w =
      tensorFinEquiv F J n (ev w (NormedSpace.exp X)) := by
  rw [exp_mulVec_eq_exp_matrixMulVecCLM]
  have hu : ∀ s : F, HasDerivAt (fun t : F => tensorFinEquiv F J n (ev w (NormedSpace.exp (t • X))))
      (matrixMulVecCLM (tensorDerivationMatrix J X) (tensorFinEquiv F J n (ev w (NormedSpace.exp (s • X))))) s := by
    intro s
    rw [matrixMulVecCLM_apply, tensorDerivationMatrix_mulVec]
    exact (LinearMap.toContinuousLinearMap (tensorFinEquiv F J n).toLinearMap).hasFDerivAt.comp_hasDerivAt
      s (hasDerivAt_tensor_eval X w s)
  have := linear_ode_solution_one_eq_exp _ _ hu
  simpa [ev_one] using this.symm

theorem tensorDerivationMatrix_apply (X : Mat F n) (p q) : tensorDerivationMatrix J X p q =
    ∑ s, ∑ a, (if Fintype.equivFin (J → Fin n)
        (Function.update ((Fintype.equivFin (J → Fin n)).symm p) s a) = q then (1 : F) else 0) *
      X a ((Fintype.equivFin (J → Fin n)).symm p s) := by
  simp [tensorDerivationMatrix, LinearMap.toMatrix'_apply, tensorDerivationLinear, der, tensorFinEquiv, Pi.single_apply]

theorem norm_tensorDerivationMatrix_le (X : Mat F n) :
    nm (tensorDerivationMatrix J X) ≤ (Fintype.card (J → Fin n) * Fintype.card J : ℝ) * nm X := by
  set e := Fintype.equivFin (J → Fin n)
  have hcol : ∀ b, ∑ a, ‖X a b‖ ≤ nm X := fun b =>
    Finset.sum_le_sum fun a _ => Finset.single_le_sum (f := fun b => ‖X a b‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ b)
  have hq : ∀ (x : J → Fin n) (y : F),
      ∑ q, ‖(if e x = q then (1 : F) else 0) * y‖ = ‖y‖ := by
    intro x y
    simp [apply_ite]
  calc nm (tensorDerivationMatrix J X) = ∑ p, ∑ q, ‖tensorDerivationMatrix J X p q‖ := rfl
    _ ≤ ∑ p, ∑ q, ∑ s, ∑ a, ‖(if e (Function.update (e.symm p) s a) = q then (1 : F) else 0) *
          X a (e.symm p s)‖ := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      rw [tensorDerivationMatrix_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => norm_sum_le _ _)
    _ = ∑ p, ∑ s, ∑ a, ∑ q, ‖(if e (Function.update (e.symm p) s a) = q then (1 : F) else 0) *
          X a (e.symm p s)‖ := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_comm]
    _ = ∑ p, ∑ s : J, ∑ a, ‖X a (e.symm p s)‖ := by
      simp only [hq]
    _ ≤ ∑ _p : Fin (Fintype.card (J → Fin n)), ∑ _s : J, nm X :=
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun s _ => hcol _
    _ = (Fintype.card (J → Fin n) * Fintype.card J : ℝ) * nm X := by
      simp [Finset.sum_const, Finset.card_univ]
      ring

end MumfordTateTateForms
