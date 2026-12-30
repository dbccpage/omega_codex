import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.TensorDerivation

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {F : Type} [RCLike F] {m : ℕ}

noncomputable def matrixMulVecCLM (Y : Mat F m) : (Fin m → F) →L[F] (Fin m → F) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' Y)

theorem matrixMulVecCLM_apply (Y : Mat F m) (v : Fin m → F) : matrixMulVecCLM Y v = Y *ᵥ v := by
  simp [matrixMulVecCLM, Matrix.toLin'_apply]

theorem exp_mulVec_eq_exp_matrixMulVecCLM (Y : Mat F m) (v : Fin m → F) :
    NormedSpace.exp Y *ᵥ v = NormedSpace.exp (matrixMulVecCLM Y) v := by
  have hu : ∀ s : F, HasDerivAt (fun t : F => NormedSpace.exp (t • Y) *ᵥ v)
      (matrixMulVecCLM Y (NormedSpace.exp (s • Y) *ᵥ v)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro p
    have key : HasDerivAt (fun t : F => ∑ q, NormedSpace.exp (t • Y) p q * v q)
        (∑ q, (NormedSpace.exp (s • Y) * Y) p q * v q) s :=
      HasDerivAt.fun_sum fun q _ => (hasDerivAt_exp_entry Y s p q).mul_const (v q)
    refine key.congr_deriv ?_
    have hc : NormedSpace.exp (s • Y) * Y = Y * NormedSpace.exp (s • Y) :=
      (((Commute.refl Y).smul_left s).exp_left).eq
    rw [matrixMulVecCLM_apply, hc, Matrix.mulVec_mulVec]
    rfl
  have := linear_ode_solution_one_eq_exp (matrixMulVecCLM Y) _ hu
  simpa using this

def matrixKeepsSubspace (V : Submodule F (Fin m → F)) (M : Mat F m) : Prop := ∀ v ∈ V, M *ᵥ v ∈ V

theorem matrixKeepsSubspace_exp (V : Submodule F (Fin m → F)) (M : Mat F m) (h : matrixKeepsSubspace V M) :
    matrixKeepsSubspace V (NormedSpace.exp M) := fun v hv => by
  rw [exp_mulVec_eq_exp_matrixMulVecCLM]
  exact exp_apply_mem_of_invariant (matrixMulVecCLM M) V (fun w hw => by rw [matrixMulVecCLM_apply]; exact h w hw) v hv

theorem entryNorm_neg_eq (X : Mat F m) : nm (-X) = nm X := by simp [nm]

theorem entryNorm_zero : nm (0 : Mat F m) = 0 := by simp [nm]

theorem matrixKeepsSubspace_small_logarithm (V : Submodule F (Fin m → F)) (Z : Mat F m) (hZ : nm Z ≤ 1 / 16)
    (hM : matrixKeepsSubspace V (NormedSpace.exp Z)) : matrixKeepsSubspace V Z := by
  have hZ0 := matrixNorm_nonneg₅ Z
  have hη : nm (NormedSpace.exp Z - 1) ≤ 1 / 8 := by
    have := entryNorm_exp_sub_one_le (X := Z) (by linarith)
    linarith
  let Φ : Mat F m → Mat F m := fun Y => Y + NormedSpace.exp Z - NormedSpace.exp Y
  let Ys : ℕ → Mat F m := fun k => Φ^[k] 0
  have hsucc : ∀ k, Ys (k + 1) = Φ (Ys k) := fun k => Function.iterate_succ_apply' Φ k 0
  have hΦbd : ∀ Y, nm Y ≤ 1 / 4 → nm (Φ Y) ≤ 1 / 4 := by
    intro Y hY
    have h0 := matrixNorm_nonneg₅ Y
    have e1 : Φ Y = (NormedSpace.exp Z - 1) - (NormedSpace.exp Y - 1 - Y) := by
      simp only [Φ]; abel
    rw [e1]
    have h2 := entryNorm_exp_sub_linear_le (X := Y) (by linarith)
    have h3 := matrixNorm_sub_le (NormedSpace.exp Z - 1) (NormedSpace.exp Y - 1 - Y)
    nlinarith
  have hbd : ∀ k, nm (Ys k) ≤ 1 / 4 := by
    intro k
    induction k with
    | zero => simp [Ys, entryNorm_zero]
    | succ k ih => rw [hsucc]; exact hΦbd _ ih
  have step : ∀ X, nm X ≤ 1 / 4 → nm (Φ X - Z) ≤ 1 / 2 * nm (X - Z) := by
    intro X hX
    have e : Φ X - Z = -(NormedSpace.exp X - NormedSpace.exp Z - (X - Z)) := by
      simp only [Φ]; abel
    rw [e, entryNorm_neg_eq]
    have := entryNorm_exp_sub_exp_sub_le (X := X) (Y := Z) (r := 1 / 4) hX (by linarith) (by norm_num)
    linarith
  have hcon : ∀ k, nm (Ys k - Z) ≤ (1 / 2) ^ k * nm Z := by
    intro k
    induction k with
    | zero => simp [Ys, entryNorm_neg_eq]
    | succ k ih =>
      rw [hsucc]
      calc nm (Φ (Ys k) - Z) ≤ 1 / 2 * nm (Ys k - Z) := step _ (hbd k)
        _ ≤ 1 / 2 * ((1 / 2) ^ k * nm Z) := by gcongr
        _ = (1 / 2) ^ (k + 1) * nm Z := by ring
  have hT : Filter.Tendsto Ys Filter.atTop (nhds Z) := by
    refine tendsto_pi_nhds.2 fun p => tendsto_pi_nhds.2 fun q => ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun k => (1 / 2 : ℝ) ^ k * nm Z) (fun k => norm_nonneg _)
      (fun k => ?_) ?_
    · calc ‖Ys k p q - Z p q‖ = ‖(Ys k - Z) p q‖ := by rw [Matrix.sub_apply]
        _ ≤ nm (Ys k - Z) := norm_entry_le_matrixNorm₂ _ _ _
        _ ≤ _ := hcon k
    · have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).mul_const (nm Z)
      simpa using this
  have hall : ∀ k, matrixKeepsSubspace V (Ys k) := by
    intro k
    induction k with
    | zero => intro w _; simp [Ys, V.zero_mem]
    | succ k ih =>
      rw [hsucc]
      intro w hw
      simp only [Φ]
      rw [Matrix.sub_mulVec, Matrix.add_mulVec]
      exact V.sub_mem (V.add_mem (ih w hw) (hM w hw)) (matrixKeepsSubspace_exp V _ ih w hw)
  intro v hv
  have hclosed : IsClosed {Y : Mat F m | Y *ᵥ v ∈ V} :=
    (Submodule.closed_of_finiteDimensional V).preimage (continuous_id.matrix_mulVec continuous_const)
  exact hclosed.mem_of_tendsto hT (Filter.Eventually.of_forall fun k => hall k v hv)

end MumfordTateTateForms
