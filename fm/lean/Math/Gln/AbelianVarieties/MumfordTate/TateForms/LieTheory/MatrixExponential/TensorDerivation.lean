import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixExponential.Logarithm

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {F : Type} [RCLike F]

theorem linear_ode_solution_one_eq_exp {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [CompleteSpace E]
    (A : E →L[F] E) (u : F → E) (hu : ∀ s, HasDerivAt u (A (u s)) s) :
    u 1 = NormedSpace.exp A (u 0) := by
  set h : F → E := fun s => NormedSpace.exp ((1 - s) • A) (u s) with hh
  have hd : ∀ s, HasDerivAt h 0 s := by
    intro s
    have h0 : HasDerivAt (fun t : F => 1 - t) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : F)
    have h1 : HasDerivAt (fun t : F => NormedSpace.exp ((1 - t) • A))
        ((-1 : F) • (NormedSpace.exp ((1 - s) • A) * A)) s :=
      (hasDerivAt_exp_smul_const (𝕂 := F) A (1 - s)).scomp s h0
    have h2 := h1.clm_apply (hu s)
    convert h2 using 1
    simp [ContinuousLinearMap.mul_apply]
  have hc : ∀ x y, h x = h y :=
    is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
  have h10 := hc 1 0
  simpa [hh] using h10

theorem exp_apply_mem_of_invariant {E : Type} [NormedAddCommGroup E] [NormedSpace F E] [CompleteSpace E]
    (A : E →L[F] E) (W : Submodule F E) [FiniteDimensional F W] (hA : ∀ w ∈ W, A w ∈ W)
    (w : E) (hw : w ∈ W) : NormedSpace.exp A w ∈ W := by
  haveI : CompleteSpace W := FiniteDimensional.complete F W
  let AW : W →L[F] W := LinearMap.toContinuousLinearMap ((A : E →ₗ[F] E).restrict hA)
  have hAW : ∀ x : W, ((AW x : W) : E) = A x := fun x => rfl
  let u : F → E := fun s => W.subtypeL (NormedSpace.exp (s • AW) ⟨w, hw⟩)
  have hu : ∀ s, HasDerivAt u (A (u s)) s := by
    intro s
    have h1 := (hasDerivAt_exp_smul_const' (𝕂 := F) AW s).clm_apply
      (hasDerivAt_const s (⟨w, hw⟩ : W))
    have h2 := W.subtypeL.hasFDerivAt.comp_hasDerivAt s h1
    have h3 : A (u s) = W.subtypeL ((AW * NormedSpace.exp (s • AW)) ⟨w, hw⟩ +
        (NormedSpace.exp (s • AW)) 0) := by
      rw [map_zero, add_zero, ContinuousLinearMap.mul_apply]
      rfl
    rw [h3]
    exact h2
  have := linear_ode_solution_one_eq_exp A u hu
  have h0 : u 0 = w := by simp [u]
  rw [h0] at this
  rw [← this]
  exact (NormedSpace.exp (1 • AW) ⟨w, hw⟩).2

variable {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]

theorem prod_entries_update_index (E : Mat F n) (i I : J → Fin n) (s : J) (a : Fin n) :
    ∏ t, E (i t) (Function.update I s a t) = E (i s) a * ∏ j ∈ Finset.univ.erase s, E (i j) (I j) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem hasDerivAt_tensor_eval (X : Mat F n) (w : Ten F J n) (s : F) :
    HasDerivAt (fun t : F => ev w (NormedSpace.exp (t • X)))
      (der X (ev w (NormedSpace.exp (s • X)))) s := by
  rw [hasDerivAt_pi]
  intro I
  set E := NormedSpace.exp (s • X) with hE
  have hent : ∀ a b, HasDerivAt (fun t : F => NormedSpace.exp (t • X) a b) ((E * X) a b) s :=
    fun a b => hasDerivAt_exp_entry X s a b
  have key : HasDerivAt (fun t : F => ∑ i : J → Fin n, w i * ∏ u, NormedSpace.exp (t • X) (i u) (I u))
      (∑ i : J → Fin n, w i * ∑ u ∈ Finset.univ, (∏ j ∈ Finset.univ.erase u, E (i j) (I j)) •
        (E * X) (i u) (I u)) s := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine HasDerivAt.const_mul (w i) ?_
    exact HasDerivAt.fun_finsetProd fun u _ => hent _ _
  refine key.congr_deriv ?_
  simp only [der, ev, Finset.sum_mul, prod_entries_update_index, smul_eq_mul, Matrix.mul_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def tensorDerivationLinear (X : Mat F n) : Ten F J n →ₗ[F] Ten F J n where
  toFun := der X
  map_add' u v := by
    funext I
    simp [der, add_mul, Finset.sum_add_distrib]
  map_smul' c u := by
    funext I
    simp [der, Finset.mul_sum, mul_assoc]

noncomputable def tensorDerivationCLM (X : Mat F n) : Ten F J n →L[F] Ten F J n :=
  LinearMap.toContinuousLinearMap (tensorDerivationLinear X)

theorem tensorDerivationCLM_apply (X : Mat F n) (w : Ten F J n) : tensorDerivationCLM X w = der X w := rfl

theorem tensor_eval_exp_eq_exp_derivation (X : Mat F n) (w : Ten F J n) :
    ev w (NormedSpace.exp X) = NormedSpace.exp (tensorDerivationCLM X) w := by
  have := linear_ode_solution_one_eq_exp (tensorDerivationCLM X) (fun s => ev w (NormedSpace.exp (s • X)))
    (fun s => by simpa [tensorDerivationCLM_apply] using hasDerivAt_tensor_eval X w s)
  simpa [ev_one] using this

end MumfordTateTateForms
