import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaConvergence.LieDerivative
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Matrix
open scoped ContDiff
noncomputable section

namespace ArtinGaloisProofs.ArchimedeanLieRegularity
open ArtinGaloisProofs.ThetaRegularity
variable {N : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem iteratedRightLieDeriv_eq_iteratedFDeriv (G : Matrix (Fin N) (Fin N) ℂ → ℂ) (hG : ContDiffOn ℝ ∞ G (invertibleMatrices₂ N)) :
    ∀ (l : List (Matrix (Fin N) (Fin N) ℂ)) (B : Matrix (Fin N) (Fin N) ℂ), B ∈ invertibleMatrices₂ N →
    iteratedRightLieDeriv l G B = iteratedFDeriv ℝ l.length (fun t => G (B * oneParameterWordProd l t)) 0 (fun i => Pi.single i 1) := by
  intro l
  induction l with
  | nil =>
    intro B hB
    simp only [iteratedRightLieDeriv, List.foldr_nil]
    show G B = G (B * 1); rw [mul_one]
  | cons X l ih =>
    intro B hB
    let n := l.length
    let T : (Fin (n + 1) → ℝ) → ℂ := fun u => G (B * oneParameterWordProd (X :: l) u)
    have hT : ContDiff ℝ ∞ T := by
      have hm : ContDiff ℝ ∞ (fun u : Fin (n + 1) → ℝ => B * oneParameterWordProd (X :: l) u) :=
        contDiff_matrix_mul₂ contDiff_const (contDiff_oneParameterWordProd (X :: l))
      refine hG.comp_contDiff hm fun u => ?_
      show IsUnit (B * oneParameterWordProd (X :: l) u).det
      rw [Matrix.det_mul]; exact hB.mul (oneParameterWordProd_mem (X :: l) u)
    let ι : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
      ContinuousLinearMap.pi fun i => Fin.cases 0 (fun j => ContinuousLinearMap.proj j) i
    have hι : ∀ t : Fin n → ℝ, ι t = Fin.cons 0 t := fun t => funext fun i => by
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    let e0 : Fin (n + 1) → ℝ := Pi.single 0 1
    have hcons : ∀ (s : ℝ) (t : Fin n → ℝ), (Fin.cons s t : Fin (n + 1) → ℝ) = s • e0 + ι t := by
      intro s t; rw [hι]; funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [e0]
      · simp [e0]
    have step : ∀ s : ℝ, iteratedRightLieDeriv l G (B * NormedSpace.exp ((s : ℂ) • X)) =
        iteratedFDeriv ℝ n T (s • e0) (fun i => Pi.single i.succ 1) := by
      intro s
      rw [ih _ (mul_exp_mem hB _)]
      have e1 : (fun t => G (B * NormedSpace.exp ((s : ℂ) • X) * oneParameterWordProd l t)) = (fun y => T (s • e0 + y)) ∘ ι := by
        funext t
        simp only [Function.comp, T, ← hcons]
        show G _ = G (B * (NormedSpace.exp ((((Fin.cons s t : Fin (n + 1) → ℝ) 0 : ℝ) : ℂ) • X) *
          oneParameterWordProd l (Fin.tail (Fin.cons s t : Fin (n + 1) → ℝ))))
        rw [Fin.cons_zero, Fin.tail_cons, mul_assoc]
      have hT' : ContDiff ℝ ∞ (fun y => T (s • e0 + y)) := hT.comp (contDiff_const.add contDiff_id)
      rw [e1, ι.iteratedFDeriv_comp_right hT' 0 (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left']
      simp only [map_zero, add_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
      congr 1
      funext i
      rw [hι]; funext j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp
      · simp [Pi.single_apply, Fin.succ_inj]
    show deriv (fun s : ℝ => iteratedRightLieDeriv l G (B * NormedSpace.exp ((s : ℂ) • X))) 0 = _
    simp_rw [step]
    have hD : Differentiable ℝ (iteratedFDeriv ℝ n T) :=
      hT.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)
    have h1 : HasDerivAt (fun s : ℝ => s • e0) e0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const e0
    have h2 := (hD ((0 : ℝ) • e0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => Fin (n + 1) → ℝ) ℂ
      (fun i => Pi.single i.succ 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
    have h4 : HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ n T (s • e0) (fun i => Pi.single i.succ 1))
        (fderiv ℝ (iteratedFDeriv ℝ n T) ((0 : ℝ) • e0) e0 (fun i => Pi.single i.succ 1)) 0 := h3
    rw [h4.deriv, zero_smul]
    show _ = iteratedFDeriv ℝ (n + 1) T 0 (fun i => Pi.single i 1)
    rw [iteratedFDeriv_succ_apply_left]
    rfl

theorem derBound (l : List (Matrix (Fin N) (Fin N) ℂ)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ G : Matrix (Fin N) (Fin N) ℂ → ℂ, ContDiffOn ℝ ∞ G (invertibleMatrices₂ N) →
    ‖iteratedRightLieDeriv l G 1‖ ≤ K * ∑ i ∈ Finset.range (l.length + 1), ‖iteratedFDeriv ℝ i (fun Y => G (1 + Y)) 0‖ := by
  let n := l.length
  let f : (Fin n → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun t => oneParameterWordProd l t - 1
  let D : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i f 0‖
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨(n.factorial : ℝ) * D ^ n, by positivity, fun G hG => ?_⟩
  let V : Set (Matrix (Fin N) (Fin N) ℂ) := {Y | IsUnit (1 + Y).det}
  have hV : IsOpen V := isOpen_invertibleMatrices.preimage (continuous_const.add continuous_id)
  have hf : ContDiff ℝ ∞ f := (contDiff_oneParameterWordProd l).sub contDiff_const
  have hH : ContDiffOn ℝ ∞ (fun Y => G (1 + Y)) V :=
    hG.comp (contDiff_const.add contDiff_id).contDiffOn fun Y hY => hY
  have hmap : Set.MapsTo f Set.univ V := fun t _ => by
    show IsUnit (1 + (oneParameterWordProd l t - 1)).det
    rw [add_sub_cancel]; exact oneParameterWordProd_mem l t
  have hf0 : f 0 = 0 := by simp [f, oneParameterWordProd_zero]
  have h0V : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ V := by show IsUnit (1 + 0 : Matrix (Fin N) (Fin N) ℂ).det; simp
  have key := norm_iteratedFDerivWithin_comp_le (n := n) hH hf.contDiffOn (by exact_mod_cast le_top)
    hV.uniqueDiffOn uniqueDiffOn_univ hmap (Set.mem_univ (0 : Fin n → ℝ))
    (C := ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i (fun Y => G (1 + Y)) 0‖) (D := D)
    (fun i hi => by
      rw [hf0, iteratedFDerivWithin_of_isOpen i hV h0V]
      exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i (fun Y => G (1 + Y)) 0‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
    (fun i hi1 hin => by
      rw [iteratedFDerivWithin_univ]
      calc ‖iteratedFDeriv ℝ i f 0‖ ≤ D := by
            refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
            exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f 0‖)
              (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hin))
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega))
  rw [iteratedFDerivWithin_univ] at key
  have hcomp : (fun Y => G (1 + Y)) ∘ f = fun t => G (1 * oneParameterWordProd l t) := by
    funext t; simp [f]
  rw [hcomp] at key
  rw [iteratedRightLieDeriv_eq_iteratedFDeriv G hG l 1 (by show IsUnit (1 : Matrix (Fin N) (Fin N) ℂ).det; simp)]
  refine le_trans (ContinuousMultilinearMap.le_opNorm _ _) ?_
  have hp : ∏ i : Fin n, ‖(Pi.single i (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [Pi.norm_single, norm_one]
  calc _ ≤ ‖iteratedFDeriv ℝ n (fun t => G (1 * oneParameterWordProd l t)) 0‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; refine le_trans key (le_of_eq ?_); ring
end ArtinGaloisProofs.ArchimedeanLieRegularity
