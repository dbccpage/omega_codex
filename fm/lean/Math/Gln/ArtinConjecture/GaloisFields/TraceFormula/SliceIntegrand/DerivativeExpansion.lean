import Gln.ArtinConjecture.GaloisFields.TraceFormula.SliceIntegrand.BlockDerivatives
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open Matrix
open scoped ContDiff
noncomputable section
namespace ArtinGaloisProofs.BlockRightDerivatives
open ArtinGaloisProofs.ThetaRegularity ArtinGaloisProofs.ArchimedeanLieRegularity

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

theorem rightLieDeriv_sum (Z : ι → Matrix (Fin N) (Fin N) ℂ) (c : ι → ℝ) {g : Matrix (Fin N) (Fin N) ℂ → ℂ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hg : DifferentiableAt ℝ g B) :
    rightLieDeriv (∑ e, c e • Z e) g B = ∑ e, (c e : ℂ) * rightLieDeriv (Z e) g B := by
  rw [rightLieDeriv_eq _ hg, Matrix.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.mul_smul, map_smul, rightLieDeriv_eq _ hg, Complex.real_smul]

theorem expand [DecidableEq ι] {α : Type} (Z : ι → Matrix (Fin N) (Fin N) ℂ) (F : α → Matrix (Fin N) (Fin N) ℂ) (c : α → ι → ℝ)
    (hF : ∀ x, F x = ∑ e, c x e • Z e) (E : Matrix (Fin N) (Fin N) ℂ → ℂ) (hE : ContDiffOn ℝ ∞ E (invertibleMatrices₂ N)) :
    ∀ (l : List α) (B : Matrix (Fin N) (Fin N) ℂ), B ∈ invertibleMatrices₂ N →
      iteratedRightLieDeriv (l.map F) E B = ∑ w : Fin l.length → ι,
        ((∏ i, c (l.get i) (w i) : ℝ) : ℂ) * iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B := by
  intro l
  induction l with
  | nil =>
    intro B _
    simp [iteratedRightLieDeriv]
  | cons x l ih =>
    intro B hB
    show rightLieDeriv (F x) (iteratedRightLieDeriv (l.map F) E) B = _
    have hU : invertibleMatrices₂ N ∈ nhds B := isOpen_invertibleMatrices.mem_nhds hB
    have hev : iteratedRightLieDeriv (l.map F) E =ᶠ[nhds B] fun B' => ∑ w : Fin l.length → ι,
        ((∏ i, c (l.get i) (w i) : ℝ) : ℂ) * iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B' :=
      Filter.eventually_of_mem hU fun B' hB' => ih B' hB'
    have hdw : ∀ w : Fin l.length → ι, DifferentiableAt ℝ (iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E) B :=
      fun w => ((contDiffOn_iteratedRightLieDeriv E hE _).differentiableOn (by simp)).differentiableAt hU
    have hd0 : DifferentiableAt ℝ (iteratedRightLieDeriv (l.map F) E) B :=
      ((contDiffOn_iteratedRightLieDeriv E hE _).differentiableOn (by simp)).differentiableAt hU
    rw [hF x, rightLieDeriv_sum Z (c x) hd0]
    have e1 : ∀ e, rightLieDeriv (Z e) (iteratedRightLieDeriv (l.map F) E) B = ∑ w : Fin l.length → ι,
        ((∏ i, c (l.get i) (w i) : ℝ) : ℂ) * iteratedRightLieDeriv (Z e :: List.ofFn fun i => Z (w i)) E B := by
      intro e
      rw [rightLieDeriv_eq _ hd0, hev.fderiv_eq]
      have hs : HasFDerivAt (fun B' => ∑ w : Fin l.length → ι,
          ((∏ i, c (l.get i) (w i) : ℝ) : ℂ) * iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B')
          (∑ w : Fin l.length → ι, ((∏ i, c (l.get i) (w i) : ℝ) : ℂ) •
            fderiv ℝ (iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E) B) B :=
        HasFDerivAt.fun_sum fun w _ => (hdw w).hasFDerivAt.const_mul _
      rw [hs.fderiv, _root_.sum_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [_root_.smul_apply, smul_eq_mul]
      congr 1
      exact (rightLieDeriv_eq _ (hdw w)).symm
    simp only [e1, Finset.mul_sum]
    refine Eq.trans ?_ (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (l.length + 1) => ι) _ _ fun p => rfl)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv_apply, List.length_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, List.get_cons_zero, Complex.ofReal_mul]
    have : (∏ i : Fin l.length, c ((x :: l).get i.succ) (w i)) = ∏ i, c (l.get i) (w i) := rfl
    rw [this]
    ring

theorem expand_bound [DecidableEq ι] {α : Type} (Z : ι → Matrix (Fin N) (Fin N) ℂ) (F : α → Matrix (Fin N) (Fin N) ℂ)
    (c : α → ι → ℝ) (hF : ∀ x, F x = ∑ e, c x e • Z e) (E : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hE : ContDiffOn ℝ ∞ E (invertibleMatrices₂ N)) (l : List α) (B : Matrix (Fin N) (Fin N) ℂ) (hB : B ∈ invertibleMatrices₂ N) (T : ℝ)
    (hT : ∀ x ∈ l, ∑ e, |c x e| ≤ T) :
    ‖iteratedRightLieDeriv (l.map F) E B‖ ≤ T ^ l.length * ∑ w : Fin l.length → ι, ‖iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B‖ := by
  rw [expand Z F c hF E hE l B hB]
  set S := ∑ w : Fin l.length → ι, ‖iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B‖
  have hS : ∀ w : Fin l.length → ι, ‖iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B‖ ≤ S := fun w =>
    Finset.single_le_sum (f := fun w : Fin l.length → ι => ‖iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ w)
  calc ‖∑ w : Fin l.length → ι, ((∏ i, c (l.get i) (w i) : ℝ) : ℂ) * iteratedRightLieDeriv (List.ofFn fun i => Z (w i)) E B‖
      ≤ ∑ w : Fin l.length → ι, (∏ i, |c (l.get i) (w i)|) * S := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hS w) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = (∏ i : Fin l.length, ∑ e, |c (l.get i) e|) * S := by
        rw [← Finset.sum_mul, Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ T ^ l.length * S := by
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
        calc (∏ i : Fin l.length, ∑ e, |c (l.get i) e|) ≤ ∏ _i : Fin l.length, T :=
              Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                (fun i _ => hT _ (List.get_mem l i))
          _ = T ^ l.length := by simp

end ArtinGaloisProofs.BlockRightDerivatives
