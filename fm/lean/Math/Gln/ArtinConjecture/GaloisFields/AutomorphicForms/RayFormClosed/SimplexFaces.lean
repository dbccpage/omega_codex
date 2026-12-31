import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RayFormClosed.IndexSplitting
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder Topology
noncomputable section
namespace ArtinGaloisProofs.RayFormClosedness
open ArtinGalois.Z ArtinGalois.RayForm

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

abbrev HermitianPairSpace : Type := X.H × X.H

lemma split_pt {q q' : ℕ} (Ωf : HermitianPairSpace X → HermitianPairSpace X [⋀^Fin (q + q')]→L[ℝ] ℂ) {p : HermitianPairSpace X} (hd : DifferentiableAt ℝ Ωf p)
    (hz : extDeriv Ωf p = 0) (e' : Fin q → X.H) (U : Fin (q' + 1) → X.H) :
    ∑ k : Fin (q' + 1), (-1 : ℂ) ^ k.val * fderiv ℝ (fun p => Ωf p (SplitVectorFamily e' (Fin.removeNth k U))) p ((0 : X.H), U k) =
      -(-1 : ℂ) ^ q * ∑ i : Fin q, (-1 : ℂ) ^ i.val *
        fderiv ℝ (fun p => Ωf p (Fin.removeNth (⟨i.val, by omega⟩ : Fin (q + q' + 1)) (SplitVectorFamilySucc e' U))) p (e' i, (0 : X.H)) := by
  have h := extDeriv_apply hd (SplitVectorFamilySucc e' U)
  rw [hz, sum_split] at h
  simp only [Vd_add_index, Vd_lower_index, R1] at h
  have h0 : (0 : HermitianPairSpace X [⋀^Fin (q + q' + 1)]→L[ℝ] ℂ) (SplitVectorFamilySucc e' U) = 0 := rfl
  rw [h0] at h
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at h
  have hsq : ((-1 : ℂ) ^ q) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have e2 : ∀ k : Fin (q' + 1), (-1 : ℂ) ^ (q + k.val) = (-1) ^ q * (-1) ^ k.val := fun k => pow_add _ _ _
  simp only [e2, mul_assoc] at h
  rw [← Finset.mul_sum] at h
  linear_combination (-1 : ℂ) ^ q * h.symm -
    (∑ k : Fin (q' + 1), (-1 : ℂ) ^ k.val * fderiv ℝ (fun p => Ωf p (SplitVectorFamily e' (Fin.removeNth k U))) p ((0 : X.H), U k)) * hsq

lemma pt_hasFDeriv {m : ℕ} (y : Fin (m + 1) → X.H) (x : X.H) (t : Fin m → ℝ) :
    HasFDerivAt (fun t => (X.pt y t, x))
      ((∑ i : Fin m, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (y i.succ - y 0)).prod 0) t := by
  have e : (fun t : Fin m → ℝ => X.pt y t) =
      fun t => y 0 + (∑ i : Fin m, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (y i.succ - y 0)) t := by
    funext t
    simp [Setup.pt, ContinuousLinearMap.sum_apply]
  have h1 : HasFDerivAt (fun t : Fin m → ℝ => X.pt y t)
      (∑ i : Fin m, (ContinuousLinearMap.proj i : (Fin m → ℝ) →L[ℝ] ℝ).smulRight (y i.succ - y 0)) t := by
    rw [e]; exact (ContinuousLinearMap.hasFDerivAt _).const_add _
  exact h1.prodMk (hasFDerivAt_const x t)

lemma pt_deriv {m : ℕ} (y : Fin (m + 1) → X.H) (x : X.H) (t : Fin m → ℝ) (i : Fin m) :
    fderiv ℝ (fun t => (X.pt y t, x)) t (Pi.single i 1) = (y i.succ - y 0, 0) := by
  rw [(pt_hasFDeriv X y x t).fderiv]
  simp [ContinuousLinearMap.sum_apply, Pi.single_apply]

lemma contDiff_simplexPoint_prod {m : ℕ} (y : Fin (m + 1) → X.H) (x : X.H) : ContDiff ℝ ∞ (fun t : Fin m → ℝ => (X.pt y t, x)) := by
  refine ContDiff.prodMk ?_ contDiff_const
  unfold Setup.pt
  exact contDiff_const.add (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const)

lemma pt_face {n : ℕ} (y : Fin (n + 2) → X.H) (j : Fin (n + 2)) (t : Fin n → ℝ) :
    X.pt y (face j t) = X.pt (y ∘ j.succAbove) t := by
  cases j using Fin.cases with
  | zero =>
    simp only [face, Fin.cases_zero, Setup.pt, Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, Fin.succAbove_zero]
    have : ∑ i : Fin n, t i • (y i.succ.succ - y (Fin.succ 0)) =
        ∑ i : Fin n, t i • (y i.succ.succ - y 0) - (∑ i, t i) • (y (Fin.succ 0) - y 0) := by
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← smul_sub]; congr 1; abel
    rw [this, sub_smul, one_smul]
    abel
  | succ k =>
    simp only [face, Fin.cases_succ, Setup.pt, Function.comp_apply]
    rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same, zero_smul, zero_add]
    simp only [Fin.insertNth_apply_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ]

end ArtinGaloisProofs.RayFormClosedness
