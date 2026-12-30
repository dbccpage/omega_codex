import Gln.ArtinConjecture.GaloisFields.Analysis.RayForm.Defs
import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEntire.FormScaling
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGalois.RayForm
open ArtinGalois.Z
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

lemma hmR_add {n : ℕ} (x y : Fin n → Fin n → ℝ) : hm (x + y) = hm x + hm y := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; push_cast; ring

lemma hmR_smul {n : ℕ} (r : ℝ) (x : Fin n → Fin n → ℝ) : hm (r • x) = r • hm x := by
  ext a b; simp only [hm, Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
  push_cast; ring

lemma hmR_zero {n : ℕ} : hm (0 : Fin n → Fin n → ℝ) = 0 := by
  ext a b; simp [hm]

lemma cone_convex (X : Setup K N) : Convex ℝ X.cone := by
  intro x hx y hy a b ha hb hab σ
  have e : hm ((a • x + b • y) σ) = a • hm (x σ) + b • hm (y σ) := by
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hmR_add, hmR_smul, hmR_smul]
  rw [e]
  by_cases ha' : 0 < a
  · exact ((hx σ).smul ha').add_posSemidef ((hy σ).posSemidef.smul hb)
  · have hb' : 0 < b := by linarith [le_antisymm (not_lt.mp ha') ha]
    exact Matrix.PosDef.posSemidef_add ((hx σ).posSemidef.smul ha) ((hy σ).smul hb')

lemma pt_mem (X : Setup K N) {n : ℕ} (x : Fin (n + 1) → X.H) (hx : ∀ i, x i ∈ X.cone) (t : Fin n → ℝ)
    (ht : t ∈ Setup.simp n) : X.pt x t ∈ X.cone := by
  obtain ⟨h0, h1⟩ := ht
  have e : X.pt x t = ∑ i : Fin (n + 1), (Fin.cons (1 - ∑ j, t j) t : Fin (n + 1) → ℝ) i • x i := by
    rw [Fin.sum_univ_succ]
    simp only [Setup.pt, Fin.cons_zero, Fin.cons_succ, smul_sub, Finset.sum_sub_distrib, sub_smul, one_smul,
      ← Finset.sum_smul]
    abel
  rw [e]
  refine (cone_convex X).sum_mem (fun i _ => ?_) ?_ (fun i _ => hx i)
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; linarith
    · simpa using h0 j
  · rw [Fin.sum_univ_succ]; simp

lemma simp_compact (n : ℕ) : IsCompact (Setup.simp n) := by
  have hc : IsClosed (Setup.simp n) := by
    have : Setup.simp n = (⋂ i, {t : Fin n → ℝ | 0 ≤ t i}) ∩ {t | ∑ i, t i ≤ 1} := by
      ext t; simp [Setup.simp]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro t ht
  obtain ⟨h0, h1⟩ := ht
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i
  exact ⟨h0 i, le_trans (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)) h1⟩

lemma dform_snd_smul (X : Setup K N) (x x' u : X.H) (r : ℝ) :
    X.formDerivative x x' (0, r • u) = r • X.formDerivative x x' (0, u) := by
  funext i j
  simp only [Setup.formDerivative, Pi.smul_apply, hmR_smul, Pi.zero_apply, hmR_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.zero_apply, mul_zero, sub_zero, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · simp [Complex.real_smul]; ring
  · simp

lemma dform_rad (X : Setup K N) (x x' : X.H) : X.formDerivative x x' (0, x') = X.form x x' := by
  funext i j
  simp only [Setup.formDerivative, Setup.form, Matrix.of_apply, Pi.zero_apply, hmR_zero, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.zero_apply, mul_zero, sub_zero]

end ArtinGalois.RayForm
