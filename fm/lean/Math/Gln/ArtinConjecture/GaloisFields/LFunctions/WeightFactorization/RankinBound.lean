import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFactorization.FrequencyRange
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.WeightFactorizationAssembly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

section bound
variable {B : Base} {h : ℕ}

def wE (e : B.P × ElementaryTermShape h × Fin 3) : ℝ := ∑ k, (fr e).2.1 k + (fr e).2.2

theorem totalZFrequency_add_totalAlphaFrequency_eq_sum (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) : TotalZFrequency μ + TotalAlphaFrequency μ = μ.sum fun e m => (m : ℝ) * wE e := by
  rw [totalZFrequency_eq_sum]; simp only [TotalAlphaFrequency, wE, Finsupp.sum, ← Finset.sum_add_distrib, mul_add]

theorem gm_exp (w : (B.P × ElementaryTermShape h × Fin 3) → ℝ) (μ : (B.P × ElementaryTermShape h × Fin 3) →₀ ℕ) :
    gm (fun e => ((Real.exp (-2 * w e) : ℝ) : ℂ)) μ = ((Real.exp (-2 * μ.sum fun e m => (m : ℝ) * w e) : ℝ) : ℂ) := by
  simp only [gm, Finsupp.prod, Finsupp.sum, Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring

theorem gm_congr {E : Type} (a b : E → ℂ) (μ : E →₀ ℕ) (hab : ∀ e ∈ μ.support, a e = b e) : gm a μ = gm b μ := by
  simp only [gm, Finsupp.prod]
  exact Finset.prod_congr rfl fun e he => by rw [hab e he]

theorem exponentialMultiplicityTerm_congr {E : Type} (a b : E → ℂ) (μ : E →₀ ℕ) (hab : ∀ e ∈ μ.support, a e = b e) :
    exponentialMultiplicityTerm a μ = exponentialMultiplicityTerm b μ := by
  simp only [exponentialMultiplicityTerm, gm_congr a b μ hab]

theorem rankin (hM : MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (cs : Equiv.Perm (Fin h) → ℂ) (hcs : ∀ σ, ‖cs σ‖ ≤ 1)
    (cf : (B.P × ElementaryTermShape h × Fin 3) → ℂ) (F0 : Finset (B.P × ElementaryTermShape h × Fin 3)) {Kc Wm : ℝ} (hKc0 : 0 ≤ Kc)
    (hKc : ∀ e ∈ F0, ‖cf e‖ ≤ Kc) (hw : ∀ e ∈ F0, Real.log (nm e.1) ≤ wE e)
    (Sv0 : Finset (RemainderFamilyIndex B h)) (hsv : ∀ n ∈ Sv0, n.2.support ⊆ F0 ∧ TotalZFrequency n.2 + TotalAlphaFrequency n.2 ≤ Wm) :
    ∑ n ∈ Sv0, ‖cs n.1 * exponentialMultiplicityTerm cf n.2‖ ≤ (Fintype.card (Equiv.Perm (Fin h)) : ℝ) * Real.exp (2 * Wm) *
      Real.exp (Kc * (Fintype.card (ElementaryTermShape h × Fin 3) * ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ)))) := by
  set l : (B.P × ElementaryTermShape h × Fin 3) → ℂ := fun e => if e ∈ F0 then cf e * ((Real.exp (-2 * wE e) : ℝ) : ℂ) else 0
    with hl
  have hlfin : ∀ e ∉ F0, l e = 0 := fun e he => by simp [hl, he]
  have hls : Summable fun e => ‖l e‖ := summable_of_ne_finset_zero (s := F0) fun e he => by simp [hlfin e he]
  obtain ⟨-, hg2⟩ := hasSum_exponentialMultiplicityTerm l hls
  have h1 : ∀ n ∈ Sv0, ‖cs n.1 * exponentialMultiplicityTerm cf n.2‖ ≤ Real.exp (2 * Wm) * ‖exponentialMultiplicityTerm l n.2‖ := fun n hn => by
    obtain ⟨hsub, hW⟩ := hsv n hn
    have e1 : exponentialMultiplicityTerm l n.2 = exponentialMultiplicityTerm cf n.2 * ((Real.exp (-2 * n.2.sum fun e m => (m : ℝ) * wE e) : ℝ) : ℂ) := by
      rw [exponentialMultiplicityTerm_congr l (fun e => cf e * ((Real.exp (-2 * wE e) : ℝ) : ℂ)) n.2 fun e he => by simp [hl, hsub he],
        exponentialMultiplicityTerm_split, gm_exp]
    rw [e1, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← totalZFrequency_add_totalAlphaFrequency_eq_sum]
    have h3 : Real.exp (2 * Wm) * Real.exp (-2 * (TotalZFrequency n.2 + TotalAlphaFrequency n.2)) ≥ 1 := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc ‖cs n.1‖ * ‖exponentialMultiplicityTerm cf n.2‖ ≤ 1 * ‖exponentialMultiplicityTerm cf n.2‖ := mul_le_mul_of_nonneg_right (hcs _) (norm_nonneg _)
      _ ≤ (Real.exp (2 * Wm) * Real.exp (-2 * (TotalZFrequency n.2 + TotalAlphaFrequency n.2))) * ‖exponentialMultiplicityTerm cf n.2‖ :=
          mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = _ := by ring
  have h2 : ∑ n ∈ Sv0, ‖exponentialMultiplicityTerm l n.2‖ ≤ (Fintype.card (Equiv.Perm (Fin h)) : ℝ) * Real.exp (∑' e, ‖l e‖) := by
    set T := Sv0.image Prod.snd
    calc ∑ n ∈ Sv0, ‖exponentialMultiplicityTerm l n.2‖ ≤ ∑ n ∈ (Finset.univ : Finset (Equiv.Perm (Fin h))) ×ˢ T, ‖exponentialMultiplicityTerm l n.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => Finset.mem_product.2 ⟨Finset.mem_univ _,
            Finset.mem_image_of_mem _ hn⟩) fun _ _ _ => norm_nonneg _
      _ = (Fintype.card (Equiv.Perm (Fin h)) : ℝ) * ∑ μ ∈ T, ‖exponentialMultiplicityTerm l μ‖ := by
          simp [Finset.sum_product, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := by
          have hT : ∑ μ ∈ T, ‖exponentialMultiplicityTerm l μ‖ ≤ ∑' μ, ‖exponentialMultiplicityTerm l μ‖ :=
            hg2.summable.sum_le_tsum _ fun _ _ => norm_nonneg _
          rw [hg2.tsum_eq] at hT
          exact mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)
  have hsumm := (hM _ hP).2.2.1 2 (by norm_num)
  have h3 : ∑' e, ‖l e‖ ≤ Kc * (Fintype.card (ElementaryTermShape h × Fin 3) * ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ))) := by
    have hS2 : Summable fun e : B.P × ElementaryTermShape h × Fin 3 => (nm e.1 : ℝ) ^ (-(2 : ℝ)) := by
      have := summable_mul_of_summable_norm (f := fun p : B.P => (nm p : ℝ) ^ (-(2 : ℝ)))
        (g := fun _ : ElementaryTermShape h × Fin 3 => (1 : ℝ))
        (hsumm.congr fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]) Summable.of_finite
      simpa using this
    have ht : ∑' e : B.P × ElementaryTermShape h × Fin 3, (nm e.1 : ℝ) ^ (-(2 : ℝ)) =
        Fintype.card (ElementaryTermShape h × Fin 3) * ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ)) := by
      rw [hS2.tsum_prod' fun p => Summable.of_finite]
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [tsum_mul_left]
    rw [← ht, ← tsum_mul_left]
    refine hls.tsum_le_tsum (fun e => ?_) (hS2.mul_left Kc)
    by_cases he : e ∈ F0
    · have hn2 := ((hM _ hP).1 e.1).2.2.2
      have hn0 : (0 : ℝ) < nm e.1 := by exact_mod_cast (by omega : 0 < nm e.1)
      simp only [hl, he, if_true, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul (hKc e he) ?_ (Real.exp_pos _).le hKc0
      rw [Real.rpow_def_of_pos hn0]
      exact Real.exp_le_exp.2 (by linarith [hw e he])
    · rw [hlfin e he, norm_zero]; positivity
  calc ∑ n ∈ Sv0, ‖cs n.1 * exponentialMultiplicityTerm cf n.2‖ ≤ ∑ n ∈ Sv0, Real.exp (2 * Wm) * ‖exponentialMultiplicityTerm l n.2‖ := Finset.sum_le_sum h1
    _ = Real.exp (2 * Wm) * ∑ n ∈ Sv0, ‖exponentialMultiplicityTerm l n.2‖ := by rw [Finset.mul_sum]
    _ ≤ Real.exp (2 * Wm) * ((Fintype.card (Equiv.Perm (Fin h)) : ℝ) * Real.exp (∑' e, ‖l e‖)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ ≤ Real.exp (2 * Wm) * ((Fintype.card (Equiv.Perm (Fin h)) : ℝ) *
          Real.exp (Kc * (Fintype.card (ElementaryTermShape h × Fin 3) * ∑' p : B.P, (nm p : ℝ) ^ (-(2 : ℝ))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3) (Nat.cast_nonneg _))
          (Real.exp_pos _).le
    _ = _ := by ring
end bound

end ArtinGaloisProofs.WeightFactorizationAssembly
