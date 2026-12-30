import Gln.ArtinConjecture.GaloisFields.Analysis.ResidueExpansion.Fubini
set_option autoImplicit false
open MeasureTheory Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MultivariateResidueExpansion
namespace Dat
variable {n k₀ : ℕ} (d : Dat (n + 1) k₀)

theorem den_free (j : Fin (n + 1)) (s : ContourState k₀) (hs : ∀ b, s ≠ some (some b)) (z : ℂ) :
    d.den j s z = ∏ w ∈ (Finset.univ.filter (d.E j)).image d.p, (z - w) := by
  rw [Finset.prod_image (fun x _ y _ h => d.inj h), Finset.prod_filter]
  unfold den
  refine Finset.prod_congr rfl fun b _ => ?_
  simp [hs b]

theorem res_sum (j : Fin (n + 1)) (g : ℂ → ℂ) :
    2 * (Real.pi : ℂ) * ∑ w ∈ (Finset.univ.filter (d.E j)).image d.p,
        g w / ∏ w' ∈ ((Finset.univ.filter (d.E j)).image d.p).erase w, (w - w') =
      ∑ b, d.wt j (some (some b)) * (g (d.p b) / d.den j (some (some b)) (d.p b)) := by
  rw [Finset.sum_image (fun x _ y _ h => d.inj h), Finset.mul_sum]
  have hw : ∀ b, d.wt j (some (some b)) * (g (d.p b) / d.den j (some (some b)) (d.p b)) =
      if d.E j b then 2 * (Real.pi : ℂ) * (g (d.p b) / d.den j (some (some b)) (d.p b)) else 0 := by
    intro b
    show (if d.E j b then (2 * Real.pi : ℂ) else 0) * _ = _
    split_ifs <;> simp
  simp_rw [hw]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  congr 2
  rw [← Finset.image_erase d.inj, Finset.prod_image (fun x _ y _ h => d.inj h)]
  unfold den
  rw [← Finset.prod_filter]
  congr 1
  ext b'
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Option.some.injEq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 h.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 h.symm, h1⟩

theorem key (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (y : Fin n → ℝ) :
    d.inner σ j none y = ∑ o : Option (Fin k₀), d.wt j (some o) * d.inner σ j (some o) y := by
  obtain ⟨B, hB⟩ := d.exists_norm_Gy_le_on_strip σ j y
  have hZ : ∀ w ∈ (Finset.univ.filter (d.E j)).image d.p, d.κ' < w.re ∧ w.re < d.κ := by
    intro w hw
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hw
    exact d.hp b
  have h1 := shift1 d.le (d.analyticOnNhd_Gy σ j y) hZ hB
  rw [Fintype.sum_option]
  have e0 : d.inner σ j none y = ∫ t : ℝ, d.PartialIntegrand σ j y (d.κ + t * I) /
      ∏ w ∈ (Finset.univ.filter (d.E j)).image d.p, ((d.κ : ℂ) + t * I - w) := by
    show ∫ t : ℝ, d.PartialIntegrand σ j y (d.κ + t * I) / d.den j none (d.κ + t * I) = _
    simp only [d.den_free j none (fun b => by simp)]
  have e1 : d.wt j (some none) * d.inner σ j (some none) y = ∫ t : ℝ, d.PartialIntegrand σ j y (d.κ' + t * I) /
      ∏ w ∈ (Finset.univ.filter (d.E j)).image d.p, ((d.κ' : ℂ) + t * I - w) := by
    show 1 * ∫ t : ℝ, d.PartialIntegrand σ j y (d.κ' + t * I) / d.den j (some none) (d.κ' + t * I) = _
    rw [one_mul]
    simp only [d.den_free j (some none) (fun b => by simp)]
  have e2 : ∀ b, d.inner σ j (some (some b)) y = d.PartialIntegrand σ j y (d.p b) / d.den j (some (some b)) (d.p b) := by
    intro b
    show ∫ _ : ℝ, d.PartialIntegrand σ j y (d.p b) / d.den j (some (some b)) (d.p b) ∂(Measure.dirac 0) = _
    simp
  simp only [e2]
  rw [e0, h1, e1, ← d.res_sum j (d.PartialIntegrand σ j y)]

theorem II_update_eq_mul_integral_inner (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (s : ContourState k₀) :
    d.WeightedIteratedIntegral (Function.update σ j s) = d.wt j s * (∏ i, d.wt (j.succAbove i) (σ (j.succAbove i))) *
      ∫ y, d.inner σ j s y ∂Measure.pi (fun i => nu (σ (j.succAbove i))) := by
  have hupd : ∀ i, Function.update σ j s (j.succAbove i) = σ (j.succAbove i) :=
    fun i => Function.update_of_ne (Fin.succAbove_ne j i) _ _
  rw [WeightedIteratedIntegral, (d.fubini_integral_pi_update_eq_integral_inner σ j s).2, Fin.prod_univ_succAbove _ j]
  simp only [Function.update_self, hupd]

theorem step (σ : Fin (n + 1) → ContourState k₀) (j : Fin (n + 1)) (hj : σ j = none) :
    d.WeightedIteratedIntegral σ = ∑ o : Option (Fin k₀), d.WeightedIteratedIntegral (Function.update σ j (some o)) := by
  have hσ : Function.update σ j none = σ := by rw [← hj]; exact Function.update_eq_self j σ
  conv_lhs => rw [← hσ]
  rw [d.II_update_eq_mul_integral_inner]
  simp_rw [d.II_update_eq_mul_integral_inner]
  have hk : ∀ y, d.inner σ j none y = ∑ o : Option (Fin k₀), d.wt j (some o) * d.inner σ j (some o) y :=
    d.key σ j
  simp_rw [hk]
  rw [integral_finsetSum _ (fun o _ => ((d.fubini_integral_pi_update_eq_integral_inner σ j (some o)).1.const_mul (d.wt j (some o))))]
  simp_rw [integral_const_mul]
  have hw0 : d.wt j none = 1 := rfl
  rw [hw0, one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  ring

end Dat
end ArtinGaloisProofs.MultivariateResidueExpansion
