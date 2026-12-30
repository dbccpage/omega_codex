import Gln.ArtinConjecture.GaloisFields.LFunctions.TestPolynomial.Membership
set_option autoImplicit false
set_option linter.unusedVariables false
open Filter MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_s12
open ArtinGalois.AW ArtinGalois.AW.Places

section maj
variable {B : Places}

def mw (w : B.P → ℝ) (μ : B.P →₀ ℕ) : ℝ := μ.prod fun p k => w p ^ k

theorem mw_add_eq_mul (w : B.P → ℝ) (a b : B.P →₀ ℕ) : mw w (a + b) = mw w a * mw w b := by
  unfold mw
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

theorem mw_nonneg_of_nonneg (w : B.P → ℝ) (hw : ∀ p, 0 ≤ w p) (μ : B.P →₀ ℕ) : 0 ≤ mw w μ := by
  unfold mw Finsupp.prod
  exact Finset.prod_nonneg fun p _ => pow_nonneg (hw p) _

def WeightedCoefficientSum (F : Finset (B.P →₀ ℕ)) (w : B.P → ℝ) (P : MvPowerSeries B.P ℝ) : ℝ :=
  ∑ μ ∈ F, mw w μ * MvPowerSeries.coeff μ P

def NN (P : MvPowerSeries B.P ℝ) : Prop := ∀ μ, 0 ≤ MvPowerSeries.coeff μ P

theorem coeffNonneg_mul {P Q : MvPowerSeries B.P ℝ} (hP : NN P) (hQ : NN Q) : NN (P * Q) := fun μ => by
  rw [MvPowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun q _ => mul_nonneg (hP _) (hQ _)

theorem coeffNonneg_pow {P : MvPowerSeries B.P ℝ} (hP : NN P) : ∀ k : ℕ, NN (P ^ k)
  | 0 => fun μ => by rw [pow_zero, MvPowerSeries.coeff_one]; split_ifs <;> norm_num
  | k + 1 => by rw [pow_succ]; exact coeffNonneg_mul (coeffNonneg_pow hP k) hP

theorem weightedSum_nonneg (F : Finset (B.P →₀ ℕ)) (w : B.P → ℝ) (hw : ∀ p, 0 ≤ w p) {P : MvPowerSeries B.P ℝ}
    (hP : NN P) : 0 ≤ WeightedCoefficientSum F w P :=
  Finset.sum_nonneg fun μ _ => mul_nonneg (mw_nonneg_of_nonneg w hw μ) (hP μ)

theorem weightedCoefficientSum_mul_le (F : Finset (B.P →₀ ℕ)) (hF : ∀ μ ∈ F, ∀ ν ≤ μ, ν ∈ F) (w : B.P → ℝ) (hw : ∀ p, 0 ≤ w p)
    {P Q : MvPowerSeries B.P ℝ} (hP : NN P) (hQ : NN Q) : WeightedCoefficientSum F w (P * Q) ≤ WeightedCoefficientSum F w P * WeightedCoefficientSum F w Q := by
  set f : (B.P →₀ ℕ) × (B.P →₀ ℕ) → ℝ := fun q =>
    (mw w q.1 * MvPowerSeries.coeff q.1 P) * (mw w q.2 * MvPowerSeries.coeff q.2 Q) with hf
  have hf0 : ∀ q, 0 ≤ f q := fun q =>
    mul_nonneg (mul_nonneg (mw_nonneg_of_nonneg w hw _) (hP _)) (mul_nonneg (mw_nonneg_of_nonneg w hw _) (hQ _))
  have h1 : WeightedCoefficientSum F w (P * Q) = ∑ μ ∈ F, ∑ q ∈ (F ×ˢ F).filter (fun q => q.1 + q.2 = μ), f q := by
    unfold WeightedCoefficientSum
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [MvPowerSeries.coeff_mul, Finset.mul_sum]
    have e : Finset.HasAntidiagonal.antidiagonal μ = (F ×ˢ F).filter (fun q => q.1 + q.2 = μ) := by
      ext q
      simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro h
        exact ⟨⟨hF μ hμ _ (h ▸ le_self_add), hF μ hμ _ (h ▸ le_add_self)⟩, h⟩
      · exact fun h => h.2
    rw [e]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := (Finset.mem_filter.1 hq).2
    rw [hf]
    simp only
    rw [← hq', mw_add_eq_mul]
    ring
  have h2 : ∑ μ ∈ F, ∑ q ∈ (F ×ˢ F).filter (fun q => q.1 + q.2 = μ), f q =
      ∑ q ∈ (F ×ˢ F).filter (fun q => q.1 + q.2 ∈ F), f q := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun q : (B.P →₀ ℕ) × (B.P →₀ ℕ) => q.1 + q.2) (t := F)
      (fun q hq => (Finset.mem_filter.1 hq).2)]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2 ▸ hμ, h2⟩
    · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
  rw [h1, h2]
  calc ∑ q ∈ (F ×ˢ F).filter (fun q => q.1 + q.2 ∈ F), f q ≤ ∑ q ∈ F ×ˢ F, f q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => hf0 q
    _ = WeightedCoefficientSum F w P * WeightedCoefficientSum F w Q := by
        unfold WeightedCoefficientSum
        rw [Finset.sum_product, Finset.sum_mul_sum]

theorem weightedSum_one_le_one (F : Finset (B.P →₀ ℕ)) (w : B.P → ℝ) : WeightedCoefficientSum F w 1 ≤ 1 := by
  unfold WeightedCoefficientSum
  have : ∀ μ ∈ F, mw w μ * MvPowerSeries.coeff μ (1 : MvPowerSeries B.P ℝ) = if μ = 0 then 1 else 0 := by
    intro μ _
    rw [MvPowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp [mw]
    · simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  split_ifs <;> norm_num

theorem weightedSum_pow_le (F : Finset (B.P →₀ ℕ)) (hF : ∀ μ ∈ F, ∀ ν ≤ μ, ν ∈ F) (w : B.P → ℝ) (hw : ∀ p, 0 ≤ w p)
    {P : MvPowerSeries B.P ℝ} (hP : NN P) : ∀ k : ℕ, WeightedCoefficientSum F w (P ^ k) ≤ WeightedCoefficientSum F w P ^ k
  | 0 => by rw [pow_zero, pow_zero]; exact weightedSum_one_le_one F w
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (weightedCoefficientSum_mul_le F hF w hw (coeffNonneg_pow hP k) hP).trans
      (mul_le_mul_of_nonneg_right (weightedSum_pow_le F hF w hw hP k) (weightedSum_nonneg F w hw hP))

end maj
end ArtinGaloisProofs.a12_s12
