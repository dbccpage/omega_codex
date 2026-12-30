import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.LineShift
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

theorem len_le_len_add_inner (hnm : ∀ p : P.P, 1 ≤ nm p) (k a b c d : P.P →₀ ℕ) :
    (len k : ℝ) ≤ len (a + (b + k) + c + d) := by
  rw [show a + (b + k) + c + d = k + (a + b + c + d) by abel]; exact len_le_add' hnm _ _

theorem len_le_len_add_three (hnm : ∀ p : P.P, 1 ≤ nm p) (k a b c : P.P →₀ ℕ) : (len k : ℝ) ≤ len (k + a + b + c) := by
  rw [add_assoc, add_assoc]; exact len_le_add' hnm _ _

section two
variable {U U' ι : Type} [MeasurableSpace U] [MeasurableSpace U']
variable (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hnm : ∀ p : P.P, 1 ≤ nm p) (m : Measure U) (m' : Measure U') [SigmaFinite m]
  [SigmaFinite m'] (X : Side P U) (X' : Side P U') (bigp : P.P → Prop) (TT : Finset (P.P →₀ ℕ)) (L : ℝ)
  (hX : X.HasFactorAnalyticInputs m bigp TT L) (hX' : X'.HasFactorAnalyticInputs m' bigp TT L) (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ)

include hMexp hX hX' in
theorem sourceBilinearIntegral_eq (ν₁ ν₂ κ : P.P →₀ ℕ) (h₁ : ∀ p ∈ ν₁.support, bigp p) (h₂ : ∀ p ∈ ν₂.support, bigp p) :
    SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ =
      if ν₁ ∈ TT ∧ ν₂ ∈ TT then monomialMoment (m.prod m') (ProductMonomialIntegrand X X' Fs d s₁ s₂ ν₁ ν₂) (b1 X X' l₁ l₂) κ else 0 := by
  rw [(sourceBilinearIntegral_exp hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ).2]
  by_cases e₁ : ν₁ ∈ TT
  · by_cases e₂ : ν₂ ∈ TT
    · rw [if_pos ⟨e₁, e₂⟩, (target_eq_sum_integral_mul_conj_integral hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ).2]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hX.mixedCondition _ _ h₁, hX'.mixedCondition _ _ h₂, if_pos e₁, if_pos e₂]
    · rw [if_neg (fun h => e₂ h.2)]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [hX'.mixedCondition _ _ h₂, if_neg e₂, map_zero, mul_zero, mul_zero]
  · rw [if_neg (fun h => e₁ h.1)]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [hX.mixedCondition _ _ h₁, if_neg e₁, zero_mul, mul_zero]

include hMexp hnm hX hX' in
theorem sourceBilinearIntegral_zero1 (ν₁ ν₂ κ : P.P →₀ ℕ) (h : L < len ν₁) : SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ = 0 := by
  rw [(sourceBilinearIntegral_exp hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ).2]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [hX.fam _ _ (lt_of_lt_of_le h ?_), zero_mul, mul_zero]
  exact len_le_len_add_three hnm _ _ _ _

include hMexp hnm hX hX' in
theorem sourceBilinearIntegral_zero2 (ν₁ ν₂ κ : P.P →₀ ℕ) (h : L < len ν₂) : SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ = 0 := by
  rw [(sourceBilinearIntegral_exp hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ).2]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [hX'.fam _ _ (lt_of_lt_of_le h ?_), map_zero, mul_zero, mul_zero]
  exact len_le_len_add_three hnm _ _ _ _

include hMexp hnm hX hX' in
theorem sourceBilinearIntegral_zeroκ (hL : 0 ≤ L) (ν₁ ν₂ κ : P.P →₀ ℕ) (h : L * L < len κ) :
    SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ = 0 := by
  rw [(sourceBilinearIntegral_exp hMexp m m' X X' bigp TT L hX hX' Fs d s₁ s₂ l₁ l₂ ν₁ ν₂ κ).2]
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hk : (len κ : ℝ) = len q.2.1 * len q.2.2 := by rw [← hq.2, len_add, Nat.cast_mul]
  by_cases h1 : L < len q.2.1
  · rw [hX.fam _ _ (lt_of_lt_of_le h1 ?_), zero_mul, mul_zero]
    show (len q.2.1 : ℝ) ≤ len (ν₁ + ((s₁ q.1).1 + q.2.1) + ((s₁ q.1).2.1 + 0) + ((s₁ q.1).2.2 + 0))
    exact len_le_len_add_inner hnm _ _ _ _ _
  · have h2 : L < len q.2.2 := by
      by_contra h2
      push Not at h1 h2
      have : (len κ : ℝ) ≤ L * L := by
        rw [hk]; exact mul_le_mul h1 h2 (Nat.cast_nonneg _) hL
      linarith
    rw [hX'.fam _ _ (lt_of_lt_of_le h2 ?_), map_zero, mul_zero, mul_zero]
    show (len q.2.2 : ℝ) ≤ len (ν₂ + ((s₂ q.1).1 + monomialCompBar q.2.2) + ((s₂ q.1).2.1 + 0) + ((s₂ q.1).2.2 + 0))
    rw [← len_mbar_eq q.2.2]
    exact len_le_len_add_inner hnm _ _ _ _ _

theorem M0_eq (μ : P.P →₀ ℕ) :
    monomialMoment (m.prod m') (H0 X X' Fs d s₁ s₂) (b0 X X' l₁ l₂) μ = SourceBilinearIntegral m m' X X' Fs d s₁ s₂ l₁ l₂ 0 0 μ := by
  unfold monomialMoment SourceBilinearIntegral H0
  congr 1; funext t
  rw [mono_zero, mono_zero, mul_one, mul_one]

end two
end ArtinGaloisProofs.A6Flat
