import Gln.GaussianModel.AllRanks.SmallDirections.Defs

noncomputable section

namespace Grand.SmallDir

open NumberField Real Finset Weil Scalar

variable {n : ℕ} {C X : ℝ} (K : Type) [Field K] [NumberField K] (α : Fin n → ℤ) (c : 1 ≤ C) (x : 1 ≤ X) (h : X * ∑ i, |(α i : ℝ)| ≤ exp C)

def ofInt : SmallDir n C X K where
  members := (Int.castAddHom K).range
  res _ _ := 0
  res_sub := by simp
  depth := 0
  depth_nonneg := le_rfl
  depth_le := primes_nonneg _
  cap := 0
  cap_nonneg := le_rfl
  deg_cap := by simp; linarith
  abv_le := by rintro 𝔭 _ ⟨m, rfl⟩; simpa using abv_int_le 𝔭 m
  one_le_const := c
  one_le := x
  site := Fintype.linearCombination ℚ fun i => α i
  injective := by simp
  site_mem t := ⟨t ⬝ᵥ α, by simp [dotProduct, Fintype.linearCombination_apply, Algebra.smul_def]⟩
  house_le t := by
    grw [Fintype.linearCombination_apply, house_sum_le_sum_house, ← h, show X * (∑ i, |(α i : ℝ)|) * (‖t‖ / X) = ∑ i, ‖t‖ * |(α i : ℝ)| by rw [← mul_sum]; field]
    refine sum_le_sum fun i _ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_
    grw [← norm_le_pi_norm t i]; simp [Algebra.smul_def, ← Rat.norm_cast_real]

theorem site_ofInt (t) : (ofInt K α c x h).site t = (∑ i, t i * α i : ℚ) := by simp [ofInt, Fintype.linearCombination_apply, Algebra.smul_def]

theorem int_mem (m : ℤ) : (m : K) ∈ (ofInt K α c x h).members := ⟨m, rfl⟩

end Grand.SmallDir

namespace Grand.SmallDir

open NumberField Real Finset Weil Scalar

variable {n : ℕ} {C X : ℝ} {K : Type} [Field K] [NumberField K] (β : Fin n → K) (int : ∀ i, IsIntegral ℤ (β i)) (c : 1 ≤ C) (x : 1 ≤ X)
  (h : X * ∑ i, house (β i) ≤ exp C)

def ofIntegral : SmallDir n C X K where
  members := (integralClosure ℤ K).toSubring.toAddSubgroup
  res _ _ := 0
  res_sub := by simp
  depth := 0
  depth_nonneg := le_rfl
  depth_le := primes_nonneg _
  cap := 0
  cap_nonneg := le_rfl
  deg_cap := by simp; linarith
  abv_le 𝔭 y m := (show abv (.inr 𝔭) y ≤ 1 from 𝔭.adicAbv_coe_le_one _ (⟨y, m⟩ : 𝓞 K)).trans (by simp)
  one_le_const := c
  one_le := x
  site := Fintype.linearCombination ℚ β
  injective := by simp
  site_mem t := by
    change IsIntegral ℤ _
    simpa only [Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul] using IsIntegral.sum (s := univ) _ fun i _ => (int i).zsmul (t i)
  house_le t := by
    grw [Fintype.linearCombination_apply, house_sum_le_sum_house, ← h, show X * (∑ i, house (β i)) * (‖t‖ / X) = ∑ i, ‖t‖ * house (β i) by rw [← mul_sum]; field]
    refine sum_le_sum fun i _ => (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (house_nonneg _))).2 fun σ => ?_
    grw [← norm_embedding_le_house (β i) σ, ← norm_le_pi_norm t i]; simp [Algebra.smul_def, ← Rat.norm_cast_real]

theorem site_ofIntegral (t) : (ofIntegral β int c x h).site t = ∑ i, t i * β i := by simp [ofIntegral, Fintype.linearCombination_apply, Algebra.smul_def]

theorem mem_ofIntegral {y : K} : y ∈ (ofIntegral β int c x h).members ↔ IsIntegral ℤ y := .rfl

end Grand.SmallDir
