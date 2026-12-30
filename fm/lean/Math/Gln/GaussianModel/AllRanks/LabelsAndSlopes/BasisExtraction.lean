import Gln.GaussianModel.AllRanks.Chart.Field.Basis
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

namespace Grand.Label

open Matrix Filter 𝔸

variable {n : ℕ} [HasField n]

structure InOrder (a : Fld n) : Prop where
  integral : IsIntegral ℤ a
  mem (i j) : multIn n 𝔸f a i j ∈ Zhat

theorem eventually_inOrder (a : Fld n) : ∀ᶠ m : ℕ in divisible, InOrder ((m : ℚ) • a) := by
  filter_upwards [eventually_isIntegral a, Tube.OverField.eventually_mult a] with m i ⟨A, e⟩
  exact ⟨by simpa [Rat.smul_def] using i, fun i j => by rw [multIn_apply, ← e]; exact algebraMap_mem_Zhat.2 ⟨_, rfl⟩⟩

theorem exists_combination {ρ : Fld n → Matrix (Fin n) (Fin n) ℚ} {β : Matrix (Fin n) (Fin n) ℚ} (u : IsUnit β) (e : ∀ a, β * ρ a = mult n a * β) :
    ∃ (σ : Fin (frank n) → Fin n) (m : ℕ), m ≠ 0 ∧ ∀ i, ∃ a : Fin (frank n) → Fld n, (∀ j, InOrder (a j)) ∧
      ∀ l, ∑ j, (ρ (a j) l (σ j) : ℝ) = if l = i then (m : ℝ) else 0 := by
  obtain ⟨σ, -, li⟩ := Tube.OverField.exists_greedy (F := Fld n)
    ((linearIndependent_cols_iff_isUnit.2 u).map' (restrictionCoordinates n).symm.toLinearMap (LinearEquiv.ker _)) (frank n) (fieldRank_mul_finrank n).le
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun _).1
    ((li.span_eq_top_of_card_eq_finrank (by simp)).ge (Submodule.mem_top (x := (restrictionCoordinates n).symm (β.col i))))
  obtain ⟨m, z, o⟩ := (divisible_ne_zero.and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_inOrder (a i j))).exists
  refine ⟨σ, m, z, fun i => ⟨_, o i, fun l => ?_⟩⟩
  have : ∑ j, ρ ((m : ℚ) • a i j) *ᵥ Pi.single (σ j) 1 = (m : ℚ) • Pi.single i 1 := mulVec_injective_iff_isUnit.2 u <| (restrictionCoordinates n).symm.injective <| by
    simp only [mulVec_sum, mulVec_mulVec, e]
    simp only [← mulVec_mulVec, map_sum, restrictionCoordinates_symm_mult]
    simp only [mulVec_smul, map_smul, mulVec_single_one, ← ha i, Finset.smul_sum, smul_assoc]
    rfl
  replace this := congr(($this l : ℝ))
  simpa [Pi.single_apply, apply_ite] using this

def Stable (L : AddSubgroup (Fin n → ℝ)) : Prop := ∀ a : Fld n, InOrder a → ∀ v ∈ L, multIn n ℝ a *ᵥ v ∈ L

def LinearIn (δ : GL (Fin n) ℚ) (y : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ a, Commute (y * (GeneralLinearGroup.map (algebraMap ℚ ℝ) δ).1) (multIn n ℝ a)

variable {δ : GL (Fin n) ℚ} {y : Matrix (Fin n) (Fin n) ℝ}

theorem LinearIn.smul (h : LinearIn δ y) (r : ℝ) : LinearIn δ (r • y) := fun a => by rw [Matrix.smul_mul]; exact (h a).smul_left r

theorem LinearIn.mul_eq (h : LinearIn δ y) (a) : multIn n ℝ a * y = y * (δ.1 * mult n a * δ⁻¹.1).map Rat.cast := by
  refine (GeneralLinearGroup.map (algebraMap ℚ ℝ) δ).isUnit.mul_right_cancel ?_
  rw [mul_assoc, ← (h a).eq, mul_assoc, mul_assoc y]
  have := congrArg (algebraMap ℚ ℝ).mapMatrix (Units.inv_mul_cancel_right (δ.1 * mult n a) δ).symm
  rw [map_mul, map_mul] at this
  rw [multIn_eq]
  exact congrArg _ this

variable (δ)

theorem exists_generators : ∃ (σ : Fin (frank n) → Fin n) (m : ℕ), m ≠ 0 ∧ ∀ {y L}, LinearIn δ y → Stable L → (∀ j, y.col (σ j) ∈ L) → ∀ i, m • y.col i ∈ L := by
  obtain ⟨σ, m, z, h⟩ := exists_combination (ρ := fun a => δ.1 * mult n a * δ⁻¹.1) δ⁻¹.isUnit fun a => by rw [mul_assoc, Units.inv_mul_cancel_left]
  refine ⟨σ, m, z, fun {y L} hy s mem i => ?_⟩
  obtain ⟨a, o, e⟩ := h i
  convert sum_mem (t := .univ) fun j _ => s _ (o j) _ (mem j)
  ext l
  change _ = (∑ j, (multIn n ℝ (a j) * y).col (σ j)) l
  simp only [hy.mul_eq, Finset.sum_apply, col_apply, mul_apply (M := y), map_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, e]
  simp [mul_comm]

theorem exists_dual_generators : ∃ (σ : Fin (frank n) → Fin n) (m : ℕ), m ≠ 0 ∧ ∀ {y L}, LinearIn δ y → Stable L →
    (∀ j v, y *ᵥ v ∈ L → ∃ t : ℤ, v (σ j) = t) → ∀ v, y *ᵥ v ∈ L → ∀ i, ∃ t : ℤ, m * v i = t := by
  obtain ⟨σ, m, z, h⟩ := exists_combination (ρ := fun a => (δ.1 * mult n a * δ⁻¹.1)ᵀ) ((twistIn n ℚ).isUnit.mul ((isUnit_transpose _).2 δ.isUnit)) fun a => by
    rw [mul_assoc, ← transpose_mul, Units.inv_mul_cancel_right, transpose_mul, transpose_mult]
    simp only [← mul_assoc, val_twistIn_mul_self, one_mul]
  refine ⟨σ, m, z, fun {y L} hy s int v mem i => ?_⟩
  obtain ⟨a, o, e⟩ := h i
  choose t ht using fun j => int j ((δ.1 * mult n (a j) * δ⁻¹.1).map Rat.cast *ᵥ v) (by rw [mulVec_mulVec, ← hy.mul_eq, ← mulVec_mulVec]; exact s _ (o j) _ mem)
  refine ⟨∑ j, t j, ?_⟩
  simp only [transpose_apply] at e
  simp only [Int.cast_sum, ← ht, mulVec, dotProduct, map_apply]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, e]
  simp

end Grand.Label
