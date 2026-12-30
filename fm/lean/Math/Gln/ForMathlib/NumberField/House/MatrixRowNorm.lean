import Gln.ForMathlib.Compatibility02.Lemmas

open NumberField Finset

noncomputable section

namespace Matrix

variable {K ι κ ρ : Type} [Field K] [NumberField K] [Fintype ι] [Fintype κ] [Fintype ρ]
  (a : Matrix ρ κ (𝓞 K))

def rowNorm (j : ρ) : ℝ := ∑ k, house (a j k : K)

def hadamardSize : ℝ := ∑ j, Real.log (a.rowNorm j + 1)

omit [Fintype ρ] in
theorem rowNorm_nonneg (j) : 0 ≤ a.rowNorm j := sum_nonneg fun _ _ => house_nonneg _

theorem hadamardSize_nonneg : 0 ≤ a.hadamardSize :=
  sum_nonneg fun j _ => Real.log_nonneg (le_add_of_nonneg_left (a.rowNorm_nonneg j))

variable {a} in
theorem hadamardSize_le {c : ρ → ℝ} (le : ∀ j, a.rowNorm j ≤ c j) :
    a.hadamardSize ≤ ∑ j, Real.log (c j + 1) := sum_le_sum fun j _ =>
  Real.log_le_log (by linarith [a.rowNorm_nonneg j]) (add_le_add_left (le j) 1)

omit [Fintype ρ]

@[simp] theorem rowNorm_zero (j) : (0 : Matrix ρ κ (𝓞 K)).rowNorm j = 0 := by simp [rowNorm, house]

@[simp] theorem rowNorm_one [DecidableEq κ] (j) : (1 : Matrix κ κ (𝓞 K)).rowNorm j = 1 := by
  simp [rowNorm, Matrix.one_apply, apply_ite, house]

@[simp] theorem rowNorm_fromCols (b : Matrix ρ ι (𝓞 K)) (j) :
    (a.fromCols b).rowNorm j = a.rowNorm j + b.rowNorm j := by
  simp [rowNorm]

theorem rowNorm_mul_le {w : Matrix κ ι (𝓞 K)} {c : κ → ℝ} (le : ∀ k, w.rowNorm k ≤ c k) (j) :
    (a * w).rowNorm j ≤ ∑ k, house (a j k : K) * c k :=
  calc _ ≤ ∑ i, ∑ k, house (a j k : K) * house (w k i : K) := sum_le_sum fun i _ => by
        simp only [Matrix.mul_apply, map_sum, _root_.map_mul]
        grw [house_sum_le_sum_house, house_mul_le]
    _ = ∑ k, house (a j k : K) * w.rowNorm k := by simpa [rowNorm, Finset.mul_sum] using! sum_comm
    _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (le k) (house_nonneg _)

end Matrix
