import Mathlib
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate

def nv (II : Finset ℤ) (v : ℤ → ℂ) : ℝ := Real.sqrt (∑ t ∈ II, ‖v t‖ ^ 2)
def Pap (II : Finset ℤ) (P : ℤ → ℤ → ℂ) (v : ℤ → ℂ) : ℤ → ℂ := fun t => ∑ t' ∈ II, P t t' * v t'
def HS (II : Finset ℤ) (P : ℤ → ℤ → ℂ) : ℝ := ∑ t ∈ II, ∑ t' ∈ II, ‖P t t'‖ ^ 2
def toE (II : Finset ℤ) (v : ℤ → ℂ) : EuclideanSpace ℂ II := WithLp.toLp 2 (fun t : II => v t)

lemma finsetNorm_eq_euclidean_norm (II : Finset ℤ) (v : ℤ → ℂ) : nv II v = ‖toE II v‖ := by
  rw [EuclideanSpace.norm_eq, nv]
  congr 1
  rw [← Finset.sum_coe_sort II]
  rfl

lemma finsetNorm_nonneg (II : Finset ℤ) (v : ℤ → ℂ) : 0 ≤ nv II v := Real.sqrt_nonneg _

lemma finsetNorm_add_le (II : Finset ℤ) (v w : ℤ → ℂ) : nv II (fun t => v t + w t) ≤ nv II v + nv II w := by
  rw [finsetNorm_eq_euclidean_norm, finsetNorm_eq_euclidean_norm, finsetNorm_eq_euclidean_norm]
  exact norm_add_le (toE II v) (toE II w)

lemma nv_sub_le_add (II : Finset ℤ) (v w : ℤ → ℂ) : nv II (fun t => v t - w t) ≤ nv II v + nv II w := by
  rw [finsetNorm_eq_euclidean_norm, finsetNorm_eq_euclidean_norm, finsetNorm_eq_euclidean_norm]
  exact norm_sub_le (toE II v) (toE II w)

lemma nv_le_nv_of_norm_le (II : Finset ℤ) (v w : ℤ → ℂ) (h : ∀ t ∈ II, ‖v t‖ ≤ ‖w t‖) : nv II v ≤ nv II w := by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun t ht => pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2

lemma finsetNorm_mul_le (II : Finset ℤ) (q v : ℤ → ℂ) (Q : ℝ) (hQ : 0 ≤ Q) (hq : ∀ t ∈ II, ‖q t‖ ≤ Q) :
    nv II (fun t => q t * v t) ≤ Q * nv II v := by
  rw [nv, nv, ← Real.sqrt_sq hQ, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq t ht) 2) (sq_nonneg _)

lemma nv_const_mul (II : Finset ℤ) (c : ℂ) (v : ℤ → ℂ) : nv II (fun t => c * v t) = ‖c‖ * nv II v := by
  rw [nv, nv, ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [norm_mul, mul_pow]

lemma norm_le_finsetNorm (II : Finset ℤ) (v : ℤ → ℂ) (t : ℤ) (ht : t ∈ II) : ‖v t‖ ≤ nv II v := by
  rw [nv, ← Real.sqrt_sq (norm_nonneg (v t))]
  apply Real.sqrt_le_sqrt
  exact Finset.single_le_sum (f := fun t => ‖v t‖ ^ 2) (fun _ _ => sq_nonneg _) ht

lemma Pap_le (II : Finset ℤ) (P : ℤ → ℤ → ℂ) (v : ℤ → ℂ) : nv II (Pap II P v) ≤ Real.sqrt (HS II P) * nv II v := by
  rw [nv, nv, HS, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  have h1 : ‖Pap II P v t‖ ≤ ∑ t' ∈ II, ‖P t t'‖ * ‖v t'‖ := by
    unfold Pap
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq II (fun t' => ‖P t t'‖) (fun t' => ‖v t'‖)
  calc ‖Pap II P v t‖ ^ 2 ≤ (∑ t' ∈ II, ‖P t t'‖ * ‖v t'‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

lemma Pap_sub (II : Finset ℤ) (P : ℤ → ℤ → ℂ) (v w : ℤ → ℂ) :
    Pap II P (fun t => v t - w t) = fun t => Pap II P v t - Pap II P w t := by
  ext t; simp only [Pap, mul_sub, Finset.sum_sub_distrib]

def diagonalSandwichProduct (II : Finset ℤ) (P : ℤ → ℤ → ℂ) (q : ℤ → ℂ) : ℤ → ℤ → ℂ :=
  fun t t' => ∑ s ∈ II, P t s * q s * P s t'

lemma Pap_mul_eq_Pap_sand_add (II : Finset ℤ) (P : ℤ → ℤ → ℂ) (q v : ℤ → ℂ) :
    Pap II P (fun s => q s * v s) =
      fun t => Pap II (diagonalSandwichProduct II P q) v t + Pap II P (fun s => q s * (v s - Pap II P v s)) t := by
  ext t
  simp only [Pap, diagonalSandwichProduct, Finset.sum_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := II) (t := II) (f := fun x y => P t y * q y * P y x * v x)]
  ring_nf

lemma nv_le_tsum_of_hasSum (II : Finset ℤ) (a : ℤ → ℂ) (x : ℤ → ℤ → ℂ) (y : ℤ → ℂ)
    (hy : ∀ t ∈ II, HasSum (fun m => a m * x m t) (y t)) (hs : Summable (fun m => ‖a m‖ * nv II (x m))) :
    nv II y ≤ ∑' m, ‖a m‖ * nv II (x m) := by
  set F : ℤ → EuclideanSpace ℂ II := fun m => toE II (fun t => a m * x m t) with hF
  have hn : ∀ m, ‖F m‖ = ‖a m‖ * nv II (x m) := fun m => by rw [hF, ← finsetNorm_eq_euclidean_norm, nv_const_mul]
  have hs' : Summable (fun m => ‖F m‖) := by simpa [hn] using hs
  have hS := (Summable.of_norm hs').hasSum
  have he : toE II y = ∑' m, F m := by
    ext t
    have h1 := hS.mapL (EuclideanSpace.proj (𝕜 := ℂ) t)
    have h2 := hy t t.2
    simp [hF, toE] at h1
    exact h2.unique h1
  rw [finsetNorm_eq_euclidean_norm, he]
  refine (norm_tsum_le_tsum_norm hs').trans (le_of_eq ?_)
  exact tsum_congr hn

end ArtinGaloisProofs.CutoffOperatorEstimate
