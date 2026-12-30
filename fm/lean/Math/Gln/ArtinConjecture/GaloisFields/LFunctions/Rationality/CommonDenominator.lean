import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.LowestTerms
set_option autoImplicit false
noncomputable section
open Polynomial Finset
namespace ArtinGaloisProofs.a5_x3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def numA (K : ℂ) (e : ℤ) (M : ℕ) (w : ι → ℂ) (v : ι → ℤ) (rb Ra Rb : ι → ℂ[X]) : ℂ[X] :=
  C K * ∑ i, C (w i) * Polynomial.X ^ (v i + e + M).toNat * Ra i * (∏ j, rb j) * ∏ j ∈ univ.erase i, Rb j

def denB (M : ℕ) (rb Rb : ι → ℂ[X]) : ℂ[X] := (∏ i, (rb i * Rb i)) * Polynomial.X ^ M

theorem hz3 (x : ℂ) (hx : x ≠ 0) (a e : ℤ) (M : ℕ) (h : 0 ≤ a + e + M) :
    x ^ e * x ^ a * x ^ M = x ^ (a + e + M).toNat := by
  rw [← zpow_natCast x M, ← zpow_natCast x (a + e + M).toNat, ← zpow_add₀ hx, ← zpow_add₀ hx, Int.toNat_of_nonneg h]
  congr 1; ring

set_option maxHeartbeats 800000 in
theorem sum_mul_commonDenominator_eq_numerator (x K : ℂ) (hx : x ≠ 0) (e : ℤ) (M : ℕ) (w : ι → ℂ) (v : ι → ℤ) (fD : ι → ℂ) (rb Ra Rb : ι → ℂ[X])
    (hM : ∀ i, 0 ≤ v i + e + M) (hD : ∀ i, fD i * (Rb i).eval x = (Ra i).eval x) :
    (K * x ^ e * ∑ i, w i * x ^ v i * fD i) * (denB M rb Rb).eval x = (numA K e M w v rb Ra Rb).eval x := by
  simp only [numA, denB, eval_mul, eval_finsetSum, eval_prod, eval_pow, eval_X, eval_C, prod_mul_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ (fun j => (Rb j).eval x) (mem_univ i)]
  have hz := hz3 x hx (v i) e M (hM i)
  linear_combination (K * w i * (∏ j, (rb j).eval x) * (∏ j ∈ univ.erase i, (Rb j).eval x) * (x ^ e * x ^ v i * x ^ M)) * hD i
    + (K * w i * (∏ j, (rb j).eval x) * (∏ j ∈ univ.erase i, (Rb j).eval x) * (Ra i).eval x) * hz

set_option maxHeartbeats 800000 in
theorem mul_sum_mul_commonDenominator_eq (x K : ℂ) (hx : x ≠ 0) (hK : K ≠ 0) (e : ℤ) (M : ℕ) (w : ι → ℂ) (v : ι → ℤ) (f : ι → ℂ)
    (rb ra Ra Rb : ι → ℂ[X]) (pa pb : ℂ)
    (hM : ∀ i, 0 ≤ v i + e + M) (hF : ∀ i, f i * (rb i).eval x = (ra i).eval x)
    (hFE : ∀ i, (Ra i).eval x * (rb i).eval x * pb = pa * (ra i).eval x * (Rb i).eval x) :
    pa * (∑ i, w i * x ^ v i * f i) * (denB M rb Rb).eval x =
      (K⁻¹ * x ^ (-e)) * (numA K e M w v rb Ra Rb).eval x * pb := by
  simp only [numA, denB, eval_mul, eval_finsetSum, eval_prod, eval_pow, eval_X, eval_C, prod_mul_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_prod_erase univ (fun j => (Rb j).eval x) (mem_univ i),
    ← mul_prod_erase univ (fun j => (rb j).eval x) (mem_univ i)]
  have hz := hz3 x hx (v i) e M (hM i)
  have hz2 : x ^ (-e) * x ^ (v i + e + M).toNat = x ^ v i * x ^ M := by
    rw [← hz]
    rw [show x ^ (-e) * (x ^ e * x ^ v i * x ^ M) = (x ^ (-e) * x ^ e) * (x ^ v i * x ^ M) by ring,
      ← zpow_add₀ hx, neg_add_cancel, zpow_zero, one_mul]
  have hKK : K⁻¹ * K = 1 := inv_mul_cancel₀ hK
  set P' := ∏ j ∈ univ.erase i, (rb j).eval x
  set R' := ∏ j ∈ univ.erase i, (Rb j).eval x
  set T := w i * (Ra i).eval x * (rb i).eval x * P' * R' * pb
  linear_combination (pa * w i * x ^ v i * x ^ M * P' * R' * (Rb i).eval x) * hF i
    - (w i * x ^ v i * x ^ M * P' * R') * hFE i - T * hz2 - T * x ^ (-e) * x ^ (v i + e + M).toNat * hKK

end ArtinGaloisProofs.a5_x3
