import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.LogarithmicDerivative
set_option autoImplicit false
open Complex Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Places}

theorem coef_real (n : ℕ) (x : ℝ) :
    Complex.log (n : ℂ) * (n : ℂ) ^ (-(x : ℂ)) = ((Real.log n * (n : ℝ) ^ (-x) : ℝ) : ℂ) := by
  have h1 : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  have h2 : (n : ℂ) ^ (-(x : ℂ)) = (((n : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n)]; push_cast; rfl
  rw [h1, h2, Complex.ofReal_mul]

theorem coef_nonneg (n : ℕ) (hn : 0 < n) (x : ℝ) : 0 ≤ Real.log n * (n : ℝ) ^ (-x) := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonneg (Real.log_nonneg this) (by positivity)

theorem quad_re {m : ℕ} (c : Fin m → ℝ) (v : Fin m → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ (∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) * (v i * conj (v j) * (r : ℂ))).re := by
  have h : ∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) * (v i * conj (v j) * (r : ℂ)) =
      (∑ i, (c i : ℂ) * v i) * conj (∑ j, (c j : ℂ) * v j) * (r : ℂ) := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    ring
  rw [h, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Complex.normSq_nonneg _) hr

theorem gram_pos {m : ℕ} (a : Fin m → B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p)
    (ha : ∀ i, ∀ y > (0 : ℝ), Summable fun p => ‖sh (a i) y p‖ ^ 2) (x : ℝ) (hx : 0 < x) (c : Fin m → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * (-(logDeriv (fun w => D (sh (a i) w) (st (a j))) x)).re := by
  have hs : ∀ i j, HasSum (fun p => a i p * conj (a j p) * (Complex.log (nm p) * (nm p : ℂ) ^ (-(x : ℂ))))
      (-(logDeriv (fun w => D (sh (a i) w) (st (a j))) x)) := by
    intro i j
    have := (logDeriv_D (a i) (a j) hq (ha i) (ha j) x (by simpa using hx)).neg
    simpa using this
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) => hasSum_sum fun j (_ : j ∈ Finset.univ) =>
    (hs i j).mul_left (((c i * c j : ℝ) : ℂ))
  have hre := hsum.mapL Complex.reCLM
  have heq : ∑ i, ∑ j, c i * c j * (-(logDeriv (fun w => D (sh (a i) w) (st (a j))) x)).re =
      Complex.reCLM (∑ i, ∑ j, ((c i * c j : ℝ) : ℂ) * -(logDeriv (fun w => D (sh (a i) w) (st (a j))) x)) := by
    rw [Complex.reCLM_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_ofReal_mul]
  rw [heq]
  refine hre.nonneg fun p => ?_
  rw [Complex.reCLM_apply, coef_real]
  exact quad_re c (fun i => a i p) _ (coef_nonneg _ (hq p) x)
end ArtinGaloisProofs.a4e
