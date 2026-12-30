import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section
open Classical

namespace PadicSections.G.ZarhinThetaJacobians
open PadicSections.G.ThetaVarieties

namespace NetExponentSums

def nu (a b n : ℕ) : (Fin 2 → ℤ) →₀ ℤ :=
  Finsupp.single ![1, 0] (a : ℤ) + Finsupp.single ![-1, 0] (b : ℤ) +
    Finsupp.single ![((n + 1 : ℕ) : ℤ), 0] (-1) + Finsupp.single ![0, 1] (-(a : ℤ)) +
    Finsupp.single ![0, -1] (-(b : ℤ)) + Finsupp.single ![0, ((n + 1 : ℕ) : ℤ)] 1

theorem nu_sum (a b n : ℕ) (g : (Fin 2 → ℤ) → ℤ) :
    (nu a b n).sum (fun v m => m * g v) =
      a * g ![1, 0] + b * g ![-1, 0] + (-1) * g ![((n + 1 : ℕ) : ℤ), 0] + (-(a : ℤ)) * g ![0, 1] +
        (-(b : ℤ)) * g ![0, -1] + 1 * g ![0, ((n + 1 : ℕ) : ℤ)] := by
  unfold nu
  repeat rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  simp only [Finsupp.sum_single_index, zero_mul]

theorem mono_zero (a b n : ℕ) (hab : (a : ℤ) + b = ((n + 1 : ℕ) : ℤ) ^ 2)
    (hab' : (a : ℤ) - b = ((n + 1 : ℕ) : ℤ)) (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 ≤ 2) :
    (a : ℤ) * (∏ i, (![1, 0] : Fin 2 → ℤ) i ^ d i) + b * (∏ i, (![-1, 0] : Fin 2 → ℤ) i ^ d i) +
      (-1) * (∏ i, (![((n + 1 : ℕ) : ℤ), 0] : Fin 2 → ℤ) i ^ d i) +
      (-(a : ℤ)) * (∏ i, (![0, 1] : Fin 2 → ℤ) i ^ d i) +
      (-(b : ℤ)) * (∏ i, (![0, -1] : Fin 2 → ℤ) i ^ d i) +
      1 * (∏ i, (![0, ((n + 1 : ℕ) : ℤ)] : Fin 2 → ℤ) i ^ d i) = 0 := by
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h0 : d 0 ≤ 2 := by omega
  have h1 : d 1 ≤ 2 := by omega
  interval_cases h : d 0 <;> interval_cases h' : d 1 <;> simp_all <;> linarith

theorem nu_K2 (a b n : ℕ) (hab : (a : ℤ) + b = ((n + 1 : ℕ) : ℤ) ^ 2)
    (hab' : (a : ℤ) - b = ((n + 1 : ℕ) : ℤ)) : K2 (nu a b n) := by
  intro q hq
  have e := nu_sum a b n (fun v => MvPolynomial.eval v q)
  rw [e]
  simp only [MvPolynomial.eval_eq', Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro d hd
  have hdeg := (MvPolynomial.le_totalDegree hd).trans hq
  have h2 : d 0 + d 1 ≤ 2 := by simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using hdeg
  have := mono_zero a b n hab hab' d h2
  linear_combination (q.coeff d) * this

end NetExponentSums

end PadicSections.G.ZarhinThetaJacobians
