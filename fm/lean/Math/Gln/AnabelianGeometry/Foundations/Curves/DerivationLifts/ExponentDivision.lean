import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.ChainRule

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

open MvPolynomial in
theorem dvd_exponent_of_pderiv_eq_zero {K : Type} [Field K] (p : ℕ) [CharP K p] (P : MvPolynomial (Fin 2) K)
    (hj : ∀ j, pderiv j P = 0) : ∀ m ∈ P.support, ∀ j, p ∣ m j := by
  intro m hm j
  by_cases h0 : m j = 0
  · rw [h0]; exact dvd_zero p
  have hle : Finsupp.single j 1 ≤ m := by
    rw [Finsupp.single_le_iff]; omega
  have hc := CompatibilityTheory.MvPolynomial.coeff_pderiv (i := j) P (m - Finsupp.single j 1)
  rw [hj j, CompatibilityTheory.MvPolynomial.coeff_zero, tsub_add_cancel_of_le hle] at hc
  have hmj : ((((m - Finsupp.single j 1 : Fin 2 →₀ ℕ) j : ℕ)) : K) + 1 = ((m j : ℕ) : K) := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    have h1 : m j - 1 + 1 = m j := by omega
    exact_mod_cast congrArg (fun x : ℕ => (x : K)) h1
  rw [hmj] at hc
  have hne : coeff m P ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm
  have : (m j : K) = 0 := by
    rcases mul_eq_zero.mp hc.symm with h | h
    · exact absurd h hne
    · exact h
  exact (CharP.cast_eq_zero_iff K p _).mp this

def ExponentDivPrime (p : ℕ) (m : Fin 2 →₀ ℕ) : Fin 2 →₀ ℕ := Finsupp.mapRange (fun k => k / p) (Nat.zero_div p) m

theorem exponentDivPrime_apply (p : ℕ) (m : Fin 2 →₀ ℕ) (j : Fin 2) : ExponentDivPrime p m j = m j / p := by
  simp [ExponentDivPrime]

theorem exponentDivPrime_inj (p : ℕ) (m m' : Fin 2 →₀ ℕ) (h : ∀ j, p ∣ m j) (h' : ∀ j, p ∣ m' j)
    (he : ExponentDivPrime p m = ExponentDivPrime p m') : m = m' := by
  ext j
  have := congrArg (fun x => x j) he
  simp only [exponentDivPrime_apply] at this
  rw [← Nat.div_mul_cancel (h j), ← Nat.div_mul_cancel (h' j), this]

theorem exponentDivPrime_deg (p : ℕ) (m : Fin 2 →₀ ℕ) (h : ∀ j, p ∣ m j) :
    (ExponentDivPrime p m).sum (fun _ e => e) * p = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exponentDivPrime_apply, Nat.div_mul_cancel (h j)]

theorem exponentDivPrime_prod {F : Type} [Field F] (p : ℕ) (v : Fin 2 → F) (m : Fin 2 →₀ ℕ)
    (h : ∀ j, p ∣ m j) :
    ((ExponentDivPrime p m).prod (fun j k => v j ^ k)) ^ p = m.prod (fun j k => v j ^ k) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [exponentDivPrime_apply, ← pow_mul, Nat.div_mul_cancel (h j)]

end PadicSections.G.Mv
