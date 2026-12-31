import Mathlib

namespace PadicSections
namespace G

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

noncomputable def PolynomialTail (p : R[X]) (x : S) (k : ℕ) : S :=
  ∑ i ∈ Finset.range k, p.coeff (p.natDegree - k + 1 + i) • x ^ (i + 1)

theorem polynomialTail_succ (p : R[X]) (x : S) (k : ℕ) (hk : k + 1 ≤ p.natDegree) :
    PolynomialTail p x (k + 1) = (algebraMap R S (p.coeff (p.natDegree - k)) + PolynomialTail p x k) * x := by
  unfold PolynomialTail
  rw [Finset.sum_range_succ', add_mul, Finset.sum_mul, add_comm]
  congr 1
  · simp only [Algebra.smul_def, zero_add, pow_one]
    congr 3
    omega
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [smul_mul_assoc, ← pow_succ]
    congr 2
    omega

theorem aeval_eq_pow_mul_polynomialTail_add_sum (p : R[X]) (x : S) :
    ∀ k, k ≤ p.natDegree → aeval x p = x ^ (p.natDegree - k) * PolynomialTail p x k +
      ∑ i ∈ Finset.range (p.natDegree - k + 1), p.coeff i • x ^ i := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [PolynomialTail, Polynomial.aeval_eq_sum_range]
  | succ k ih =>
    intro hk
    rw [ih (by omega), polynomialTail_succ p x k hk]
    obtain ⟨m, hm⟩ : ∃ m, p.natDegree - k = m + 1 := ⟨p.natDegree - k - 1, by omega⟩
    have hm2 : p.natDegree - (k + 1) = m := by omega
    rw [hm, hm2, Finset.sum_range_succ, Algebra.smul_def, ← hm]
    rw [show p.natDegree - k = m + 1 from hm, pow_succ]
    ring

theorem isIntegral_polynomialTail (p : R[X]) (x : S) (hx : aeval x p = 0) :
    ∀ k, k ≤ p.natDegree → IsIntegral R (PolynomialTail p x k) := by
  intro k
  induction k with
  | zero => intro _; simp [PolynomialTail, isIntegral_zero]
  | succ k ih =>
    intro hk
    have hYk := ih (by omega)
    set A := Algebra.adjoin R {PolynomialTail p x k}
    haveI : Algebra.IsIntegral R A :=
      Algebra.IsIntegral.adjoin (fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hYk)
    set c : S := algebraMap R S (p.coeff (p.natDegree - k)) + PolynomialTail p x k
    have hcA : c ∈ A := Subalgebra.add_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Set.mem_singleton _))
    rw [polynomialTail_succ p x k hk]
    change IsIntegral R (c * x)
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul]; exact isIntegral_zero
    set m := p.natDegree - k with hmdef
    let lo : A[X] := ∑ i ∈ Finset.range m, C (algebraMap R A (p.coeff i)) * X ^ i
    let q : A[X] := lo + C ⟨c, hcA⟩ * X ^ m
    have hlo : lo.degree < (C (⟨c, hcA⟩ : A) * X ^ m).degree := by
      have hne : (⟨c, hcA⟩ : A) ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
      rw [Polynomial.degree_C_mul_X_pow m hne, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      simp only [lo, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [if_neg]
      have := Finset.mem_range.1 hi
      omega
    have hlead : q.leadingCoeff = ⟨c, hcA⟩ := by
      simp only [q]
      rw [Polynomial.leadingCoeff_add_of_degree_lt hlo, Polynomial.leadingCoeff_C_mul_X_pow]
    have hq : aeval x q = 0 := by
      have hs := aeval_eq_pow_mul_polynomialTail_add_sum p x k (by omega)
      rw [hx, ← hmdef, Finset.sum_range_succ] at hs
      have e1 : aeval x q = ∑ i ∈ Finset.range m, p.coeff i • x ^ i + c * x ^ m := by
        simp only [q, lo, map_add, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
        simp only [← IsScalarTower.algebraMap_apply R A S, Algebra.smul_def]
        rfl
      rw [e1, hs]
      simp only [c, Algebra.smul_def]
      ring
    have h1 := isIntegral_leadingCoeff_smul q x hq
    rw [hlead] at h1
    have h2 : IsIntegral R ((⟨c, hcA⟩ : A) • x) := isIntegral_trans _ h1
    rwa [Algebra.smul_def] at h2

end G
end PadicSections
