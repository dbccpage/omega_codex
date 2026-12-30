import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.NormDegree

noncomputable section

namespace PadicSections
namespace G

open HE Polynomial

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (Cl K) p]

theorem exists_common_frobenius_period_coeff (P : Polynomial (ClosureConstantsSubfield (K := K) p)) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ i, ∀ k : ℕ, ((P.coeff i : Cl K)) ^ (p ^ (N * k)) = (P.coeff i : Cl K) := by
  classical
  have hc : ∀ i, ∃ n, 1 ≤ n ∧ ((P.coeff i : Cl K)) ^ (p ^ n) = (P.coeff i : Cl K) :=
    fun i => (P.coeff i).2
  choose n hn1 hn using hc
  refine ⟨∏ i ∈ P.support, n i, ?_, fun i k => ?_⟩
  · exact Nat.one_le_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => by have := hn1 i; omega)
  · by_cases hi : i ∈ P.support
    · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem n hi
      rw [hm, mul_assoc]
      exact pow_pow_mul_eq_self_of_pow_pow_eq_self (hn i) _
    · rw [Polynomial.notMem_support_iff.1 hi]
      simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

theorem transcendental_of_not_mem_kSet {s0 : Cl K} (hk : s0 ∉ kSet (K := K) p) :
    Transcendental (ClosureConstantsSubfield (K := K) p) s0 := by
  classical
  have : ExpChar (Cl K) p := ExpChar.prime Fact.out
  rintro ⟨P, hP0, hPs⟩
  obtain ⟨N, hN1, hN⟩ := exists_common_frobenius_period_coeff p P
  set P' := P.map (algebraMap (ClosureConstantsSubfield (K := K) p) (Cl K))
  have hP'0 : P' ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap (ClosureConstantsSubfield (K := K) p) (Cl K)).injective).2 hP0
  have hroot0 : P'.eval s0 = 0 := by rw [Polynomial.eval_map_algebraMap]; exact hPs
  have hroot : ∀ j : ℕ, P'.eval (s0 ^ (p ^ (N * j))) = 0 := by
    intro j
    let φ := iterateFrobenius (Cl K) p (N * j)
    have hfix : P'.map φ = P' := by
      ext i
      simp only [P', Polynomial.coeff_map, iterateFrobenius_def, φ]
      exact hN i j
    have h1 : P'.eval (φ s0) = φ (P'.eval s0) := by
      conv_lhs => rw [← hfix]
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    simp only [φ, iterateFrobenius_def, hroot0] at h1
    rwa [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h1
  have hmem : ∀ j : ℕ, s0 ^ (p ^ (N * j)) ∈ (P'.roots.toFinset : Set (Cl K)) := fun j => by
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hP'0).2 (hroot j)
  obtain ⟨a, b, hab, he⟩ :=
    Set.Finite.exists_lt_map_eq_of_forall_mem hmem (P'.roots.toFinset.finite_toSet)
  apply hk
  refine ⟨N * (b - a), Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega)), ?_⟩
  apply iterateFrobenius_inj (Cl K) p (N * a)
  simp only [iterateFrobenius_def]
  rw [← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hab.le]
  exact he.symm

end G
end PadicSections

end
