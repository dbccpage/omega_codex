import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.DiscreteValuation

namespace PadicSections
namespace G

section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {τ : F}

theorem valuation_natCast_le_one₃ (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

theorem valuation_aeval_eq_pow_natTrailingDegree {k : Type*} [Field k] [Algebra k F] (hτ1 : v τ < 1) (hτ0 : τ ≠ 0)
    (hk : ∀ c : k, c ≠ 0 → v (algebraMap k F c) = 1) (Q : Polynomial k) (hQ : Q ≠ 0) :
    v (Polynomial.aeval τ Q) = v τ ^ Q.natTrailingDegree := by
  classical
  rw [Polynomial.aeval_eq_sum_range]
  have hm : Q.natTrailingDegree ∈ Finset.range (Q.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.natTrailingDegree_le_natDegree Q))
  have hlead : Q.coeff Q.natTrailingDegree ≠ 0 := by
    rw [← Polynomial.trailingCoeff]; exact mt Polynomial.trailingCoeff_eq_zero.1 hQ
  have hp0 := valuation_uniformizer_pos₂ v hτ0
  have hval : ∀ i, Q.coeff i ≠ 0 → v (Q.coeff i • τ ^ i) = v τ ^ i := by
    intro i hi; rw [Algebra.smul_def, map_mul, hk _ hi, one_mul, map_pow]
  rw [Valuation.map_sum_eq_of_lt v hm, hval _ hlead]
  intro i hi
  rw [hval _ hlead]
  have hi' : i ≠ Q.natTrailingDegree := by simpa using (Finset.mem_sdiff.1 hi).2
  by_cases hc : Q.coeff i = 0
  · rw [hc, zero_smul, map_zero]; exact pow_pos hp0 _
  · rw [hval _ hc]
    exact pow_lt_pow_right_of_lt_one₀ hp0 hτ1
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_ne_zero hc) (Ne.symm hi'))

theorem valuation_pBasis_term_le_uniformizer (hτ1 : v τ < 1) (hτ0 : τ ≠ 0) (hτ : ∀ a : F, v a < 1 → v a ≤ v τ)
    (p : ℕ) (hp : 0 < p) (b : Fin p → F)
    (hπ : v (∑ s, b s ^ p * τ ^ (s : ℕ)) = v τ) : ∀ s, v (b s ^ p * τ ^ (s : ℕ)) ≤ v τ := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun s => v (b s ^ p * τ ^ (s : ℕ)))
    ⟨⟨0, hp⟩, Finset.mem_univ _⟩
  by_cases hjl : v (b j ^ p * τ ^ (j : ℕ)) ≤ v τ
  · exact fun s => (hj s (Finset.mem_univ _)).trans hjl
  exfalso
  rw [not_le] at hjl
  have hne : v (b j ^ p * τ ^ (j : ℕ)) ≠ 0 := (lt_of_le_of_lt zero_le hjl).ne'
  have hlt : ∀ i ∈ (Finset.univ : Finset (Fin p)) \ {j},
      v (b i ^ p * τ ^ (i : ℕ)) < v (b j ^ p * τ ^ (j : ℕ)) := by
    intro i hi
    have hij : i ≠ j := by simpa using (Finset.mem_sdiff.1 hi).2
    refine lt_of_le_of_ne (hj i (Finset.mem_univ _)) fun heq => hne ?_
    have hij' : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hij' with h | h
    · rw [← heq]
      exact valuation_pBasis_term_eq_zero_of_eq v hτ1 hτ0 hτ p i j h (by omega) (b i) (b j) heq
    · exact valuation_pBasis_term_eq_zero_of_eq v hτ1 hτ0 hτ p j i h (by omega) (b j) (b i) heq.symm
  rw [Valuation.map_sum_eq_of_lt v (Finset.mem_univ j) hlt] at hπ
  exact absurd hπ hjl.ne'

end

end G
end PadicSections
