import Mathlib
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineAIntBasic_pow {k : Type} [Field k] [IsAlgClosed k] {r s : ℕ} (Q : Fin s → MvPolynomial (Fin r) k)
    (hQ0 : ∀ t : Fin r → k, (∀ j, eval t (Q j) = 0) → t = 0) :
    ∃ N : ℕ, ∀ i, (X i : MvPolynomial (Fin r) k) ^ N ∈ Ideal.span (Set.range Q) := by
  set I := Ideal.span (Set.range Q)
  have hrad : ∀ i, (X i : MvPolynomial (Fin r) k) ∈ I.radical := by
    intro i
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
    intro t ht
    rw [mem_zeroLocus_iff] at ht
    have h0 : t = 0 := hQ0 t (fun j => ht _ (Ideal.subset_span ⟨j, rfl⟩))
    subst h0
    simp
  choose n hn using hrad
  refine ⟨Finset.univ.sup n, fun i => ?_⟩
  have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' hle, pow_add]
  exact I.mul_mem_right _ (hn i)

theorem GrdNineAIntBasic_big {k : Type} [Field k] {r : ℕ} (I : Ideal (MvPolynomial (Fin r) k)) (N : ℕ)
    (hN : ∀ i, (X i : MvPolynomial (Fin r) k) ^ N ∈ I) (g : MvPolynomial (Fin r) k) (d : ℕ)
    (hg : g.IsHomogeneous d) (hd : r * N + 1 ≤ d) : g ∈ I := by
  rw [g.as_sum]
  refine I.sum_mem (fun m hm => ?_)
  have hdeg : ∑ i, m i = d := by
    have := hg (CompatibilityTheory.MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  obtain ⟨i, hi⟩ : ∃ i, N ≤ m i := by
    by_contra hc
    simp only [not_exists, not_le] at hc
    have : ∑ i, m i ≤ ∑ _i : Fin r, N := Finset.sum_le_sum (fun i _ => (hc i).le)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  have hsplit : monomial m (coeff m g) = X i ^ N * monomial (m - Finsupp.single i N) (coeff m g) := by
    have hm' : Finsupp.single i N + (m - Finsupp.single i N) = m := by
      ext j
      rw [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hj : j = i
      · subst hj; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]; omega
    rw [X_pow_eq_monomial, monomial_mul, one_mul, hm']
  rw [hsplit]
  exact I.mul_mem_right _ (hN i)

theorem homogeneousComponent_mul_isHomogeneous {k : Type} [Field k] {r : ℕ} (h φ : MvPolynomial (Fin r) k) (e d : ℕ)
    (hφ : φ.IsHomogeneous e) :
    homogeneousComponent d (h * φ) = if e ≤ d then homogeneousComponent (d - e) h * φ else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent (φ := h)]
  rw [Finset.sum_mul, map_sum]
  have hterm : ∀ i, homogeneousComponent d (homogeneousComponent i h * φ) =
      if d = i + e then homogeneousComponent i h * φ else 0 := fun i =>
    homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i h).mul hφ)
  simp only [hterm]
  split_ifs with hed
  · rw [Finset.sum_eq_single (d - e)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hn
      rw [Finset.mem_range, not_lt] at hn
      rw [if_pos (by omega), homogeneousComponent_eq_zero _ _ (by omega), zero_mul]
  · refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

end G
end PadicSections
