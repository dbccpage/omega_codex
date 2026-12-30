import Mathlib

namespace PadicSections
namespace G

open MvPolynomial

theorem GrdNineADropBasic_eval_smul {R : Type} [CommRing R] {r : ℕ} (φ : MvPolynomial (Fin r) R) (n : ℕ) (h : φ.IsHomogeneous n) (a : R) (x : Fin r → R) :
    eval (a • x) φ = a ^ n * eval x φ := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hdeg : ∑ i, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem GrdNineADropBasic_eval_aeval {R σ τ : Type} [CommRing R] (Q : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (t : τ → R) :
    eval t (aeval Q p) = eval (fun j => eval t (Q j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

theorem GrdNineADropBasic_res_algClosed {K : Type} [Field K] [IsAlgClosed K] (O : ValuationSubring K) : IsAlgClosed (IsLocalRing.ResidueField O) := by
  refine IsAlgClosed.of_exists_root _ (fun p hmon hirr => ?_)
  obtain ⟨q, hq, hqdeg, hqmon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    (Polynomial.map_surjective (IsLocalRing.residue O) IsLocalRing.residue_surjective p) hmon
  have hdeg : (q.map (algebraMap O K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (FaithfulSMul.algebraMap_injective O K), hqdeg]
    exact (Polynomial.degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
  have hint : IsIntegral O x := ⟨q, hqmon, by rwa [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hx⟩
  have hxO : x ∈ O := by
    obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
    rw [← hy]; exact y.2
  refine ⟨IsLocalRing.residue O ⟨x, hxO⟩, ?_⟩
  have h2 : Polynomial.eval₂ (algebraMap O K) x q = 0 := by
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx
  have h3 : Polynomial.eval (⟨x, hxO⟩ : O) q = 0 := by
    apply FaithfulSMul.algebraMap_injective O K
    rw [map_zero, ← h2, ← Polynomial.eval₂_at_apply]
    rfl
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, h3, map_zero]

end G
end PadicSections
