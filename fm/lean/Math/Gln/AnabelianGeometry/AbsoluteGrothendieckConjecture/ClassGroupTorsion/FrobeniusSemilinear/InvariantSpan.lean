import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements

namespace AbsoluteGrothendieck.ClassGroupPTorsion
open Polynomial
noncomputable section

theorem exists_finset_pow_prime_pow_eq_self (l : ℕ) [Fact l.Prime] {j : ℕ} (hj : 1 ≤ j) :
    ∃ R : Finset (Fb l), R.card = l ^ j ∧ ∀ c : Fb l, c ∈ R ↔ c ^ l ^ j = c := by
  classical
  have h1 : 1 < l := (Fact.out : l.Prime).one_lt
  have hj0 : j ≠ 0 := by omega
  have h0 := FiniteField.X_pow_card_pow_sub_X_ne_zero (Fb l) hj0 h1
  refine ⟨(X ^ l ^ j - X : (Fb l)[X]).roots.toFinset, ?_, fun c => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots (galois_poly_separable l _ (dvd_pow_self l hj0))),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
      FiniteField.X_pow_card_pow_sub_X_natDegree_eq (Fb l) hj0 h1]
  · rw [Multiset.mem_toFinset, mem_roots h0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]

variable {L F : Type} [Field L] [Field F] [Algebra L F] {Q : ℕ} {σ : F ≃+* F}

theorem semilinear_map_smul (hσ : ∀ c : L, σ (algebraMap L F c) = algebraMap L F (c ^ Q)) (c : L) (y : F) :
    σ (c • y) = c ^ Q • σ y := by
  rw [Algebra.smul_def, map_mul, hσ, Algebra.smul_def]

theorem ringEquiv_pow_succ_apply₃ (i : ℕ) (y : F) : (σ ^ (i + 1)) y = σ ((σ ^ i) y) := by
  rw [pow_succ']
  rfl

theorem semilinear_pow_map_smul (hσ : ∀ c : L, σ (algebraMap L F c) = algebraMap L F (c ^ Q)) (i : ℕ) (c : L) (y : F) :
    (σ ^ i) (c • y) = c ^ Q ^ i • (σ ^ i) y := by
  induction i with
  | zero => rw [pow_zero, pow_zero, pow_one]; rfl
  | succ i ih => rw [ringEquiv_pow_succ_apply₃, ringEquiv_pow_succ_apply₃, ih, semilinear_map_smul hσ, ← pow_mul, ← pow_succ]

theorem pow_apply_mem_of_stable₂ {W : Submodule L F} (hW : ∀ y ∈ W, σ y ∈ W) (i : ℕ) {y : F} (hy : y ∈ W) : (σ ^ i) y ∈ W := by
  induction i with
  | zero => exact hy
  | succ i ih => rw [ringEquiv_pow_succ_apply₃]; exact hW _ ih

theorem apply_sum_pow_apply_eq_self {s : ℕ} {z : F} (hz : (σ ^ s) z = z) :
    σ (∑ i ∈ Finset.range s, (σ ^ i) z) = ∑ i ∈ Finset.range s, (σ ^ i) z := by
  have h1 := Finset.sum_range_succ (fun i => (σ ^ i) z) s
  have h2 := Finset.sum_range_succ' (fun i => (σ ^ i) z) s
  have h3 : (σ ^ 0) z = z := rfl
  rw [h1, hz, h3] at h2
  rw [map_sum]
  simp only [← ringEquiv_pow_succ_apply₃]
  exact (add_right_cancel h2).symm

theorem coeff_zero_eq_zero_of_linearized_sum_eq_zero (hQ : 1 < Q) {s : ℕ} (hs : 1 ≤ s) (R : Finset L) (hR : R.card = Q ^ s) (a : ℕ → L)
    (h : ∀ c ∈ R, ∑ i ∈ Finset.range s, c ^ Q ^ i * a i = 0) : a 0 = 0 := by
  have hP : (∑ i ∈ Finset.range s, monomial (Q ^ i) (a i) : L[X]) = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ R (fun c hc => ?_) ?_
    · rw [eval_finset_sum, ← h c hc]
      exact Finset.sum_congr rfl fun i _ => by rw [eval_monomial, mul_comm]
    · rw [hR]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := Q ^ (s - 1)) fun i hi => ?_)
        (Nat.pow_lt_pow_right hQ (by omega))
      have := Finset.mem_range.1 hi
      exact (natDegree_monomial_le _).trans (Nat.pow_le_pow_right hQ.le (by omega))
  have h1 := congrArg (fun P : L[X] => P.coeff 1) hP
  simp only [finset_sum_coeff, coeff_monomial, coeff_zero] at h1
  rw [Finset.sum_eq_single 0 (fun i _ hi => if_neg (Nat.one_lt_pow hi hQ).ne')
    (fun h0 => absurd (Finset.mem_range.2 hs) h0), pow_zero, if_pos rfl] at h1
  exact h1

theorem span_invariant_eq_of_stable (hQ : 1 < Q) (hσ : ∀ c : L, σ (algebraMap L F c) = algebraMap L F (c ^ Q))
    (hR : ∀ s : ℕ, 1 ≤ s → ∃ R : Finset L, R.card = Q ^ s ∧ ∀ c ∈ R, c ^ Q ^ s = c)
    (hper : ∀ y : F, ∃ m : ℕ, 1 ≤ m ∧ (σ ^ m) y = y) {W : Submodule L F} (hW : ∀ y ∈ W, σ y ∈ W) :
    Submodule.span L {y : F | y ∈ W ∧ σ y = y} = W := by
  refine le_antisymm (Submodule.span_le.2 fun y hy => hy.1) fun y hy => ?_
  set U := Submodule.span L {y : F | y ∈ W ∧ σ y = y}
  obtain ⟨s, hs, hsy⟩ := hper y
  obtain ⟨R, hc, hfix⟩ := hR s hs
  refine (Submodule.Quotient.mk_eq_zero U).1 ((Module.forall_dual_apply_eq_zero_iff L _).1 fun ψ => ?_)
  refine coeff_zero_eq_zero_of_linearized_sum_eq_zero hQ hs R hc (fun i => ψ (U.mkQ ((σ ^ i) y))) fun c hcR => ?_
  have hm : ∑ i ∈ Finset.range s, (σ ^ i) (c • y) ∈ U := Submodule.subset_span
    ⟨W.sum_mem fun i _ => pow_apply_mem_of_stable₂ hW i (W.smul_mem c hy), apply_sum_pow_apply_eq_self (by rw [semilinear_pow_map_smul hσ, hfix c hcR, hsy])⟩
  have h1 : ψ (U.mkQ (∑ i ∈ Finset.range s, (σ ^ i) (c • y))) = 0 := by
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hm, map_zero]
  rw [map_sum, map_sum] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun i _ => by rw [semilinear_pow_map_smul hσ, map_smul, map_smul, smul_eq_mul]

end
end AbsoluteGrothendieck.ClassGroupPTorsion
