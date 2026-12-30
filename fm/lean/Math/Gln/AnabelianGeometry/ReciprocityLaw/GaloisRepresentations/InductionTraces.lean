import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.InductionTraces
open Matrix Polynomial

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

theorem exists_esymm_eq_aeval (k : Type) [Field k] [CharZero k] (j : ℕ) :
    ∃ F : MvPolynomial ℕ ℚ, ∀ s : Multiset k,
      s.esymm j = MvPolynomial.aeval (fun m => (s.map (· ^ m)).sum) F := by
  classical
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  rcases eq_or_ne j 0 with rfl | hj
  · exact ⟨1, fun s => by simp [Multiset.esymm]⟩
  choose! F hF using ih
  refine ⟨MvPolynomial.C (j : ℚ)⁻¹ * ((-1) ^ (j + 1) *
    ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j,
      (-1) ^ a.1 * F a.1 * MvPolynomial.X a.2), fun s => ?_⟩
  have h := congrArg (MvPolynomial.aeval fun x : s => (x : k)) (MvPolynomial.mul_esymm_eq_sum s ℚ j)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, Multiset.map_univ_coe, MvPolynomial.aeval_X] at h
  rw [map_mul, MvPolynomial.aeval_C, map_inv₀, map_natCast,
    eq_inv_mul_iff_mul_eq₀ (Nat.cast_ne_zero.2 hj), h]
  simp only [map_mul, map_pow, map_neg, map_one, map_sum, MvPolynomial.aeval_X]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [hF _ (Finset.mem_filter.1 ha).2, ← Multiset.map_univ s (· ^ a.2)]
  rfl

variable [IsAlgClosed k]

theorem card_roots_charpoly (A : Matrix n n k) : A.charpoly.roots.card = Fintype.card n := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim]

theorem det_aeval (A : Matrix n n k) (p : k[X]) :
    (aeval A p).det = (A.charpoly.roots.map fun x => p.eval x).prod := by
  have hp := IsAlgClosed.splits p
  induction hp using Submonoid.closure_induction with
  | one => simp
  | mul p q _ _ hp hq => simp [hp, hq]
  | mem p hp =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := hp
    · simp [Algebra.algebraMap_eq_smul_one, card_roots_charpoly]
    have h : aeval A (X + C a) = -(scalar n (-a) - A) := by
      rw [map_add, aeval_X, aeval_C, map_neg, neg_sub, sub_neg_eq_add]
      rfl
    have h' (x : k) : (X + C a).eval x = -1 * (-a - x) := by simp
    rw [h, det_neg, ← eval_charpoly,
      (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic A.charpoly_monic]
    simp only [h', Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      card_roots_charpoly]

theorem roots_charpoly_pow (A : Matrix n n k) (m : ℕ) :
    (A ^ m).charpoly.roots = A.charpoly.roots.map (· ^ m) := by
  rw [← roots_multiset_prod_X_sub_C (A.charpoly.roots.map (· ^ m))]
  refine congrArg _ (Polynomial.funext fun x => ?_)
  have h := det_aeval A (C x - X ^ m)
  rw [map_sub, map_pow, aeval_X, aeval_C] at h
  rw [eval_charpoly]
  exact h.trans (by simp [eval_multiset_prod])

theorem trace_pow (A : Matrix n n k) (m : ℕ) :
    (A ^ m).trace = (A.charpoly.roots.map (· ^ m)).sum := by
  rw [trace_eq_sum_roots_charpoly, roots_charpoly_pow]

theorem trace_pow_mem_range {R : Type} [Field R] (ψ : R →+* k) {A : Matrix n n k} {P : R[X]}
    [PerfectField R] (h : A.charpoly = P.map ψ) (m : ℕ) : (A ^ m).trace ∈ ψ.fieldRange := by
  let _ := ψ.toAlgebra
  let j : AlgebraicClosure R →ₐ[R] k := IsAlgClosed.lift
  let Q := P.map (algebraMap R (AlgebraicClosure R))
  have hQ (E : Type) [Field E] [Algebra R E] (i : AlgebraicClosure R →ₐ[R] E) :
      i (Q.roots.map (· ^ m)).sum = ((P.map (algebraMap R E)).roots.map (· ^ m)).sum := by
    rw [← i.comp_algebraMap, ← Polynomial.map_map, (IsAlgClosed.splits Q).roots_map]
    simp [map_multiset_sum]
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := R)
    (Q.roots.map (· ^ m)).sum).2 fun σ => hQ _ σ.toAlgHom
  refine ⟨x, ?_⟩
  rw [trace_pow, h]
  exact ((j.commutes x).symm.trans (congrArg j hx)).trans (hQ k j)

variable [CharZero k]

variable (k n) in
theorem exists_coeff_eq_aeval (i : ℕ) : ∃ F : MvPolynomial ℕ ℚ, ∀ A : Matrix n n k,
    A.charpoly.coeff i = MvPolynomial.aeval (fun m => (A ^ m).trace) F := by
  rcases lt_or_ge (Fintype.card n) i with h | h
  · exact ⟨0, fun A => by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by simpa)]⟩
  obtain ⟨F, hF⟩ := exists_esymm_eq_aeval k (Fintype.card n - i)
  refine ⟨(-1) ^ (Fintype.card n - i) * F, fun A => ?_⟩
  rw [coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (by simpa)]
  simp [A.charpoly_monic.leadingCoeff, hF, trace_pow]

theorem charpoly_eq_of_trace_pow {A B : Matrix n n k} (h : ∀ m : ℕ, (A ^ m).trace = (B ^ m).trace) :
    A.charpoly = B.charpoly := by
  ext i
  obtain ⟨F, hF⟩ := exists_coeff_eq_aeval k n i
  simp only [hF, h]

theorem coeff_charpoly_mem {E : Subfield k} {A : Matrix n n k} (h : ∀ m : ℕ, (A ^ m).trace ∈ E)
    (i : ℕ) : A.charpoly.coeff i ∈ E := by
  obtain ⟨F, hF⟩ := exists_coeff_eq_aeval k n i
  rw [hF]
  exact MvPolynomial.eval₂_mem (fun _ _ => by simp) h

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Galois.InductionTraces
