import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.AffineCurveAndLocalFields.AffineCurve.PrincipalMultiples

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Polynomial
variable {p : ℕ} [Fact p.Prime]
theorem two_nsmul_point_class_eq_zero (x : QuadraticArtinSchreierPoint p) (s : x.1.1 = 0) : (2 : ℕ) • ((Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) = 0 := by
  have := charP_coordinateRing (p := p)
  let ι := algebraMap (PrimeFieldAlgClosure p) (Rb p)
  have x2 : x.1.2 ^ p = x.1.2 := by
    have := x.2
    rw [s] at this
    simpa [sub_eq_zero] using this
  obtain ⟨g0, d⟩ := poleOrder_aeval (X - C x.1.2) (X_sub_C_ne_zero _)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  refine a2_eq g0 (Finsupp.single_nonneg.2 (by norm_num)) ?_ (by rw [d, Finsupp.degree_single, natDegree_X_sub_C])
  let u : Rb p := (a1_Y - ι x.1.2) ^ (p - 1) - 1
  have q : (a1_Y - ι x.1.2) * u = a1_S ^ 2 := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).one_le, sub_pow_char, ← map_pow, x2, a1_r]; ring
  have h : a2_ev x u ≠ 0 := by
    simp only [u, ι, map_sub (a2_ev x), map_pow (a2_ev x), AlgHom.commutes, evalAtPoint_second_coordinate, map_one]
    simp [Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt]
  have co : IsCoprime (Ideal.span {u}) (a0_m x) :=
    Ideal.isCoprime_iff_sup_eq.2 (Ideal.eq_top_of_isUnit_mem _ (sub_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton_self u)) (Ideal.mem_sup_right (a1_c x u))) (by
      rw [sub_sub_cancel]; exact h.isUnit.map ι))
  obtain ⟨i, hi, j, hj, ij⟩ := Ideal.isCoprime_iff_exists.1 (co.pow_right (n := 2))
  obtain ⟨i, rfl⟩ := Ideal.mem_span_singleton'.1 hi
  rw [divisorIdeal_single, map_sub, aeval_X, aeval_C, ← mul_one (_ - _ : Rb p), ← ij, mul_add, mul_left_comm, q]
  exact add_mem (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (a2_m.2 ((evalAtPoint_first_coordinate x).trans s)) 2)) (Ideal.mul_mem_left _ _ hj)
theorem frobenius_pow_four_point_class (p2 : p ≠ 2) (n : ℕ) (x : QuadraticArtinSchreierPoint p) : ∃ y : QuadraticArtinSchreierPoint p, y.1 = (x.1.1 ^ p ^ (4 * n), x.1.2 ^ p ^ (4 * n)) ∧ ((Finsupp.single y 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) = p ^ (2 * n) • ((Finsupp.single x 1 : QuadraticArtinSchreierPoint p →₀ ℤ) : DivisorClassGroup₂ p) := by
  by_cases s : x.1.1 = 0
  · have x2 : x.1.2 ^ p = x.1.2 := by
      have := x.2
      rw [s] at this
      simpa [sub_eq_zero] using this
    have fx (i : ℕ) : x.1.2 ^ p ^ i = x.1.2 := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ, pow_mul, ih, x2]
    obtain ⟨m, hm⟩ := ((Fact.out : p.Prime).odd_of_ne_two p2).pow (n := 2 * n)
    refine ⟨x, Prod.ext (by rw [s, zero_pow (pow_ne_zero _ (NeZero.ne p))]) (fx _).symm, ?_⟩
    rw [hm, add_smul, mul_comm 2 m, mul_smul, two_nsmul_point_class_eq_zero x s, smul_zero, zero_add, one_smul]
  · exact exists_frobenius_iterate_class_eq_pow_smul p2 n x s
end ProPGrothendieck.CurvesOverTowers
