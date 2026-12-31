import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open Polynomial ComplexConjugate

theorem weil_functional_equation {q : ℕ} {P : ℤ[X]} (hP : IsWeilPolynomial q P) {x : ℚ}
    (hx : x ≠ 0) : x ^ P.natDegree * aeval (q / x) P = aeval (0 : ℚ) P * aeval x P := by
  have hs := IsAlgClosed.splits (P.map (algebraMap ℤ ℂ))
  have hprod (y : ℚ) : ((aeval y P : ℚ) : ℂ) = ((P.aroots ℂ).map ((y : ℂ) - ·)).prod := by
    rw [← hs.eval_eq_prod_roots_of_monic (hP.1.map _), eval_map_algebraMap]
    exact (aeval_algebraMap_apply ℂ y P).symm
  have hpow : (x : ℂ) ^ P.natDegree = ((P.aroots ℂ).map fun _ => (x : ℂ)).prod := by
    rw [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots,
      hP.1.natDegree_map]
  apply Rat.cast_injective (α := ℂ)
  rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, ← map_ratCast (starRingEnd ℂ) (aeval x P), hprod,
    hprod, hprod, hpow, map_multiset_prod, Multiset.map_map, ← Multiset.prod_map_mul,
    ← Multiset.prod_map_mul]
  refine congrArg _ (Multiset.map_congr rfl fun z hz => ?_)
  have hz : z * conj z = q := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hP.2 z hz, Real.sq_sqrt q.cast_nonneg,
      Complex.ofReal_natCast]
  have hx : (x : ℂ) ≠ 0 := Rat.cast_ne_zero.2 hx
  simp only [Function.comp_apply, map_sub, map_ratCast, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_zero, ← hz]
  field_simp
  ring

theorem weilReciprocal : WeilReciprocal := by
  intro k _ _ N q P M M' hq hP hM hMM'
  have hN : P.natDegree = N := by
    rw [← hP.1.natDegree_map (Int.castRingHom k), ← hM, M.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hdet (A : Matrix (Fin N) (Fin N) k) (y : k) : A.charpoly.eval y = (y • 1 - A).det := by
    rw [A.eval_charpoly, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have heval (y : ℚ) : ((aeval y P : ℚ) : k) = ((y : k) • 1 - M).det := by
    rw [← hdet, hM, ← algebraMap_int_eq, eval_map_algebraMap]
    exact (aeval_algebraMap_apply k y P).symm
  have h0 : (-M).det ≠ 0 := by
    refine left_ne_zero_of_mul (b := (-M').det) ?_
    rw [← Matrix.det_mul, neg_mul_neg, hMM']
    simp [hq]
  rw [← hM]
  refine eq_of_infinite_eval_eq _ _
    (((Set.finite_singleton (0 : ℚ)).infinite_compl.image Rat.cast_injective.injOn).mono ?_)
  rintro _ ⟨x, hx : x ≠ 0, rfl⟩
  have h := congrArg (Rat.cast (K := k)) (weil_functional_equation hP hx)
  simp only [Rat.cast_mul, Rat.cast_pow, heval, hN, Rat.cast_zero, zero_smul, zero_sub,
    Rat.cast_div, Rat.cast_natCast] at h
  have hmul : -M * ((x : k) • 1 - M') = (x : k) • ((q / x : k) • 1 - M) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ (Rat.cast_ne_zero.2 hx), neg_mul, mul_sub, hMM',
      mul_smul_comm, mul_one, neg_sub]
  refine mul_left_cancel₀ h0 ?_
  rw [hdet, hdet, ← h, ← Matrix.det_mul, hmul, Matrix.det_smul, Fintype.card_fin]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
