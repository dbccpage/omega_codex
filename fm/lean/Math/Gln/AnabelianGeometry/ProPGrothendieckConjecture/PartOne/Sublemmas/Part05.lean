import Mathlib

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L.K
open IntermediateField Polynomial Module
theorem c1_aut {F F' : Type} [Field F] [Field F'] [Algebra F F'] {q : ℕ} (hq : q.Prime) {y : F'} {f ζ ξ : F} (pw : y ^ q = algebraMap F F' f) (gen : Algebra.adjoin F {y} = ⊤)
    (deg : finrank F F' = q) (hζ : IsPrimitiveRoot ζ q) (hξ : ξ ^ q = 1) : ∃ σ : F' ≃ₐ[F] F', σ y = algebraMap F F' ξ * y := by
  have : FiniteDimensional F F' := Module.finite_of_finrank_pos (deg ▸ hq.pos)
  have top : F⟮y⟯ = ⊤ := adjoin_eq_top_of_algebra F _ gen
  have sp : IsSplittingField F F' (X ^ (finrank F F') - C f) :=
    isSplittingField_X_pow_sub_C_of_root_adjoin_eq_top ⟨ζ, (mem_primitiveRoots (deg ▸ hq.pos)).2 (deg.symm ▸ hζ)⟩ (deg.symm ▸ pw) top
  have : Normal F F' := Normal.of_isSplittingField (X ^ (finrank F F') - C f)
  have int : IsIntegral F y := IsIntegral.of_finite F y
  have mp : minpoly F y = X ^ q - C f := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic int) (monic_X_pow_sub_C f hq.ne_zero) (minpoly.dvd F y (by simp [pw])) ?_).symm
    rw [natDegree_X_pow_sub_C, ← adjoin.finrank int, top, finrank_top', deg]
  exact minpoly.exists_algEquiv_of_root' int.isAlgebraic (by rw [mp, map_sub, map_pow, aeval_X, aeval_C, mul_pow, pw, ← map_pow, hξ, map_one, one_mul, sub_self])
theorem c1_np {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {q : ℕ} (hq : q.Prime) {y : L} {φ : K} (pw : y ^ q = algebraMap K L φ) (np : ∀ η : K, η ^ q ≠ φ) :
    q ≤ finrank K L ∧ (finrank K L = q → Algebra.adjoin K {y} = ⊤) := by
  have int : IsIntegral K y := IsIntegral.of_finite K y
  have mp : minpoly K y = X ^ q - C φ := (minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hq np) (by simp [pw]) (monic_X_pow_sub_C φ hq.ne_zero)).symm
  have dg : finrank K K⟮y⟯ = q := by rw [adjoin.finrank int, mp, natDegree_X_pow_sub_C]
  refine ⟨by rw [← natDegree_X_pow_sub_C (n := q) (r := φ), ← mp]; exact minpoly.natDegree_le y, fun e => ?_⟩
  have top : K⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top (by rw [dg, finrank_top', e])
  rw [← adjoin_simple_toSubalgebra_of_isAlgebraic int.isAlgebraic, top, top_toSubalgebra]
theorem c1_one {K L : Type} [Field K] [Field L] [Algebra K L] (e : finrank K L = 1) : Algebra.adjoin K {(1 : L)} = ⊤ := by
  rw [Algebra.adjoin_singleton_one]; exact Subalgebra.bot_eq_top_iff_finrank_eq_one.2 e
theorem c1_mu {O κ : Type} [CommRing O] [IsDomain O] [CommRing κ] (r : O →+* κ) {q : ℕ} (hq : (q : κ) ≠ 0) {μ : O} (p : μ ^ q = 1) (n : μ ≠ 1) : r μ ≠ 1 := fun c => hq (by
  have g : ∑ i ∈ Finset.range q, μ ^ i = 0 := (mul_eq_zero.1 ((mul_geom_sum μ q).trans (sub_eq_zero.2 p))).resolve_left (sub_ne_zero.2 n)
  have := congrArg r g
  simpa [map_sum, map_pow, c] using this)
theorem exists_valuation_sub_rootOfUnity_lt_one {A : Type} [Field A] (V : ValuationSubring A) {ζ z : A} {q : ℕ} (hq : 0 < q) (hζ : IsPrimitiveRoot ζ q) (h : V.valuation (z ^ q - 1) < 1) : ∃ m < q, V.valuation (z - ζ ^ m) < 1 := by
  have e := congrArg (Polynomial.eval z) (X_pow_sub_one_eq_prod hq hζ)
  rw [eval_prod] at e
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_C] at e
  by_contra c
  push Not at c
  rw [e, map_prod] at h
  refine absurd h (not_lt.2 (Finset.prod_induction _ (fun a => 1 ≤ a) (fun _ _ u v => (one_mul _).symm.le.trans (mul_le_mul' u v)) le_rfl fun x m => ?_))
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨i, lt, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hq 1).1 m)
  exact c i lt
end ProPGrothendieck.PlaceModelReduction.L.K
