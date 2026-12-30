import Gln.ForMathlib.Polynomial.Divisibility.Resultant

open IntermediateField MvPolynomial

theorem MvPolynomial.totalDegree_pderiv_lt {R σ : Type*} [CommSemiring R] {i : σ}
    {p : MvPolynomial σ R} (hp : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, degree_eq⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr hp)
    fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have degree_le := le_totalDegree (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [totalDegree, degree_eq]
  simpa [Finsupp.sum_add_index'] using degree_le

theorem MvPolynomial.exists_fin_forall_aeval_eq_zero {k τ ι : Type*} [Field k] [Finite τ]
    (p : ι → MvPolynomial τ k) (L : Type*) [CommRing L] [Algebra k L] : ∃ (n : ℕ) (j : Fin n → ι),
      ∀ x : τ → L, (∀ i, aeval x (p (j i)) = 0) → ∀ i, aeval x (p i) = 0 := by
  obtain ⟨s, subset, span_eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range p)).1
    (IsNoetherian.noetherian (Ideal.span (Set.range p)))
  choose j hj using fun i => subset (s.equivFin.symm i).2
  refine ⟨_, j, fun x zero i => ?_⟩
  have le : Ideal.span (s : Set (MvPolynomial τ k)) ≤ RingHom.ker (aeval x) :=
    Ideal.span_le.2 fun q hq => by simpa [hj] using zero (s.equivFin ⟨q, hq⟩)
  exact le (span_eq.le (Ideal.subset_span ⟨i, rfl⟩))

namespace MvPolynomial

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

theorem aeval_optionElim (P : MvPolynomial (Option σ) R) (x : S) (y : σ → S) :
    aeval (fun o ↦ o.elim x y) P = ((optionEquivLeft R σ P).map (aeval y).toRingHom).eval x := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP]

theorem optionEquivLeft_pderiv_none (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = (optionEquivLeft R σ P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P o hP => cases o <;> simp [hP, mul_comm]

end MvPolynomial

theorem isIntegral_adjoin_range_iff_isIntegralElem {R L ι : Type*} [CommRing R] [CommRing L]
    [Algebra R L] {t : ι → L} {a : L} : IsIntegral (Algebra.adjoin R (Set.range t)) a ↔
      (aeval t : MvPolynomial ι R →ₐ[R] L).toRingHom.IsIntegralElem a := by
  let j : MvPolynomial ι R →ₐ[R] L := aeval t
  let : Algebra (MvPolynomial ι R) L := j.toRingHom.toAlgebra
  let : Algebra (MvPolynomial ι R) j.range := j.rangeRestrict.toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial ι R) j.range L := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral (MvPolynomial ι R) j.range :=
    Algebra.isIntegral_of_surjective j.rangeRestrict_surjective
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨isIntegral_trans a, .tower_top⟩

namespace AlgebraicIndependent

variable {R A ι τ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing A]
  [IsDomain A] [Algebra R A]

omit [IsDomain A] in
theorem aeval_eq_zero_iff_dvd {x : ι → A} {e : Option τ ≃ ι}
    (hx : AlgebraicIndependent R (x ∘ e ∘ some))
    {Q : MvPolynomial ι R} (hQ : Irreducible Q) (root : aeval x Q = 0) (P : MvPolynomial ι R) :
    aeval x P = 0 ↔ Q ∣ P := by
  let φ := (renameEquiv R e.symm).trans (optionEquivLeft R τ)
  have value (P) : (φ P).eval₂ (aeval (x ∘ e ∘ some)).toRingHom (x (e none)) = aeval x P := by
    have x_eq : (·.elim (x (e none)) (x ∘ e ∘ some)) ∘ e.symm = x :=
      (e.comp_symm_eq ..).2 (by ext (_ | _) <;> rfl)
    rw [← Polynomial.eval_map, AlgEquiv.trans_apply, ← aeval_optionElim, renameEquiv_apply,
      aeval_rename, x_eq]
  rw [← value, (hQ.map φ).eval₂_eq_zero_iff_dvd hx ((value Q).trans root), map_dvd_iff]

theorem exists_prime_forall_aeval_eq_zero_iff_dvd {x : ι → A}
    (dependent : ¬ AlgebraicIndependent R x) (e : Option τ ≃ ι)
    (hx : AlgebraicIndependent R (x ∘ e ∘ some)) :
    ∃ Q : MvPolynomial ι R, Prime Q ∧ ∀ P, aeval x P = 0 ↔ Q ∣ P := by
  obtain ⟨Q, root, prime⟩ := (RingHom.ker_isPrime (aeval (R := R) x)).exists_mem_prime_of_ne_bot
    (mt algebraicIndependent_iff_ker_eq_bot.2 dependent)
  exact ⟨Q, prime, hx.aeval_eq_zero_iff_dvd prime.irreducible root⟩

omit [UniqueFactorizationMonoid R] [IsDomain A] in
theorem aeval_pderiv_ne_zero [CharZero R] {y : τ → A} (hy : AlgebraicIndependent R y) {θ : A}
    {Q : MvPolynomial (Option τ) R} (ne : Q ≠ 0)
    (ker : ∀ P, aeval (Option.elim · θ y) P = 0 ↔ Q ∣ P) :
    aeval (Option.elim · θ y) (pderiv none Q) ≠ 0 := fun multiple ↦ by
  have root := (ker Q).2 dvd_rfl
  let e := optionEquivLeft R τ
  have pos : 0 < (e Q).natDegree :=
    Polynomial.natDegree_pos_of_eval₂_root (by simpa) _
    (by rwa [aeval_optionElim, Polynomial.eval_map] at root) hy.eq_zero_of_aeval_eq_zero
  have dvd : e Q ∣ (e Q).derivative := by
    simpa [e, ← optionEquivLeft_pderiv_none, map_dvd_iff, ← ker]
  exact pos.ne' (Polynomial.derivative_eq_zero.1 (Polynomial.dvd_derivative_iff.1 dvd))

end AlgebraicIndependent

theorem Polynomial.irreducible_X_pow_sub_C_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {a : R} (squarefree : Squarefree a) (ha : ¬IsUnit a) {N : ℕ}
    (hN : 0 < N) : Irreducible (X ^ N - C a) := by
  obtain ⟨p, hp, p_dvd⟩ := WfDvdMonoid.exists_irreducible_factor ha squarefree.ne_zero
  have monic : (X ^ N - C a).Monic := monic_X_pow_sub_C a hN.ne'
  have degree_eq : (X ^ N - C a : Polynomial R).degree = N := degree_X_pow_sub_C hN a
  refine irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime hp.ne_zero).2 hp.prime) ?_ (fun n hn ↦ ?_) ?_ ?_ monic.isPrimitive
  · simpa [monic.leadingCoeff, Ideal.mem_span_singleton] using hp.not_dvd_one
  · have n_lt : n < N := mod_cast hn.trans_eq degree_eq
    simp [n_lt.ne, coeff_C, Ideal.mem_span_singleton, apply_ite, p_dvd]
  · rwa [degree_eq, Nat.cast_pos]
  · have simple : ¬p ^ 2 ∣ a := fun dvd ↦ hp.not_isUnit (squarefree p (by rwa [← sq]))
    simpa [hN.ne, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using simple
