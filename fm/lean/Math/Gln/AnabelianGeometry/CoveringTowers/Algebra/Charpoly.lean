import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Charpoly

open Matrix Polynomial

variable {R K n : Type*} [CommRing R] [Field K] [Fintype n] [DecidableEq n]

theorem derivative_det (M : Matrix n n R[X]) :
    derivative M.det = (M.adjugate * M.map derivative).trace := by
  have (i : n) : (M.adjugate * M.map derivative) i i = (M.updateCol i fun j => derivative (M j i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [Matrix.trace, diag_apply, this, det_apply', derivative_sum, derivative_intCast_mul,
    derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun σ _ => ?_)
  rw [← Finset.prod_erase_mul _ _ hi, updateCol_self]
  congr 2
  exact Finset.prod_congr rfl fun j hj => (updateCol_ne (Finset.ne_of_mem_erase hj)).symm

theorem newton (A : Matrix n n R) (k : ℕ) : (k + 1 : R) * A.charpolyRev.coeff (k + 1) =
    -∑ i ∈ Finset.range (k + 1), A.charpolyRev.coeff i * (A ^ (k - i + 1)).trace := by
  let M : Matrix n n R[X] := 1 - (X : R[X]) • A.map C
  let t (j : ℕ) : R[X] := (M.adjugate * (A ^ j).map C).trace
  have step (j : ℕ) : t j = X * t (j + 1) + A.charpolyRev * C (A ^ j).trace := by
    have : (M.adjugate * (M * (A ^ j).map C)).trace = A.charpolyRev * C (A ^ j).trace := by
      rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, trace_smul, AddMonoidHom.map_trace]
      rfl
    simp [← this, t, M, sub_mul, mul_sub, pow_succ', Matrix.map_mul]
  have hcoeff (j : ℕ) :
      (t j).coeff k = ∑ i ∈ Finset.range (k + 1), A.charpolyRev.coeff i * (A ^ (k - i + j)).trace := by
    induction k generalizing j with
    | zero => simp [step j]
    | succ k ih =>
      rw [step, coeff_add, coeff_X_mul, ih, coeff_mul_C, Finset.sum_range_succ _ (k + 1), Nat.sub_self,
        zero_add, add_left_inj]
      exact Finset.sum_congr rfl fun i hi => by congr 3; grind
  have hM : M.map derivative = -A.map C := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j <;> simp [M, h]
  have : derivative A.charpolyRev = -t 1 := (derivative_det M).trans (by simp [t, hM])
  rw [← hcoeff, ← coeff_neg, ← this, coeff_derivative, mul_comm]

theorem coeff_charpoly (A : Matrix n n R) (j : ℕ) :
    A.charpoly.coeff j = A.charpolyRev.coeff (revAt (Fintype.card n) j) := by
  nontriviality R
  rw [← reverse_charpoly, coeff_reverse, charpoly_natDegree_eq_dim, revAt_invol]

theorem coeff_charpolyRev_zero (A : Matrix n n R) : A.charpolyRev.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_charpolyRev]

theorem trace_pow_eq {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix n n R} {B : Matrix m m R}
    (h : A.charpoly = B.charpoly) (k : ℕ) : (A ^ k).trace = (B ^ k).trace := by
  nontriviality R
  induction k using Nat.case_strong_induction_on with
  | hz => simpa using congr((natDegree $h : R))
  | hi k ih =>
    have := newton A k
    rw [← reverse_charpoly, h, reverse_charpoly, newton, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_congr rfl fun i hi => by rw [← ih (k - (i + 1) + 1) (by grind)]] at this
    simpa [coeff_charpolyRev_zero] using this.symm

theorem trace_pow_eq_sum_roots [IsAlgClosed K] (A : Matrix n n K) (k : ℕ) :
    (A ^ k).trace = (A.charpoly.roots.map (· ^ k)).sum := by
  classical
  rw [trace_pow_eq (B := diagonal fun a : A.charpoly.roots => (a : K))]
  · rw [diagonal_pow, trace_diagonal, ← Multiset.map_univ]
    rfl
  · refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic A.charpoly_monic).trans ?_
    rw [charpoly_diagonal, ← Multiset.map_univ]
    rfl

theorem eq_of_trace_pow_eq [IsDomain R] [CharZero R] {A B : Matrix n n R}
    (h : ∀ k : ℕ, (A ^ k).trace = (B ^ k).trace) : A.charpoly = B.charpoly := by
  ext j
  rw [coeff_charpoly, coeff_charpoly]
  induction revAt (Fintype.card n) j using Nat.case_strong_induction_on with
  | hz => simp only [coeff_charpolyRev_zero]
  | hi k ih =>
    refine mul_left_cancel₀ (Nat.cast_add_one_ne_zero k) ?_
    rw [newton, newton, neg_inj]
    exact Finset.sum_congr rfl fun i hi => by rw [h, ih i (by grind)]

theorem coeff_mem_subfield [CharZero K] (F : Subfield K) {A : Matrix n n K}
    (h : ∀ k : ℕ, (A ^ k).trace ∈ F) (j : ℕ) : A.charpoly.coeff j ∈ F := by
  rw [coeff_charpoly]
  induction revAt (Fintype.card n) j using Nat.case_strong_induction_on with
  | hz => exact coeff_charpolyRev_zero A ▸ one_mem F
  | hi k ih =>
    rw [(eq_inv_mul_iff_mul_eq₀ (Nat.cast_add_one_ne_zero k)).2 (newton A k)]
    exact mul_mem (inv_mem (add_mem (natCast_mem F k) (one_mem F)))
      (neg_mem (sum_mem fun i hi => mul_mem (ih i (by grind)) (h _)))

theorem isIntegral_of_sum_pow [IsNoetherianRing R] [CharZero K] [Algebra R K] {s : Multiset K}
    (h : ∀ k : ℕ, (s.map (· ^ k)).sum ∈ Set.range (algebraMap R K)) {a : K} (ha : a ∈ s) :
    IsIntegral R a := by
  classical
  have key (P : K[X]) : ∃ N : Submodule R K, N.FG ∧ ∀ k : ℕ, (s.map fun b => P.eval b * b ^ k).sum ∈ N := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      obtain ⟨N, hN, hP⟩ := hP
      obtain ⟨N', hN', hQ⟩ := hQ
      exact ⟨N ⊔ N', hN.sup hN', fun k => by simpa [add_mul] using Submodule.add_mem_sup (hP k) (hQ k)⟩
    | monomial j c =>
      refine ⟨_, Submodule.fg_span_singleton c, fun k => Submodule.mem_span_singleton.2 ?_⟩
      exact (h (j + k)).imp fun r hr => by
        simp only [Algebra.smul_def, hr, eval_monomial, mul_assoc, ← pow_add, Multiset.sum_map_mul_left]
        exact mul_comm _ _
  obtain ⟨N, hN, hP⟩ := key (C (s.count a : K)⁻¹ * Lagrange.basis s.toFinset id a)
  refine IsIntegral.of_mem_of_fg (Algebra.adjoin R {a}) (hN.of_le ?_) a (Algebra.subset_adjoin rfl)
  rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure]
  rintro _ ⟨k, rfl⟩
  have h1 : eval a _ = 1 := Lagrange.eval_basis_self (Set.injOn_id _) (Multiset.mem_toFinset.2 ha)
  have := hP k
  rw [Multiset.sum_map_eq_nsmul_single a fun b hne hb => by
    have : eval b _ = 0 := Lagrange.eval_basis_of_ne (v := id) hne.symm (Multiset.mem_toFinset.2 hb)
    simp [this]] at this
  simpa [h1, ha] using this

theorem isIntegral_coeff [IsNoetherianRing R] [CharZero K] [Algebra R K] {A : Matrix n n K}
    (h : ∀ k : ℕ, (A ^ k).trace ∈ Set.range (algebraMap R K)) (j : ℕ) :
    IsIntegral R (A.charpoly.coeff j) := by
  let f := algebraMap K (AlgebraicClosure K)
  rw [← isIntegral_algebraMap_iff (B := AlgebraicClosure K), ← coeff_map, ← charpoly_map]
  refine isIntegral_coeff_of_factors _ ((charpoly_monic (A.map f)).leadingCoeff ▸ isIntegral_one)
    (IsAlgClosed.splits _) (fun a ha => ?_) j
  refine isIntegral_of_sum_pow (fun k => (h k).imp fun r hr => ?_)
    ((mem_roots (charpoly_monic _).ne_zero).2 ha)
  rw [← trace_pow_eq_sum_roots, IsScalarTower.algebraMap_apply R K, hr, AddMonoidHom.map_trace,
    Matrix.map_pow]

theorem exists_map_eq [IsNoetherianRing R] [IsIntegrallyClosed R] [CharZero R] {f : R →+* K}
    (hf : Function.Injective f) {A : Matrix n n K} (h : ∀ k : ℕ, (A ^ k).trace ∈ Set.range f) :
    ∃ P : R[X], P.Monic ∧ P.natDegree = Fintype.card n ∧ P.map f = A.charpoly := by
  have := hf.isDomain f
  have := charZero_of_injective_ringHom hf
  let := f.toAlgebra
  let g : FractionRing R →ₐ[R] K := IsFractionRing.liftAlgHom (g := Algebra.ofId R K) hf
  have : A.charpoly ∈ lifts f := (lifts_iff_coeff_lifts _).2 fun j => by
    obtain ⟨c, hc : g c = _⟩ := coeff_mem_subfield g.toRingHom.fieldRange (A := A)
      (fun k => (h k).elim fun r hr => ⟨_, (g.commutes r).trans hr⟩) j
    obtain ⟨r, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      ((isIntegral_algHom_iff g g.injective).1 (hc ▸ isIntegral_coeff (R := R) h j))
    exact ⟨r, (g.commutes r).symm.trans hc⟩
  obtain ⟨P, hP, hd, hm⟩ := lifts_and_natDegree_eq_and_monic this A.charpoly_monic
  exact ⟨P, hm, hd.trans A.charpoly_natDegree_eq_dim, hP⟩

end MainClauses.AnabelianReciprocity.Tower.Charpoly
