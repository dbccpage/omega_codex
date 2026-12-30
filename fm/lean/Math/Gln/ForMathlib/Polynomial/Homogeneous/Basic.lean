import Gln.ForMathlib.Compatibility02.Lemmas
later_mathlib

namespace MvPolynomial

variable {σ τ ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}

theorem IsWeightedHomogeneous.isHomogeneous_aeval (hP : P.IsWeightedHomogeneous w d)
    {g : σ → MvPolynomial τ A} (hg : ∀ i, (g i).IsHomogeneous (w i)) :
    (aeval g P).IsHomogeneous d := by
  rw [aeval_def, eval₂_eq]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, algebraMap_apply]
  exact (IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow (hg i) (m i)).C_mul _

theorem IsHomogeneous.induction_on_mul_X {motive : ℕ → MvPolynomial σ R → Prop}
    {n : ℕ} {f : MvPolynomial σ R} (hf : f.IsHomogeneous n)
    (zero : ∀ n, motive n 0) (const : ∀ r, motive 0 (C r))
    (add : ∀ n f g, motive n f → motive n g → motive n (f + g))
    (mul_X : ∀ n f i, f.IsHomogeneous n → motive n f → motive (n + 1) (f * X i)) :
    motive n f := by
  have monomial_case (m : σ →₀ ℕ) (r : R) : motive (m.weight 1) (monomial m r) := by
    classical
    obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective m
    induction s using Multiset.induction with
    | empty => simpa using const r
    | cons i s ih =>
      rw [← Multiset.singleton_add, add_comm, map_add, Multiset.toFinsupp_singleton]
      simpa [monomial_add_single, Finsupp.weight_single] using
        mul_X _ _ i (isWeightedHomogeneous_monomial 1 _ r rfl) ih
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact zero n
  | add f g _ _ hf hg => exact add n f g hf hg
  | monomial m r hm => exact hm ▸ monomial_case m r

theorem finrank_homogeneousSubmodule (K : Type*) [Field K] (n e : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K e) = (e + n).choose n := by
  let exponents := (Finset.univ : Finset (Fin (n + 1))).finsuppAntidiag e
  have eq : homogeneousSubmodule (Fin (n + 1)) K e = restrictSupport K exponents := by
    ext P
    rw [mem_restrictSupport_iff, mem_homogeneousSubmodule]
    simp [exponents, IsHomogeneous, IsWeightedHomogeneous, Set.subset_def, Finsupp.weight_apply,
      Finsupp.sum_fintype]
  have card : exponents.card = (e + n).choose e := by
    simp [exponents, Finset.card_finsuppAntidiag_nat_eq_choose, add_right_comm n 1, add_comm e]
  rw [eq, Module.finrank_eq_card_basis (basisRestrictSupport K _), ← Nat.choose_symm_add, ← card]
  simp

theorem IsWeightedHomogeneous.aeval_pow_mul (hP : P.IsWeightedHomogeneous w d) (t : A) (y : σ → A) :
    aeval (fun i ↦ t ^ w i * y i) P = t ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_pow,
    ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem IsHomogeneous.aeval_smul_eq_pow_mul (hP : P.IsHomogeneous d) (t : A) (x : σ → A) :
    MvPolynomial.aeval (t • x) P = t ^ d * MvPolynomial.aeval x P := by
  simpa [Pi.smul_def] using IsWeightedHomogeneous.aeval_pow_mul hP t x

theorem IsHomogeneous.aeval_div {K : Type*} [Field K] [Algebra R K] (hP : P.IsHomogeneous d)
    (x : σ → K) (t : K) :
    MvPolynomial.aeval (fun i => x i / t) P = MvPolynomial.aeval x P / t ^ d := by
  simpa only [Pi.smul_def, smul_eq_mul, inv_pow, div_eq_inv_mul] using
    hP.aeval_smul_eq_pow_mul t⁻¹ x

theorem IsWeightedHomogeneous.aeval_monomial_eq (hP : P.IsWeightedHomogeneous w d) (x : σ → A) :
    aeval (fun i => Polynomial.monomial (w i) (x i)) P = Polynomial.monomial d (aeval x P) := by
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm (Polynomial.C _), hP.aeval_pow_mul]
  exact congrArg _ (aeval_algebraMap_apply (Polynomial A) x P)

theorem coeff_aeval_monomial (w : σ → ℕ) (x : σ → A) (P : MvPolynomial σ R) (e : ℕ) :
    (aeval (fun i => Polynomial.monomial (w i) (x i)) P).coeff e =
      aeval x (weightedHomogeneousComponent w e P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have form := isWeightedHomogeneous_monomial w m a rfl
    rw [form.aeval_monomial_eq, Polynomial.coeff_monomial, weightedHomogeneousComponent_of_mem form]
    split_ifs <;> first | rfl | omega | simp
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]

theorem coeff_aeval_C_mul_X_eq_homogeneousComponent (x : σ → A) (P : MvPolynomial σ R) (e : ℕ) :
    (aeval (fun i ↦ Polynomial.C (x i) * Polynomial.X) P).coeff e =
      aeval x (homogeneousComponent e P) := by
  simpa only [Polynomial.C_mul_X_eq_monomial] using! coeff_aeval_monomial 1 x P e

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [Algebra R K] {x : σ → K}

theorem aeval_weightedHomogeneousComponent_eq_coeff {q : Polynomial K} {T : Set K}
    (infinite : T.Infinite) (eq : ∀ t ∈ T, aeval (fun i => t ^ w i * x i) P = q.eval t) (e : ℕ) :
    aeval x (weightedHomogeneousComponent w e P) = q.coeff e := by
  have onOrbit : aeval (fun i => Polynomial.monomial (w i) (x i)) P = q := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ <| infinite.mono fun t ht ↦ ?_
    simpa [mul_comm (x _), eq t ht] using comp_aeval_apply
      (f := fun i => Polynomial.monomial (w i) (x i)) ((Polynomial.aeval t).restrictScalars R) P
  rw [← coeff_aeval_monomial, onOrbit]

theorem eval_homogeneousComponent_eq_zero_of_smul [Infinite K] {f : MvPolynomial σ K} {y : σ → K}
    (vanish : ∀ t : K, t ≠ 0 → eval (t • y) f = 0) (e : ℕ) :
    eval y (homogeneousComponent e f) = 0 :=
  aeval_weightedHomogeneousComponent_eq_coeff (w := 1) (q := 0)
    (Set.finite_singleton 0).infinite_compl (by simpa using! vanish) e

end Domain

theorem IsHomogeneous.homogeneousComponent_mul {g : MvPolynomial σ R} {e : ℕ}
    (hg : g.IsHomogeneous e) (c : MvPolynomial σ R) (n : ℕ) :
    homogeneousComponent n (c * g) =
      (if e ≤ n then homogeneousComponent (n - e) c else 0) * g := by
  let := gradedAlgebra (σ := σ) (R := R)
  simp only [← decomposition.decompose'_apply, ite_mul, zero_mul]
  exact DirectSum.coe_decompose_mul_of_right_mem (homogeneousSubmodule σ R) n hg

section Determinant

variable {S : Type*} [CommRing S] [DecidableEq ι] {m : ι → ℕ} {N : Matrix ι ι (MvPolynomial σ S)}

theorem isHomogeneous_det_of_rows (hN : ∀ i j, (N i j).IsHomogeneous (m i)) :
    N.det.IsHomogeneous (∑ i, m i) := by
  rw [Matrix.det_apply]
  refine IsHomogeneous.sum _ _ _ fun π _ => ?_
  rw [← Equiv.sum_comp π m]
  exact Submodule.smul_of_tower_mem (homogeneousSubmodule σ S _) _
    (IsHomogeneous.prod _ _ _ fun j _ => hN (π j) j)

end Determinant

end MvPolynomial
