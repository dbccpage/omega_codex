import Mathlib

open Polynomial

namespace MumfordTateTateForms.LU

noncomputable def IntPolynomialLength (p : ℤ[X]) : ℕ := ∑ k ∈ p.support, (p.coeff k).natAbs

theorem self_le_two_pow_nat (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 0 < 2 ^ k := by positivity
    rw [pow_succ]; omega

theorem intPolynomialLength_eq_of_subset {p : ℤ[X]} {s : Finset ℕ} (h : p.support ⊆ s) :
    IntPolynomialLength p = ∑ k ∈ s, (p.coeff k).natAbs := by
  unfold IntPolynomialLength
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [Polynomial.notMem_support_iff.mp hk, Int.natAbs_zero]

theorem natAbs_coeff_le_intPolynomialLength (p : ℤ[X]) (k : ℕ) : (p.coeff k).natAbs ≤ IntPolynomialLength p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => (p.coeff k).natAbs) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.mp hk, Int.natAbs_zero]; exact Nat.zero_le _

theorem intPolynomialLength_add_le (p q : ℤ[X]) : IntPolynomialLength (p + q) ≤ IntPolynomialLength p + IntPolynomialLength q := by
  classical
  have h1 : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
  have h2 : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
  rw [intPolynomialLength_eq_of_subset Polynomial.support_add, intPolynomialLength_eq_of_subset h1, intPolynomialLength_eq_of_subset h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem intPolynomialLength_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    IntPolynomialLength (∑ i ∈ s, f i) ≤ ∑ i ∈ s, IntPolynomialLength (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [IntPolynomialLength]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (intPolynomialLength_add_le _ _).trans (Nat.add_le_add le_rfl ih)

theorem intPolynomialLength_C_mul_X_pow (a : ℤ) (k : ℕ) : IntPolynomialLength (C a * X ^ k) = a.natAbs := by
  rw [intPolynomialLength_eq_of_subset (Polynomial.support_C_mul_X_pow_subset k a), Finset.sum_singleton,
    Polynomial.coeff_C_mul_X_pow, if_pos rfl]

theorem intPolynomialLength_mul_le (p q : ℤ[X]) : IntPolynomialLength (p * q) ≤ IntPolynomialLength p * IntPolynomialLength q := by
  have hp := p.as_sum_support_C_mul_X_pow
  have hq := q.as_sum_support_C_mul_X_pow
  have e : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, C (p.coeff i * q.coeff j) * X ^ (i + j) := by
    conv_lhs => rw [hp, hq]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, pow_add]; ring
  rw [e]
  calc IntPolynomialLength (∑ i ∈ p.support, ∑ j ∈ q.support, C (p.coeff i * q.coeff j) * X ^ (i + j))
      ≤ ∑ i ∈ p.support, IntPolynomialLength (∑ j ∈ q.support, C (p.coeff i * q.coeff j) * X ^ (i + j)) :=
        intPolynomialLength_sum_le _ _
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, (p.coeff i).natAbs * (q.coeff j).natAbs := by
        refine Finset.sum_le_sum fun i _ => (intPolynomialLength_sum_le _ _).trans (le_of_eq ?_)
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [intPolynomialLength_C_mul_X_pow, Int.natAbs_mul]
    _ = IntPolynomialLength p * IntPolynomialLength q := by
        unfold IntPolynomialLength
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]

theorem intPolynomialLength_neg (p : ℤ[X]) : IntPolynomialLength (-p) = IntPolynomialLength p := by
  simp [IntPolynomialLength, Polynomial.support_neg, Polynomial.coeff_neg, Int.natAbs_neg]

theorem intPolynomialLength_units_smul (u : ℤˣ) (p : ℤ[X]) : IntPolynomialLength (u • p) = IntPolynomialLength p := by
  rcases Int.units_eq_one_or u with h | h <;> subst h
  · simp [Units.smul_def]
  · simp [Units.smul_def, intPolynomialLength_neg]

theorem intPolynomialLength_one : IntPolynomialLength 1 = 1 := by
  have h := intPolynomialLength_C_mul_X_pow 1 0
  simpa using h

theorem intPolynomialLength_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    IntPolynomialLength (∏ i ∈ s, f i) ≤ ∏ i ∈ s, IntPolynomialLength (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [intPolynomialLength_one]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (intPolynomialLength_mul_le _ _).trans (Nat.mul_le_mul le_rfl ih)

theorem intPolynomialLength_det_le {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J ℤ[X]) (L : ℕ)
    (h : ∀ i j, IntPolynomialLength (M i j) ≤ L) :
    IntPolynomialLength M.det ≤ (Fintype.card J).factorial * L ^ Fintype.card J := by
  rw [Matrix.det_apply]
  refine (intPolynomialLength_sum_le _ _).trans ?_
  calc ∑ σ : Equiv.Perm J, IntPolynomialLength (Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ _σ : Equiv.Perm J, L ^ Fintype.card J := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [intPolynomialLength_units_smul]
        refine (intPolynomialLength_prod_le _ _).trans ?_
        calc ∏ i, IntPolynomialLength (M (σ i) i) ≤ ∏ _i : J, L :=
              Finset.prod_le_prod fun i _ => h _ _
          _ = L ^ Fintype.card J := by rw [Finset.prod_const, Finset.card_univ]
    _ = (Fintype.card J).factorial * L ^ Fintype.card J := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

theorem natDegree_det_le_card_mul {J : Type*} [Fintype J] [DecidableEq J] (M : Matrix J J ℤ[X]) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ Fintype.card J * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def]
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le (s := Finset.univ) (f := fun i => M (σ i) i)).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : J, D := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card J * D := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem natDegree_and_length_sum_C_mul_X_pow_le {Z : Type*} [Fintype Z] (c : Z → ℤ) (i : Z → ℕ) (T : Z → ℤ[X]) (n D M t : ℕ)
    (hi : ∀ z, i z < n) (hc : ∀ z, |c z| ≤ 2 ^ t) (hD : ∀ z, (T z).natDegree ≤ D)
    (hM : ∀ z, IntPolynomialLength (T z) ≤ M) :
    (∑ z, C (c z) * X ^ (i z) * T z).natDegree ≤ n + D ∧
    IntPolynomialLength (∑ z, C (c z) * X ^ (i z) * T z) ≤ Fintype.card Z * (2 ^ t * M) := by
  constructor
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro z _
    refine Polynomial.natDegree_mul_le.trans ?_
    exact Nat.add_le_add ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hi z).le) (hD z)
  · refine (intPolynomialLength_sum_le _ _).trans ?_
    calc ∑ z, IntPolynomialLength (C (c z) * X ^ (i z) * T z) ≤ ∑ _z : Z, 2 ^ t * M := by
          refine Finset.sum_le_sum fun z _ => ?_
          refine (intPolynomialLength_mul_le _ _).trans ?_
          rw [intPolynomialLength_C_mul_X_pow]
          refine Nat.mul_le_mul ?_ (hM z)
          have h2 : ((c z).natAbs : ℤ) ≤ ((2 ^ t : ℕ) : ℤ) := by
            rw [Int.natCast_natAbs]; push_cast; exact hc z
          exact_mod_cast h2
      _ = Fintype.card Z * (2 ^ t * M) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem factorial_mul_pow_le_two_pow_bound (N D M n t C : ℕ) (hN : N ≤ C) (hB : N.factorial + N * (N + M) ≤ C)
    (hD : N * (D + 1) ≤ C) :
    N * (n + D) ≤ C * (n + 1) ∧
    N.factorial * (n * N * (2 ^ t * M)) ^ N ≤ 2 ^ (C * (n + t + 1)) := by
  constructor
  · have h0 : n + D ≤ (D + 1) * (n + 1) := by nlinarith
    calc N * (n + D) ≤ N * ((D + 1) * (n + 1)) := Nat.mul_le_mul le_rfl h0
      _ = N * (D + 1) * (n + 1) := by ring
      _ ≤ C * (n + 1) := Nat.mul_le_mul hD le_rfl
  · have a1 := self_le_two_pow_nat n
    have a2 := self_le_two_pow_nat N
    have a3 := self_le_two_pow_nat M
    have e1 : n * N * (2 ^ t * M) ≤ 2 ^ (n + N + t + M) := by
      calc n * N * (2 ^ t * M) ≤ 2 ^ n * 2 ^ N * (2 ^ t * 2 ^ M) := by gcongr
        _ = 2 ^ (n + N + t + M) := by rw [pow_add, pow_add, pow_add]; ring
    have e2 : (n * N * (2 ^ t * M)) ^ N ≤ 2 ^ ((n + N + t + M) * N) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left e1 N
    have e3 := self_le_two_pow_nat N.factorial
    have e5 : N.factorial + (n + N + t + M) * N ≤ C * (n + t + 1) := by
      have h6 : N * (n + t) ≤ C * (n + t) := Nat.mul_le_mul hN le_rfl
      calc N.factorial + (n + N + t + M) * N = N * (n + t) + (N.factorial + N * (N + M)) := by ring
        _ ≤ C * (n + t) + C := Nat.add_le_add h6 hB
        _ = C * (n + t + 1) := by ring
    calc N.factorial * (n * N * (2 ^ t * M)) ^ N ≤ 2 ^ N.factorial * 2 ^ ((n + N + t + M) * N) :=
          Nat.mul_le_mul e3 e2
      _ = 2 ^ (N.factorial + (n + N + t + M) * N) := by rw [pow_add]
      _ ≤ 2 ^ (C * (n + t + 1)) := Nat.pow_le_pow_right (by norm_num) e5

end MumfordTateTateForms.LU
