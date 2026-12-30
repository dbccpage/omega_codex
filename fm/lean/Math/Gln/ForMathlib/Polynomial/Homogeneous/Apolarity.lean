import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open Polynomial Finset

variable {K : Type*} [Field K] {H : ℕ}

theorem exists_apolarForm [Infinite K] (unit : ∀ i ≤ H, (H.choose i : K) ≠ 0) :
    ∃ A : K[X] →ₗ[K] K[X] →ₗ[K] K, ∀ P : K[X], P.natDegree ≤ H → ∀ x, ∀ e ≤ H,
      H.choose e * A P ((X + C x) ^ e) = (taylor x P).coeff (H - e) := by
  let A := ∑ e ∈ range (H + 1), (H.choose e : K)⁻¹ • (lcoeff K (H - e)).smulRight (lcoeff K e)
  refine ⟨A, fun P degree x e le => ?_⟩
  have value (a) : A P ((X + C a) ^ H) = P.eval a := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le degree), ← sum_range_reflect]
    simp only [A, LinearMap.sum_apply]
    exact sum_congr rfl fun i hi => by
      simp [coeff_X_add_C_pow]
      field_simp [unit i (mem_range_succ_iff.1 hi)]
  have expansion : taylor x P =
      ∑ i ∈ range (H + 1), monomial (H - i) (H.choose i * A P ((X + C x) ^ i)) := by
    refine Polynomial.funext fun a => ?_
    calc _ = A P ((X + C x + C a) ^ H) := by
          rw [taylor_eval, ← value, add_comm a, map_add C, add_assoc]
      _ = A P (∑ i ∈ range (H + 1), (H.choose i * a ^ (H - i)) • (X + C x) ^ i) := by
          simp [add_pow _ (C a), ← C_mul', mul_comm, mul_assoc]
      _ = _ := by simp [eval_finsetSum, mul_right_comm]
  rw [expansion, finsetSum_coeff, sum_eq_single_of_mem e (by simpa) (by grind [coeff_monomial]),
    coeff_monomial_same]

variable (K H) in
theorem exists_truncatedTaylor (r : ℕ) : ∃ Q : K[X] →ₗ[K] K[X], ∀ x (c : ℕ),
    (taylor x (Q ((X + C x) ^ c))).support ⊆ Icc (c - r) (c + r) ∧
      X ^ (r + 1) ∣ (X + 1) ^ H * C x ^ c - Q ((X + C x) ^ c) := by
  let cut := ∑ j ∈ range (r + 1), (X : K[X]) ^ j • lcoeff K[X] j
  let Q := cut.restrictScalars K ∘ₗ .mulLeft K ((X + 1) ^ H) ∘ₗ (aeval (X - C X)).toLinearMap
  refine ⟨Q, fun x c => ?_⟩
  let F : K[X][X] := (X + 1) ^ H * (X + C (C x - X)) ^ c
  have value : Q ((X + C x) ^ c) = ∑ j ∈ range (r + 1), F.coeff j * X ^ j := by
    simp [Q, cut, F, sub_add_eq_add_sub, add_sub_assoc, mul_comm]
  constructor
  ·
    have terms : taylor x (Q ((X + C x) ^ c)) = ∑ j ∈ range (r + 1), ∑ i ∈ antidiagonal j,
        (-X) ^ (c - i.2) * ((X + C x) ^ j * C (c.choose i.2 * H.choose i.1 : K)) := by
      simp only [value, F, coeff_mul, coeff_X_add_one_pow, coeff_X_add_C_pow, sum_mul]
      simp [taylor_apply, mul_comm, mul_assoc, mul_left_comm]
    have order : X ^ (c - r) ∣ taylor x (Q ((X + C x) ^ c)) :=
      terms ▸ dvd_sum fun j _ => dvd_sum fun i hi =>
        .mul_right (pow_dvd_pow_of_dvd_of_le (by simp) (by grind [mem_antidiagonal.1 hi])) _
    have degree : (taylor x (Q ((X + C x) ^ c))).natDegree ≤ c + r :=
      terms ▸ natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_sum_le_of_forall_le _ _ fun i _ => by
          compute_degree
          grind
    exact fun i hi => mem_Icc.2 ⟨not_lt.1 (mt (X_pow_dvd_iff.1 order i) (mem_support_iff.1 hi)),
      (le_natDegree_of_mem_supp i hi).trans degree⟩
  ·
    have all : (X + 1) ^ H * C x ^ c = F.eval X := by simp [F]
    rw [all, eval_eq_sum_range' (n := r + 1 + F.natDegree) (by lia), sum_range_add, value,
      add_sub_cancel_left]
    exact dvd_sum fun i _ => .mul_left (pow_dvd_pow _ le_self_add) _

noncomputable def Finsupp.moment (c e : ℕ) : (K × K →₀ K) →ₗ[K] K[X] :=
  linearCombination K fun a => (X + C a.1) ^ c * (X + C a.2) ^ e

theorem exists_moment_eq_zero_pow [Infinite K] (unit : ∀ i ≤ H, (H.choose i : K) ≠ 0) (r : ℕ) :
    ∃ ν : K × K →₀ K, ∀ c e : ℕ, c + r ≤ H → e ≤ H →
      (ν.moment c e ≠ 0 → H ≤ c + e + r ∧ c + e ≤ H + r) ∧
        (H ≤ e + r → (ν.moment c e).coeff 0 = 0 ^ c) := by
  classical
  obtain ⟨A, apolar⟩ := exists_apolarForm unit
  choose Q near congruent using exists_truncatedTaylor K H r
  let a := Infinite.natEmbedding K
  let ℓ := Lagrange.basis (range (H + 1)) a
  have interpolation (x : K) {i} (le : i ≤ H) :
      (X + C x) ^ i = ∑ s ∈ range (H + 1), (x + a s) ^ i • ℓ s := by
    have degree : ((X + C x) ^ i).degree < ↑(#(range (H + 1))) := by
      simpa using mod_cast Nat.lt_succ_of_le le
    simpa [C_mul', add_comm, -map_add, -map_pow] using
      Lagrange.eq_interpolate a.injective.injOn degree
  let ν := ∑ t ∈ range (H + 1), ∑ s ∈ range (H + 1), Finsupp.single (a s, a t) (A (Q (ℓ s)) (ℓ t))
  refine ⟨ν, fun c e hc he => ?_⟩
  have value (x) :
      H.choose e * (ν.moment c e).eval x = (taylor x (Q ((X + C x) ^ c))).coeff (H - e) := by
    have degree : (Q ((X + C x) ^ c)).natDegree ≤ H := by
      rw [← natDegree_taylor _ x]
      exact natDegree_le_iff_coeff_eq_zero.2 fun i lt => notMem_support_iff.1 (by grind [near x c])
    rw [← apolar _ degree x e he, interpolation x he, interpolation x (le_self_add.trans hc)]
    simp [ν, Finsupp.moment, eval_finsetSum, mul_sum, mul_comm, mul_assoc]
  refine ⟨fun ne => ?_, fun le => mul_left_cancel₀ (unit e he) ?_⟩
  ·
    obtain ⟨x, ne⟩ : ∃ x, (ν.moment c e).eval x ≠ 0 := by simpa using mt Polynomial.funext ne
    have mem : H - e ∈ Icc (c - r) (c + r) :=
      near x c (mem_support_iff.2 (value x ▸ mul_ne_zero (unit e he) ne))
    grind
  ·
    calc _ = (Q ((X + C 0) ^ c)).coeff (H - e) := by
          rw [coeff_zero_eq_eval_zero, value, taylor_zero]
      _ = ((X + 1) ^ H * C (0 ^ c : K)).coeff (H - e) := by
          rw [eq_comm, ← sub_eq_zero, ← coeff_sub, C_pow]
          exact X_pow_dvd_iff.1 (congruent 0 c) _ (by lia)
      _ = H.choose e * 0 ^ c := by rw [coeff_mul_C, coeff_X_add_one_pow, Nat.choose_symm he]
