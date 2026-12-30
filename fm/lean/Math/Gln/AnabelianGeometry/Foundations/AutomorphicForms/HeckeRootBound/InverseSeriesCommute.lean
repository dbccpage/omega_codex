import Mathlib
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain

theorem den_mat {Om : Type} [Field Om] [IsAlgClosed Om] {ι : Type} [Fintype ι] [DecidableEq ι] (U R : ℕ → Matrix ι ι Om) (m : ℕ)
    (hU : ∀ j, m < j → U j = 0) (h : ∀ n, ∑ j ∈ Finset.range (n + 1), U j * R (n - j) = if n = 0 then 1 else 0) :
    ∃ (B : Multiset Om) (n₀ : ℕ), (∀ b ∈ B, b ≠ 0 ∧ (∑ j ∈ Finset.range (m + 1), b⁻¹ ^ j • U j).det = 0) ∧ ∀ n, n₀ ≤ n →
      ∑ i ∈ Finset.range (n + 1), ((B.map fun b => 1 - C b * X).prod).coeff i • R (n - i) = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix ι ι Om[X], ∀ a b, M a b = ∑ j ∈ Finset.range (m + 1), monomial j (U j a b) := ⟨Matrix.of _, fun _ _ => rfl⟩
  have hc : ∀ a b j, (M a b).coeff j = U j a b := by
    intro a b j
    simp only [hM, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h1
    · rfl
    · rw [hU j (by omega)]; rfl
  set φ : Om[X] →+* PowerSeries Om := Polynomial.coeToPowerSeries.ringHom with hφ
  obtain ⟨S, hS⟩ : ∃ S : Matrix ι ι (PowerSeries Om), ∀ a b, S a b = PowerSeries.mk fun n => R n a b := ⟨Matrix.of _, fun _ _ => rfl⟩
  have h1 : φ.mapMatrix M * S = 1 := by
    ext a b n
    have := congrFun (congrFun (h n) a) b
    rw [Matrix.sum_apply] at this
    simp only [Matrix.mul_apply, map_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, RingHom.mapMatrix_apply,
      Matrix.map_apply, hφ, hS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, hc, PowerSeries.coeff_mk] at this ⊢
    rw [Finset.sum_comm, this]
    by_cases hn : n = 0 <;> by_cases hab : a = b <;> simp [hn, hab, Matrix.one_apply, PowerSeries.coeff_one]
  have h2 : φ M.det • S = φ.mapMatrix M.adjugate := by
    have : φ.mapMatrix M.adjugate * (φ.mapMatrix M * S) = φ M.det • S := by
      rw [← Matrix.mul_assoc, ← map_mul, Matrix.adjugate_mul, Matrix.smul_eq_diagonal_mul S]
      congr 1
      ext1 a b
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    rw [← this, h1, Matrix.mul_one]
  have h0 : M.det.coeff 0 ≠ 0 := by
    have := congrArg (fun x => PowerSeries.constantCoeff (Matrix.det x)) h1
    simp only [Matrix.det_mul, ← RingHom.map_det, map_mul, Matrix.det_one, map_one] at this
    have h3 := left_ne_zero_of_mul_eq_one this
    simpa [hφ] using h3
  have hd : M.det ≠ 0 := fun e => h0 (by simp [e])
  have hr : ∀ t ∈ M.det.roots, t ≠ 0 := by
    intro t ht e
    have := (mem_roots hd).1 ht
    rw [e, IsRoot, ← coeff_zero_eq_eval_zero] at this
    exact h0 this
  obtain ⟨c, hcc⟩ : ∃ c : Om, ((M.det.roots.map (·⁻¹)).map fun b => 1 - C b * X).prod = C c * M.det := by
    have e1 := (IsAlgClosed.splits M.det).eq_prod_roots
    have e2 : ((M.det.roots.map (·⁻¹)).map fun b => 1 - C b * X).prod = C ((M.det.roots.map fun t => -t⁻¹).prod) * (M.det.roots.map fun t => X - C t).prod := by
      rw [map_multiset_prod, Multiset.map_map, Multiset.map_map, ← Multiset.prod_map_mul]
      congr 1
      refine Multiset.map_congr rfl fun t ht => ?_
      have : (C t⁻¹ * C t : Om[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ (hr t ht), C_1]
      simp only [Function.comp, C_neg]
      linear_combination -this
    refine ⟨(M.det.roots.map fun t => -t⁻¹).prod * M.det.leadingCoeff⁻¹, ?_⟩
    rw [e2]
    conv_rhs => rw [C_mul, mul_assoc]; arg 2; arg 2; rw [e1]
    rw [← mul_assoc (C _⁻¹), ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hd), C_1, one_mul]
  generalize M.adjugate = N at h2
  obtain ⟨n₀, hn₀⟩ := (Set.finite_range fun p : ι × ι => (N p.1 p.2).natDegree).bddAbove
  refine ⟨M.det.roots.map (·⁻¹), n₀ + 1, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hb
    refine ⟨inv_ne_zero (hr t ht), ?_⟩
    have := (mem_roots hd).1 ht
    rw [IsRoot, ← coe_evalRingHom, RingHom.map_det] at this
    rw [← this]
    congr 1
    ext a b
    simp [hM, Matrix.sum_apply, eval_finset_sum, mul_comm]
  · intro n hn
    ext a b
    have := congrArg (PowerSeries.coeff n) (congrFun (congrFun h2 a) b)
    have h4 : (N a b).coeff n = 0 := coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (hn₀ ⟨(a, b), rfl⟩) (Nat.lt_of_succ_le hn))
    simp only [Matrix.smul_apply, smul_eq_mul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, RingHom.mapMatrix_apply,
      Matrix.map_apply, hφ, hS, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe, PowerSeries.coeff_mk, h4] at this
    simp only [hcc, Matrix.sum_apply, coeff_C_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Matrix.zero_apply]
    rw [this, mul_zero]

theorem den_end {Om V : Type} [Field Om] [IsAlgClosed Om] [AddCommGroup V] [Module Om V] [Module.Finite Om V] (U R : ℕ → Module.End Om V) (m : ℕ)
    (hU : ∀ j, m < j → U j = 0) (h : ∀ n, ∑ j ∈ Finset.range (n + 1), U j * R (n - j) = if n = 0 then 1 else 0) :
    ∃ (B : Multiset Om) (n₀ : ℕ), (∀ b ∈ B, b ≠ 0 ∧ ∃ f, f ≠ 0 ∧ ∑ j ∈ Finset.range (m + 1), b⁻¹ ^ j • U j f = 0) ∧ ∀ n, n₀ ≤ n →
      ∑ i ∈ Finset.range (n + 1), ((B.map fun b => 1 - C b * X).prod).coeff i • R (n - i) = 0 := by
  let v := Module.finBasis Om V
  let e := LinearMap.toMatrixAlgEquiv v
  obtain ⟨B, n₀, h1, h2⟩ := den_mat (fun j => e (U j)) (fun j => e (R j)) m (fun j hj => by simp [hU j hj])
    (fun n => by simp only [← map_mul, ← map_sum, h]; split_ifs <;> simp)
  refine ⟨B, n₀, fun b hb => ⟨(h1 b hb).1, ?_⟩, fun n hn => e.injective ?_⟩
  · have h3 := (h1 b hb).2
    simp only [← map_smul, ← map_sum] at h3
    have h4 : LinearMap.det (∑ j ∈ Finset.range (m + 1), b⁻¹ ^ j • U j) = 0 := by
      rw [← LinearMap.det_toMatrix v]; exact h3
    obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h4).ne'
    exact ⟨f, hf0, by simpa [LinearMap.sum_apply] using hf⟩
  · simpa [map_sum] using h2 n hn

theorem comm_aux {E : Type} [Ring E] (U R : ℕ → E) (h : ∀ n, ∑ j ∈ Finset.range (n + 1), U j * R (n - j) = if n = 0 then 1 else 0)
    (h0 : R 0 * U 0 = 1) (x : E) (hx : ∀ j, Commute x (U j)) (n : ℕ) : Commute x (R n) := by
  have h00 : U 0 * R 0 = 1 := by simpa using h 0
  have hr : Commute x (R 0) := by
    calc x * R 0 = (R 0 * U 0) * x * R 0 := by rw [h0, one_mul]
      _ = R 0 * x * (U 0 * R 0) := by rw [mul_assoc (R 0), ← (hx 0).eq]; simp only [mul_assoc]
      _ = _ := by rw [h00, mul_one]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact hr
    have h1 := h (n + 1)
    rw [Finset.sum_range_succ', if_neg (by omega), Nat.sub_zero] at h1
    have h2 : R (n + 1) = -(R 0 * ∑ j ∈ Finset.range (n + 1), U (j + 1) * R (n + 1 - (j + 1))) := by
      rw [eq_neg_of_add_eq_zero_left h1, mul_neg, neg_neg, ← mul_assoc, h0, one_mul]
    rw [h2]
    exact (hr.mul_right (Commute.sum_right _ _ _ fun j _ => (hx _).mul_right (ih _ (by omega)))).neg_right

theorem comm_R {E : Type} [Ring E] (U R : ℕ → E) (h : ∀ n, ∑ j ∈ Finset.range (n + 1), U j * R (n - j) = if n = 0 then 1 else 0)
    (h0 : R 0 * U 0 = 1) (hU : ∀ i j, Commute (U i) (U j)) (n n' : ℕ) : Commute (R n) (R n') :=
  comm_aux U R h h0 _ (fun j => (comm_aux U R h h0 _ (hU j) n).symm) n'
end PadicSections.G.FunctionFieldLanglands.HeckeRootBoundMain
