import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Liouville

set_option autoImplicit false

open Filter MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Approximate

variable {p : ℕ} [Fact p.Prime] {σ : Type} {t : σ → ℂ_[p]} {y z : ℂ_[p]} {m s ρ : ℕ}
  {P : MvPolynomial (Option σ) ℤ}

theorem exists_root_near {W : ℕ} (h : IsFree t m ρ) (h0 : P ≠ 0) (hP : SizeLE m P)
    (hz : ‖evalAt t z P‖ < ((p : ℝ) ^ (ρ + W * m))⁻¹) :
    ∃ y, evalAt t y P = 0 ∧ ‖y - z‖ ≤ ((p : ℝ) ^ W)⁻¹ := by
  contrapose! hz
  have key : ∀ S : Multiset ℂ_[p], (∀ y ∈ S, evalAt t y P = 0) →
      ((p : ℝ) ^ (W * S.card))⁻¹ ≤ ‖(S.map (z - ·)).prod‖ := fun S hS => by
    induction S using Multiset.induction_on with
    | empty => simp
    | cons y S ih =>
      rw [Multiset.forall_mem_cons] at hS
      rw [Multiset.card_cons, mul_add_one, pow_add, mul_inv_rev, Multiset.map_cons,
        Multiset.prod_cons, norm_mul, norm_sub_rev]
      exact mul_le_mul (hz y hS.1).le (ih hS.2) inv_prime_pow_pos.le (norm_nonneg _)
  rw [← eval_specialize, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul, pow_add, mul_inv]
  refine mul_le_mul (le_norm_coeff_specialize h hP
    (Polynomial.leadingCoeff_ne_zero.2 (specialize_ne_zero h h0 hP))) (le_trans ?_ (key _
      fun y hy => eval_specialize.symm.trans (Polynomial.isRoot_of_mem_roots hy)))
    inv_prime_pow_pos.le (norm_nonneg _)
  exact inv_prime_pow_le
    (Nat.mul_le_mul_left W ((Polynomial.card_roots' _).trans (natDegree_specialize_le hP)))

theorem exists_iterate_pderiv (h0 : specialize t P ≠ 0) (hP : SizeLE m P)
    (hy : evalAt t y P = 0) : ∃ k < m,
      evalAt t y ((pderiv none)^[k] P) = 0 ∧ evalAt t y ((pderiv none)^[k + 1] P) ≠ 0 := by
  classical
  by_contra! h
  have hm : m < (specialize t P).rootMultiplicity y := by
    refine (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative h0).2 fun k hk => ?_
    rw [← Function.Semiconj.iterate_right (f := specialize t) (specialize_pderiv t) k P,
      Polynomial.IsRoot, eval_specialize]
    induction k with
    | zero => exact hy
    | succ k ih => exact h k hk (ih (by omega))
  rw [← Polynomial.count_roots] at hm
  exact hm.not_ge ((Multiset.count_le_card _ _).trans
    ((Polynomial.card_roots' _).trans (natDegree_specialize_le hP)))

variable [Fintype σ]

theorem liouville_cube {Q : MvPolynomial (Option σ) ℤ} (ht : ∀ i, ‖t i‖ ≤ 1)
    (h : IsFree t (m ^ 7) ρ) (hm : 4 * Fintype.card σ + 12 ≤ m) (h0 : P ≠ 0)
    (hP : SizeLE (m ^ 3) P) (hQ : SizeLE (m ^ 3) Q) (hPy : evalAt t y P = 0)
    (hQy : evalAt t y Q ≠ 0) : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖evalAt t y Q‖ :=
  liouville ht h (Nat.one_le_pow _ _ (by omega))
    ((Nat.mul_le_mul_right _ hm).trans (le_of_eq (by ring))) h0 hP hQ hPy hQy

theorem exists_simple_root {E : ℕ} (ht : ∀ i, ‖t i‖ ≤ 1) (h : IsFree t (m ^ 7) ρ)
    (hm : 4 * Fintype.card σ + 12 ≤ m) (hρ : ρ ≤ m ^ E)
    (hz : ¬IsFree (fun o : Option σ => o.elim z t) m (m ^ (E + 2))) :
    ∃ y Q, ‖y - z‖ ≤ ((p : ℝ) ^ m ^ E)⁻¹ ∧ SizeLE (m ^ 3) Q ∧ evalAt t y Q = 0 ∧
      ((p : ℝ) ^ ρ)⁻¹ ≤ ‖evalAt t y (pderiv none Q)‖ := by
  simp only [IsFree, not_forall, not_le] at hz
  obtain ⟨P, h0, hP, hz⟩ := hz
  have hm2 : 1 + m ≤ m ^ 2 := by nlinarith [show 2 ≤ m by omega]
  have h' : IsFree t m ρ := isFree_mono h (Nat.le_self_pow (by norm_num) m) le_rfl
  obtain ⟨y, hy, hyz⟩ := exists_root_near (W := m ^ E) h' h0 hP (hz.trans_le (inv_prime_pow_le
    (by rw [pow_add]; nlinarith [Nat.mul_le_mul_left (m ^ E) hm2])))
  obtain ⟨k, hk, hroot, hsimple⟩ := exists_iterate_pderiv (specialize_ne_zero h' h0 hP) hP hy
  have hsize : ∀ l ≤ m, SizeLE (m ^ 3) ((pderiv none)^[l] P) := fun l hl =>
    sizeLE_mono (sizeLE_iterate_pderiv hP none l)
      (by nlinarith [Nat.mul_le_mul_left m hm2, Nat.mul_le_mul_left m hl])
  refine ⟨y, _, hyz, hsize k hk.le, hroot, ?_⟩
  rw [← Function.iterate_succ_apply' (pderiv none)]
  exact liouville_cube ht h hm h0 (hsize 0 m.zero_le) (hsize _ hk) hy hsimple

omit [Fintype σ] in
theorem isFree_of_isEmpty [IsEmpty σ] (t : σ → ℂ_[p]) (s : ℕ) : IsFree t s s := by
  intro P h0 hP
  obtain ⟨c, rfl⟩ := C_surjective σ P
  have hc : |c| ≤ 2 ^ s := by simpa only [coeff_zero_C] using hP.2 0
  rw [aeval_C, eq_intCast, ← map_intCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
  by_contra! h
  rw [← zpow_natCast, ← zpow_neg, Padic.norm_lt_pow_iff_norm_le_pow_sub_one,
    show -(s : ℤ) - 1 = -(s + 1 : ℕ) by omega, Padic.norm_int_le_pow_iff_dvd] at h
  have hle : p ^ (s + 1) ≤ 2 ^ s := by
    exact_mod_cast (Int.le_of_dvd (abs_pos.2 (ne_zero_of_map h0)) ((dvd_abs _ _).2 h)).trans hc
  exact hle.not_gt ((Nat.pow_lt_pow_succ one_lt_two).trans_le
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _))

theorem frequently_isFree [IsEmpty σ] (t : σ → ℂ_[p]) (hz : ‖z‖ ≤ 1) (htr : Transcendental ℚ z) :
    ∃ᶠ m in atTop, IsFree (fun o : Option σ => o.elim z t) m (m ^ 17) := fun hnot => by
  have ht : ∀ i, ‖t i‖ ≤ 1 := isEmptyElim
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hnot.and (eventually_ge_atTop (4 * Fintype.card σ + 12)))
  have hlt : ∀ m ≥ M, (m + 1) ^ 7 < m ^ 15 := fun m hm => by
    have h2 : 2 ≤ m := by have := (hM m hm).2; omega
    calc (m + 1) ^ 7 ≤ (m ^ 2) ^ 7 := Nat.pow_le_pow_left (by nlinarith) 7
      _ < _ := by rw [← pow_mul]; exact Nat.pow_lt_pow_right h2 (by norm_num)
  have hlt' : ∀ m ≥ M, m ^ 7 < m ^ 15 := fun m hm =>
    (Nat.pow_le_pow_left m.le_succ 7).trans_lt (hlt m hm)
  choose! y Q hnear hsize hroot hderiv using fun m (hm : M ≤ m) =>
    exists_simple_root ht (isFree_of_isEmpty t _) (hM m hm).2 (hlt' m hm).le (hM m hm).1
  have hy : ∀ m ≥ M, ‖y m‖ ≤ 1 := fun m hm =>
    norm_le_one_of_norm_sub_le hz ((hnear m hm).trans inv_prime_pow_le_one)
  have hQ : ∀ m ≥ M, Q m ≠ 0 := fun m hm e => by
    simpa [e] using inv_prime_pow_pos.trans_le (hderiv m hm)
  have hstep : ∀ m ≥ M, y (m + 1) = y m := fun m hm => by
    have hm' : M ≤ m + 1 := by omega
    have hclose : ‖y (m + 1) - y m‖ ≤ ((p : ℝ) ^ m ^ 15)⁻¹ := by
      rw [← sub_add_sub_cancel _ z]
      exact norm_add_le_of_le ((hnear _ hm').trans
        (inv_prime_pow_le (Nat.pow_le_pow_left m.le_succ 15))) (norm_sub_rev z _ ▸ hnear m hm)
    refine eq_of_norm_sub_lt ht (hy _ hm') (hy m hm) ?_ (hroot m hm)
      (hclose.trans_lt ((inv_prime_pow_lt (hlt' m hm)).trans_le (hderiv m hm)))
    by_contra hne
    have hlow := liouville_cube ht (isFree_of_isEmpty t _) (hM _ hm').2 (hQ _ hm') (hsize _ hm')
      (sizeLE_mono (hsize m hm) (Nat.pow_le_pow_left m.le_succ 3)) (hroot _ hm') hne
    have hup := norm_evalAt_sub_le ht (hy _ hm') (hy m hm) (Q m)
    rw [hroot m hm, sub_zero] at hup
    exact (hlow.trans (hup.trans hclose)).not_gt (inv_prime_pow_lt (hlt m hm))
  have hconst : ∀ m ≥ M, y m = y M := Nat.le_induction rfl fun m hm e => (hstep m hm).trans e
  have hyz : y M = z := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    refine ge_of_tendsto (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt))) (eventually_atTop.2 ⟨M, fun m hm => ?_⟩)
    rw [← hconst m hm]
    exact (hnear m hm).trans (inv_prime_pow_le (Nat.le_self_pow (by norm_num) m))
  have hind : AlgebraicIndependent ℤ fun o : Option σ => o.elim z t :=
    (algebraicIndependent_singleton_iff none).2
      (htr.restrictScalars (algebraMap ℤ ℚ).injective_int)
  exact hQ M le_rfl (algebraicIndependent_iff.1 hind _ (hyz ▸ hroot M le_rfl))

end MainClauses.AnabelianReciprocity.ProP.Bound.Approximate
