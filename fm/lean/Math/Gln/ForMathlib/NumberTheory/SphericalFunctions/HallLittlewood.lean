import Gln.ForMathlib.Algebra.ClassicalGroups.LittlewoodRichardson.Proof.Rows
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.NumberTheory.SphericalFunctions.Symmetrize

open Finset MvPolynomial Matrix

namespace Science.SphericalFunctions

variable {A B : Type*} [CommRing A] [CommRing B] {n : ℕ}

theorem map_hallLittlewood (φ : A →+* B) (t : A) (l : Fin n → ℕ) :
    map φ (hallLittlewood t l) = hallLittlewood (φ t) l := by
  rw [hallLittlewood, hallLittlewood, MvPolynomial.map_map]
  congr 2
  exact Polynomial.ringHom_ext' (RingHom.ext_int _ _) (by simp)

theorem map_stabilizerFactor {α : Type*} [DecidableEq α] (φ : A →+* B) (t : A) (l : Fin n → α) :
    φ (stabilizerFactor t l) = stabilizerFactor (φ t) l := by
  simp [stabilizerFactor, map_qFactorial]

theorem qFactorial_zero_left (k : ℕ) : qFactorial (0 : A) k = 1 := by
  simp [qFactorial]

theorem stabilizerFactor_zero_left {α : Type*} [DecidableEq α] (l : Fin n → α) :
    stabilizerFactor (0 : A) l = 1 := by
  simp [stabilizerFactor, qFactorial_zero_left]

private theorem alt_kernel (t : A) : alt (kernel n t) = vdm A n * C (qFactorial t n) := by
  rw [← symmetrize_one, vdm_mul_symmetrize, one_mul]

theorem isSymmetric_prod_X : (∏ i, X i : MvPolynomial (Fin n) A).IsSymmetric := fun σ => by
  simp only [map_prod, rename_X]
  exact Equiv.prod_comp σ X

private theorem alt_kernel_blocks [IsDomain A] [CharZero A] (t : A) {l : Fin n → ℕ}
    (hl : Antitone l) (T : Finset ℕ) :
    alt ((∏ i, X i ^ l i) * kernel n t) = C (∏ k ∈ T, qFactorial t #{i | l i = k}) *
      alt ((∏ i, X i ^ l i) * ∏ i, ∏ j ∈ Ioi i,
        (X i - C (if l i = l j ∧ l i ∈ T then 0 else t) * X j)) := by
  induction T using Finset.induction_on with
  | empty => simp [kernel]
  | insert k T hk ih =>
    rw [ih, prod_insert hk, mul_comm (qFactorial _ _), C_mul, mul_assoc]
    refine congrArg _ ?_
    set ι := (univ.filter fun i => l i = k).orderEmbOfFin rfl
    have hr (i : Fin n) : i ∈ Set.range ι ↔ l i = k := by
      rw [range_orderEmbOfFin]; simp
    have hι (i) : l (ι i) = k := (hr _).1 ⟨i, rfl⟩
    have hc : (Set.range ι).OrdConnected := ⟨fun a ha b hb c hc => (hr c).2
      (le_antisymm (((hr a).1 ha) ▸ hl hc.1) (((hr b).1 hb) ▸ hl hc.2))⟩
    rw [prod_pairs_split ι.strictMono, prod_pairs_split ι.strictMono
      fun i j => X i - C (if l i = l j ∧ l i ∈ insert k T then 0 else t) * X j]
    have h₁ : ∏ i, ∏ j ∈ Ioi i, (X (ι i) - C (if l (ι i) = l (ι j) ∧ l (ι i) ∈ T then 0 else t) *
        X (ι j)) = rename ι (kernel _ t) := by simp [kernel, hι, hk]
    have h₂ : ∏ i, ∏ j ∈ Ioi i, (X (ι i) -
        C (if l (ι i) = l (ι j) ∧ l (ι i) ∈ insert k T then 0 else t) * X (ι j)) =
        rename ι (kernel _ (0 : A)) := by simp [kernel, hι]
    have h₃ : ∏ p : Fin n × Fin n with p.1 < p.2 ∧ ¬ (p.1 ∈ Set.range ι ∧ p.2 ∈ Set.range ι),
        (X p.1 - C (if l p.1 = l p.2 ∧ l p.1 ∈ insert k T then 0 else t) * X p.2) =
        ∏ p : Fin n × Fin n with p.1 < p.2 ∧ ¬ (p.1 ∈ Set.range ι ∧ p.2 ∈ Set.range ι),
        (X p.1 - C (if l p.1 = l p.2 ∧ l p.1 ∈ T then 0 else t) * X p.2) := by
      refine prod_congr rfl fun p hp => ?_
      have := (mem_filter.1 hp).2.2
      rw [hr, hr] at this
      congr 3
      exact if_congr (by rw [mem_insert]; grind) rfl rfl
    rw [h₁, h₂, h₃, ← mul_assoc, ← mul_assoc, ← alt_C_mul, ← mul_left_comm,
      ← rename_C ι (qFactorial _ _), ← map_mul]
    refine alt_mul_rename ι.injective (fun σ hσ => ?_) ?_
    · have hσl (i) : l (σ i) = l i := by
        by_cases hi : σ i ∈ Set.range ι
        · by_cases hi' : i ∈ Set.range ι
          · rw [(hr _).1 hi, (hr _).1 hi']
          · rw [hσ i hi']
        · rw [σ.injective (hσ _ hi)]
      simp only [map_mul, map_prod, map_pow, map_sub, rename_X, rename_C]
      congr 1
      · simpa only [hσl] using Equiv.prod_comp σ fun i => (X i : MvPolynomial _ A) ^ l i
      · simpa only [hσl] using prod_outer_comp hc hσ fun i j =>
          (X i - C (if l i = l j ∧ l i ∈ T then 0 else t) * X j : MvPolynomial _ A)
    · rw [alt_C_mul, alt_kernel, alt_kernel, qFactorial_zero_left, map_one, mul_one, mul_comm]

private theorem alt_kernel_eq [IsDomain A] [CharZero A] (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    alt ((∏ i, X i ^ l i) * kernel n t) =
      C (stabilizerFactor t l) * alt ((∏ i, X i ^ l i) * blockKernel t l) := by
  rw [alt_kernel_blocks t hl (univ.image l)]
  simp [stabilizerFactor, blockKernel]

private theorem generic {l : Fin n → ℕ} (hl : Antitone l) : ∃ P,
    (∀ (A : Type _) [CommRing A] (t : A), hallLittlewood t l =
      map (Polynomial.aeval t : Polynomial ℤ →ₐ[ℤ] A).toRingHom P) ∧
    vdm _ n * P = alt ((∏ i, X i ^ l i) * blockKernel Polynomial.X l) := by
  refine ⟨_, fun _ _ _ => rfl, ?_⟩
  obtain ⟨P, hP⟩ := vdm_dvd_alt ((∏ i, X i ^ l i) * blockKernel (Polynomial.X : Polynomial ℤ) l)
  have h0 : (C (stabilizerFactor Polynomial.X l) : MvPolynomial (Fin n) (Polynomial ℤ)) ≠ 0 := by
    rw [Ne, C_eq_zero]
    intro h
    have := map_stabilizerFactor (Polynomial.evalRingHom (0 : ℤ)) Polynomial.X l
    simp [h, stabilizerFactor_zero_left] at this
  have h : C (stabilizerFactor Polynomial.X l) * vdm _ n * P =
      hallLittlewoodNumerator Polynomial.X l := by
    rw [mul_assoc, ← hP, ← alt_kernel_eq _ hl]
    rfl
  have h' := Function.invFun_eq
    (f := fun P => C (stabilizerFactor Polynomial.X l) * vdm _ n * P) ⟨P, h⟩
  rw [← h, mul_assoc, mul_assoc] at h'
  rw [hP, ← h, mul_assoc]
  exact mul_left_cancel₀ h0 h'

theorem vdm_mul_hallLittlewood (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    vdm A n * hallLittlewood t l = alt ((∏ i, X i ^ l i) * blockKernel t l) := by
  obtain ⟨P, hP, h⟩ := generic hl
  have h' := congrArg (map (Polynomial.aeval t : Polynomial ℤ →ₐ[ℤ] A).toRingHom) h
  rw [map_mul, map_vdm, map_alt, ← hP] at h'
  rw [h']
  simp [blockKernel, apply_ite (Polynomial.aeval t : Polynomial ℤ →ₐ[ℤ] A)]

theorem symmetrize_prod_X_pow (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    symmetrize t (∏ i, X i ^ l i) = C (stabilizerFactor t l) * hallLittlewood t l := by
  have h : symmetrize (Polynomial.X : Polynomial ℤ) (∏ i, X i ^ l i) =
      C (stabilizerFactor Polynomial.X l) * hallLittlewood Polynomial.X l :=
    isRegular_vdm.left <| by
      beta_reduce
      rw [vdm_mul_symmetrize, alt_kernel_eq _ hl, mul_left_comm, vdm_mul_hallLittlewood _ hl]
  have h' := congrArg (map (Polynomial.aeval t : Polynomial ℤ →ₐ[ℤ] A).toRingHom) h
  rw [map_symmetrize, map_mul, map_C, map_stabilizerFactor, map_hallLittlewood] at h'
  simpa using h'

theorem hallLittlewood_zero (t : A) : hallLittlewood t (0 : Fin n → ℕ) = 1 :=
  isRegular_vdm.left <| by
    beta_reduce
    have h := alt_kernel (n := n) (0 : A)
    rw [qFactorial_zero_left, map_one] at h
    rw [vdm_mul_hallLittlewood t (l := 0) antitone_const, ← h]
    simp [blockKernel, kernel]

theorem hallLittlewood_add_const (t : A) {l : Fin n → ℕ} (hl : Antitone l) (N : ℕ) :
    hallLittlewood t (fun i => l i + N) = (∏ i, X i) ^ N * hallLittlewood t l :=
  isRegular_vdm.left <| by
    beta_reduce
    rw [vdm_mul_hallLittlewood t (hl.add_const N), mul_left_comm, vdm_mul_hallLittlewood t hl,
      ← alt_mul ((symmetricSubalgebra _ A).pow_mem isSymmetric_prod_X N)]
    simp [blockKernel, pow_add, prod_mul_distrib, prod_pow, mul_assoc, mul_left_comm]

theorem hallLittlewood_spec (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    C (stabilizerFactor t l) * (∏ i, ∏ j ∈ Ioi i, (X i - X j)) * hallLittlewood t l =
      hallLittlewoodNumerator t l := by
  rw [mul_right_comm, ← symmetrize_prod_X_pow t hl, mul_comm]
  exact vdm_mul_symmetrize _ _

theorem eval_hallLittlewood {F : Type*} [Field F] (t : F) {l : Fin n → ℕ} (hl : Antitone l)
    {x : Fin n → F} (hx : Function.Injective x) :
    stabilizerFactor t l * eval x (hallLittlewood t l) =
      ∑ w : Equiv.Perm (Fin n), (∏ i, x (w i) ^ l i) *
        ∏ i, ∏ j ∈ Ioi i, (x (w i) - t * x (w j)) / (x (w i) - x (w j)) := by
  have h := eval_symmetrize t (∏ i, X i ^ l i) hx
  rw [symmetrize_prod_X_pow t hl] at h
  simpa using h

theorem hallLittlewood_isSymmetric (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    (hallLittlewood t l).IsSymmetric := by
  exact isSymmetric_of_vdm_mul (vdm_mul_hallLittlewood t hl)

theorem vandermonde_mul_schurPolynomial {l : Fin n → ℕ} (hl : Antitone l) :
    (∏ i, ∏ j ∈ Ioi i, (X i - X j)) * schurPolynomial A l =
      (of fun i j : Fin n => (X i : MvPolynomial (Fin n) A) ^ (l j + (n - 1 - j))).det := by
  refine (vdm_mul_hallLittlewood 0 hl).trans ?_
  rw [← alt_prod_X_pow fun j => l j + (n - 1 - j)]
  simp [blockKernel, pow_add, prod_mul_distrib]

attribute [local instance] gradedAlgebra in
theorem hallLittlewood_isHomogeneous (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    (hallLittlewood t l).IsHomogeneous (∑ i, l i) := by
  have hk (τ : Fin n → Fin n → A) : (∏ i, ∏ j ∈ Ioi i, (X i - C (τ i j) * X j) :
      MvPolynomial (Fin n) A).IsHomogeneous (∑ i : Fin n, ∑ _j ∈ Ioi i, 1) :=
    IsHomogeneous.prod _ _ _ fun i _ => IsHomogeneous.prod _ _ _ fun j _ =>
      (isHomogeneous_X _ i).sub ((isHomogeneous_X _ j).C_mul _)
  have hv : (vdm A n).IsHomogeneous (∑ i : Fin n, ∑ _j ∈ Ioi i, 1) := by
    simpa [vdm] using hk fun _ _ => 1
  have hN : (vdm A n * hallLittlewood t l).IsHomogeneous
      ((∑ i : Fin n, ∑ _j ∈ Ioi i, 1) + ∑ i, l i) := by
    rw [vdm_mul_hallLittlewood t hl, add_comm]
    refine IsHomogeneous.sum _ _ _ fun w _ => ?_
    rw [Units.smul_def]
    exact (homogeneousSubmodule _ A _).toAddSubgroup.zsmul_mem
      ((IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow i _).mul (hk _)).rename_isHomogeneous _
  have h := DirectSum.coe_decompose_mul_add_of_left_mem (homogeneousSubmodule (Fin n) A)
    (b := hallLittlewood t l) (j := ∑ i, l i) hv
  rw [DirectSum.decompose_of_mem_same _ hN] at h
  rw [isRegular_vdm.left h]
  exact (DirectSum.decompose (homogeneousSubmodule (Fin n) A) (hallLittlewood t l) _).2

private theorem toLex_comp_le {α : Type*} [LinearOrder α] {l : Fin n → α} (hl : Antitone l)
    (σ : Equiv.Perm (Fin n)) : toLex (l ∘ σ) ≤ toLex l := by
  rw [← not_lt]
  rintro ⟨i, h₁, h₂⟩
  change l i < l (σ i) at h₂
  have h : #{j | l i < l j} < #{j | l i < l (σ j)} := by
    refine card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
    · rw [mem_filter_univ] at hj ⊢
      exact hj.trans_eq (h₁ j (hl.reflect_lt hj))
    · simpa using h ((mem_filter_univ i).2 h₂)
  exact h.ne (card_equiv σ.symm (by simp))

open scoped MonomialOrder

private theorem degree_alt (τ : Fin n → Fin n → A) {l : Fin n → ℕ} (hl : Antitone l) :
    MonomialOrder.lex.degree (alt ((∏ i, X i ^ l i) *
      ∏ i, ∏ j ∈ Ioi i, (X i - C (τ i j) * X j))) ≼[MonomialOrder.lex]
        Finsupp.equivFunOnFinite.symm l + staircase n ∧
    (alt ((∏ i, X i ^ l i) * ∏ i, ∏ j ∈ Ioi i, (X i - C (τ i j) * X j))).coeff
      (Finsupp.equivFunOnFinite.symm l + staircase n) =
      ∑ w ∈ univ.filter fun w : Equiv.Perm (Fin n) => l ∘ w = l,
        ∏ i, ∏ j ∈ Ioi i, if w i < w j then 1 else τ i j := by
  have hm (w : Equiv.Perm (Fin n)) : (∏ i, X (w i) ^ l i : MvPolynomial (Fin n) A) =
      monomial (Finsupp.equivFunOnFinite.symm (l ∘ w.symm)) 1 := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), C_1, one_mul]
    exact Fintype.prod_equiv w _ _ fun i => by simp
  have hd (w : Equiv.Perm (Fin n)) : MonomialOrder.lex.degree
      (∏ i, X (w i) ^ l i : MvPolynomial (Fin n) A) ≼[MonomialOrder.lex]
        Finsupp.equivFunOnFinite.symm l := by
    rw [hm]
    exact (MonomialOrder.degree_monomial_le _).trans
      (not_lt.1 (not_lt.2 (toLex_comp_le hl w.symm) :))
  simp only [alt, map_mul, map_prod, map_pow, map_sub, rename_X, rename_C]
  constructor
  · refine MonomialOrder.degree_sum_le.trans (Finset.sup_le fun w _ => ?_)
    have h := MonomialOrder.degree_mul_le.trans ((map_add _ _ _).trans_le
      (add_le_add (hd w) (degree_rename_prod τ w).1))
    rw [← map_add] at h
    rcases Int.units_eq_one_or (Equiv.Perm.sign w) with h' | h' <;> rw [h']
    · rwa [one_smul]
    · rwa [Units.neg_smul, one_smul, MonomialOrder.degree_neg]
  · rw [CompatibilityTheory.MvPolynomial.coeff_sum, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    rw [Units.smul_def, ← Int.cast_smul_eq_zsmul A, CompatibilityTheory.MvPolynomial.coeff_smul,
      CompatibilityTheory.MonomialOrder.coeff_mul_of_add_of_degree_le (hd w) (degree_rename_prod τ w).1,
      (degree_rename_prod τ w).2, hm, CompatibilityTheory.MvPolynomial.coeff_monomial, w.sign_eq_prod_prod_Ioi]
    simp only [EmbeddingLike.apply_eq_iff_eq, Equiv.comp_symm_eq, eq_comm (a := l)]
    split_ifs
    · simp only [Units.coe_prod, Int.cast_prod, smul_eq_mul, one_mul, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · simp

private theorem degree_hallLittlewood [Nontrivial A] (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    MonomialOrder.lex.degree (hallLittlewood t l) = Finsupp.equivFunOnFinite.symm l ∧
      MonomialOrder.lex.Monic (hallLittlewood t l) := by
  obtain ⟨h₁, h₂⟩ := degree_alt (fun i j => if l i = l j then 0 else t) hl
  rw [sum_eq_single_of_mem 1 (by simp) fun w hw hw₁ => ?_] at h₂
  · replace h₂ := h₂.trans (prod_eq_one fun i _ => prod_eq_one fun j hj => if_pos (mem_Ioi.1 hj))
    change MonomialOrder.lex.degree (alt (_ * blockKernel t l)) ≼[_] _ at h₁
    change (alt (_ * blockKernel t l)).coeff _ = 1 at h₂
    rw [← vdm_mul_hallLittlewood t hl] at h₁ h₂
    have h := MonomialOrder.lex.toSyn.injective (le_antisymm h₁
      (MonomialOrder.lex.le_degree (CompatibilityTheory.MvPolynomial.mem_support_iff.2 (by rw [h₂]; exact one_ne_zero))))
    have hr : IsRegular (MonomialOrder.lex.leadingCoeff (vdm A n)) := by
      rw [degree_vdm.2.leadingCoeff_eq_one]; exact isRegular_one
    have h0 : hallLittlewood t l ≠ 0 := fun h => by simp [h] at h₂
    (first | (unfold MvPolynomial.coeff at *; (
    rw [← h, ← MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff_mul_of_isRegular_left hr,
      degree_vdm.2.leadingCoeff_eq_one, one_mul] at h₂)) | ((repeat rewrite [← MvPolynomial.coeff]); (
    rw [← h, ← MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff_mul_of_isRegular_left hr,
      degree_vdm.2.leadingCoeff_eq_one, one_mul] at h₂)) | ((first | rewrite [← h] at h₂ | (unfold MvPolynomial.coeff at h₂; rewrite [← h] at h₂) | ((repeat rewrite [← MvPolynomial.coeff] at h₂); rewrite [← h] at h₂) | (have hh_ := h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [← hh_] at h₂; clear hh_) | (have hh_ := @h; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [← hh_] at h₂; clear hh_) | erw [← h] at h₂ | simp only [← h] at h₂ | skip); (first | rewrite [← MonomialOrder.leadingCoeff] at h₂ | (unfold MvPolynomial.coeff at h₂; rewrite [← MonomialOrder.leadingCoeff] at h₂) | ((repeat rewrite [← MvPolynomial.coeff] at h₂); rewrite [← MonomialOrder.leadingCoeff] at h₂) | (have hh_ := MonomialOrder.leadingCoeff; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [← hh_] at h₂; clear hh_) | (have hh_ := @MonomialOrder.leadingCoeff; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [← hh_] at h₂; clear hh_) | erw [← MonomialOrder.leadingCoeff] at h₂ | simp only [← MonomialOrder.leadingCoeff] at h₂ | skip); (first | rewrite [MonomialOrder.leadingCoeff_mul_of_isRegular_left hr] at h₂ | (unfold MvPolynomial.coeff at h₂; rewrite [MonomialOrder.leadingCoeff_mul_of_isRegular_left hr] at h₂) | ((repeat rewrite [← MvPolynomial.coeff] at h₂); rewrite [MonomialOrder.leadingCoeff_mul_of_isRegular_left hr] at h₂) | (have hh_ := MonomialOrder.leadingCoeff_mul_of_isRegular_left hr; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [hh_] at h₂; clear hh_) | (have hh_ := @MonomialOrder.leadingCoeff_mul_of_isRegular_left hr; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [hh_] at h₂; clear hh_) | erw [MonomialOrder.leadingCoeff_mul_of_isRegular_left hr] at h₂ | simp only [MonomialOrder.leadingCoeff_mul_of_isRegular_left hr] at h₂ | skip); (first | rewrite [degree_vdm.2.leadingCoeff_eq_one] at h₂ | (unfold MvPolynomial.coeff at h₂; rewrite [degree_vdm.2.leadingCoeff_eq_one] at h₂) | ((repeat rewrite [← MvPolynomial.coeff] at h₂); rewrite [degree_vdm.2.leadingCoeff_eq_one] at h₂) | (have hh_ := degree_vdm.2.leadingCoeff_eq_one; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [hh_] at h₂; clear hh_) | (have hh_ := @degree_vdm.2.leadingCoeff_eq_one; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [hh_] at h₂; clear hh_) | erw [degree_vdm.2.leadingCoeff_eq_one] at h₂ | simp only [degree_vdm.2.leadingCoeff_eq_one] at h₂ | skip); (first | rewrite [one_mul] at h₂ | (unfold MvPolynomial.coeff at h₂; rewrite [one_mul] at h₂) | ((repeat rewrite [← MvPolynomial.coeff] at h₂); rewrite [one_mul] at h₂) | (have hh_ := one_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [hh_] at h₂; clear hh_) | (have hh_ := @one_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h₂); rewrite [hh_] at h₂; clear hh_) | erw [one_mul] at h₂ | simp only [one_mul] at h₂ | skip); (try with_reducible rfl)))
    rw [MonomialOrder.degree_mul_of_isRegular_left hr h0, degree_vdm.1, add_comm] at h
    exact ⟨add_right_cancel h, h₂⟩
  · have hw' (i) : l (w i) = l i := congrFun (mem_filter.1 hw).2 i
    have : ¬ StrictMono w := fun h => hw₁ (Equiv.ext fun i => by
      simpa using congrFun (h.eq_id) i)
    simp only [StrictMono, not_forall] at this
    obtain ⟨i, j, hij, h⟩ := this
    refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_Ioi.2 hij) ?_)
    rw [if_neg h, if_pos (le_antisymm (hw' i ▸ hw' j ▸ hl (not_lt.1 h)) (hl hij.le))]

theorem coeff_hallLittlewood_self (t : A) {l : Fin n → ℕ} (hl : Antitone l) :
    (hallLittlewood t l).coeff (Finsupp.equivFunOnFinite.symm l) = 1 := by
  nontriviality A
  rw [← (degree_hallLittlewood t hl).1]
  exact (degree_hallLittlewood t hl).2

theorem toLex_le_of_coeff_hallLittlewood (t : A) {l : Fin n → ℕ} (hl : Antitone l)
    {d : Fin n →₀ ℕ} (hd : (hallLittlewood t l).coeff d ≠ 0) : toLex ⇑d ≤ toLex l := by
  have := nontrivial_of_ne _ _ hd
  have h := MonomialOrder.lex.le_degree (mem_support_iff.2 hd)
  rw [(degree_hallLittlewood t hl).1] at h
  exact not_lt.1 (not_lt.2 h :)

theorem qFactorial_eq_sum_inversions (t : A) (n : ℕ) :
    qFactorial t n = ∑ w : Equiv.Perm (Fin n),
      t ^ #{p : Fin n × Fin n | p.1 < p.2 ∧ w p.2 < w p.1} := by
  nontriviality A
  have h := (degree_alt (fun _ _ => t) (l := (0 : Fin n → ℕ)) antitone_const).2
  have h₀ : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by ext; simp
  have h₁ := (degree_vdm (A := A) (n := n)).2.coeff_degree
  rw [degree_vdm.1] at h₁
  simp only [Pi.zero_apply, pow_zero, prod_const_one, one_mul, h₀, zero_add] at h
  (first | (unfold MvPolynomial.coeff at *; (
  rw [← kernel, alt_kernel, mul_comm, CompatibilityTheory.MvPolynomial.coeff_C_mul, h₁, mul_one,
    filter_true_of_mem fun _ _ => by rfl] at h)) | ((repeat rewrite [← MvPolynomial.coeff]); (
  rw [← kernel, alt_kernel, mul_comm, CompatibilityTheory.MvPolynomial.coeff_C_mul, h₁, mul_one,
    filter_true_of_mem fun _ _ => by rfl] at h)) | ((first | rewrite [← kernel] at h | (unfold MvPolynomial.coeff at h; rewrite [← kernel] at h) | ((repeat rewrite [← MvPolynomial.coeff] at h); rewrite [← kernel] at h) | (have hh_ := kernel; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [← hh_] at h; clear hh_) | (have hh_ := @kernel; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [← hh_] at h; clear hh_) | erw [← kernel] at h | simp only [← kernel] at h | skip); (first | rewrite [alt_kernel] at h | (unfold MvPolynomial.coeff at h; rewrite [alt_kernel] at h) | ((repeat rewrite [← MvPolynomial.coeff] at h); rewrite [alt_kernel] at h) | (have hh_ := alt_kernel; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | (have hh_ := @alt_kernel; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | erw [alt_kernel] at h | simp only [alt_kernel] at h | skip); (first | rewrite [mul_comm] at h | (unfold MvPolynomial.coeff at h; rewrite [mul_comm] at h) | ((repeat rewrite [← MvPolynomial.coeff] at h); rewrite [mul_comm] at h) | (have hh_ := mul_comm; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | (have hh_ := @mul_comm; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | erw [mul_comm] at h | simp only [mul_comm] at h | skip); (first | rewrite [CompatibilityTheory.MvPolynomial.coeff_C_mul] at h | (unfold MvPolynomial.coeff at h; rewrite [CompatibilityTheory.MvPolynomial.coeff_C_mul] at h) | ((repeat rewrite [← MvPolynomial.coeff] at h); rewrite [CompatibilityTheory.MvPolynomial.coeff_C_mul] at h) | (have hh_ := CompatibilityTheory.MvPolynomial.coeff_C_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | (have hh_ := @CompatibilityTheory.MvPolynomial.coeff_C_mul; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | erw [CompatibilityTheory.MvPolynomial.coeff_C_mul] at h | simp only [CompatibilityTheory.MvPolynomial.coeff_C_mul] at h | skip); (first | rewrite [h₁] at h | (unfold MvPolynomial.coeff at h; rewrite [h₁] at h) | ((repeat rewrite [← MvPolynomial.coeff] at h); rewrite [h₁] at h) | (have hh_ := h₁; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | (have hh_ := @h₁; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | erw [h₁] at h | simp only [h₁] at h | skip); (first | rewrite [mul_one] at h | (unfold MvPolynomial.coeff at h; rewrite [mul_one] at h) | ((repeat rewrite [← MvPolynomial.coeff] at h); rewrite [mul_one] at h) | (have hh_ := mul_one; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | (have hh_ := @mul_one; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | erw [mul_one] at h | simp only [mul_one] at h | skip); (first | rewrite [filter_true_of_mem fun _ _ => by rfl] at h | (unfold MvPolynomial.coeff at h; rewrite [filter_true_of_mem fun _ _ => by rfl] at h) | ((repeat rewrite [← MvPolynomial.coeff] at h); rewrite [filter_true_of_mem fun _ _ => by rfl] at h) | (have hh_ := filter_true_of_mem fun _ _ => by rfl; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | (have hh_ := @filter_true_of_mem fun _ _ => by rfl; unfold MvPolynomial.coeff at hh_; (try unfold MvPolynomial.coeff at h); rewrite [hh_] at h; clear hh_) | erw [filter_true_of_mem fun _ _ => by rfl] at h | simp only [filter_true_of_mem fun _ _ => by rfl] at h | skip); (try with_reducible rfl)))
  rw [h]
  refine sum_congr rfl fun w _ => ?_
  rw [← prod_finset_product' (univ.filter fun p => p.1 < p.2) univ Ioi (by simp), prod_ite,
    prod_const_one, one_mul, prod_const, filter_filter]
  congr 2
  refine filter_congr fun p _ => and_congr_right fun hp => ?_
  exact ⟨fun h => (not_lt.1 h).lt_of_ne (w.injective.ne hp.ne'), fun h => h.not_gt⟩

private theorem aeval_snoc_vdm :
    aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) A) X 0) (vdm A (n + 1)) =
      (∏ i, X i) * vdm A n := by
  rw [vdm, prod_pairs_succAbove (Fin.last n)]
  simp [vdm, Fin.castSucc_lt_last]

private theorem aeval_snoc_hallLittlewood (t : A) {l : Fin (n + 1) → ℕ} (hl : Antitone l)
    (h0 : l (Fin.last n) = 0) :
    aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) A) X 0) (hallLittlewood t l) =
      hallLittlewood t (l ∘ Fin.castSucc) := by
  have h := congrArg (aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) A) X 0))
    (vdm_mul_hallLittlewood t hl)
  rw [map_mul, aeval_snoc_vdm] at h
  apply ((IsRegular.prod fun i (_ : i ∈ univ) => isRegular_X (n := i)).mul isRegular_vdm).left
  beta_reduce
  rw [h, mul_assoc, vdm_mul_hallLittlewood t (hl.comp_monotone Fin.strictMono_castSucc.monotone),
    ← alt_mul isSymmetric_prod_X, alt, alt, sum_perm_fix_right (Fin.last n), map_sum,
    sum_eq_single_of_mem (Fin.last n) (mem_univ _) fun p _ hp => ?_, map_sum]
  · refine sum_congr rfl fun σ _ => ?_
    have hs : Equiv.Perm.sign (insertPerm (Fin.last n) (Fin.last n) σ) = Equiv.Perm.sign σ := by
      rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Equiv.Perm.sign_eq_prod_prod_Ioi,
        prod_pairs_succAbove (Fin.last n)]
      simp only [insertPerm_same, insertPerm_succAbove]
      simp [Fin.castSucc_lt_last]
    rw [hs, Units.smul_def, Units.smul_def, map_zsmul, blockKernel,
      prod_pairs_succAbove (Fin.last n), Fin.prod_univ_succAbove _ (Fin.last n)]
    simp only [map_mul, map_prod, map_pow, map_sub, rename_X, rename_C, apply_ite (rename _),
      insertPerm_same, insertPerm_succAbove, blockKernel]
    simp [Fin.castSucc_lt_last, h0, mul_left_comm, Equiv.prod_comp]
  · rw [map_sum]
    refine sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, map_zsmul, map_mul, map_mul]
    by_cases hlp : l p = 0
    · suffices aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) A) X 0)
        (rename (insertPerm p (Fin.last n) σ) (blockKernel t l)) = 0 by
        rw [this, mul_zero, smul_zero]
      rw [blockKernel, map_prod, map_prod]
      refine prod_eq_zero (mem_univ p) ?_
      rw [map_prod, map_prod]
      exact prod_eq_zero (mem_Ioi.2 (Fin.lt_last_iff_ne_last.2 hp)) (by simp [hlp, h0])
    · rw [map_prod, map_prod, prod_eq_zero (mem_univ p) (by simp [hlp]), zero_mul, smul_zero]

theorem aeval_snoc_zero_hallLittlewoodP (t : A) (μ : YoungDiagram) :
    aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin n) A) X 0) (hallLittlewoodP (n + 1) t μ) =
      hallLittlewoodP n t μ := by
  have hl : Antitone fun i : Fin (n + 1) => μ.rowLen i := fun i j h => μ.rowLen_anti _ _ h
  rw [hallLittlewoodP, hallLittlewoodP]
  by_cases h : μ.colLen 0 ≤ n
  · rw [if_pos h, if_pos (h.trans n.le_succ), aeval_snoc_hallLittlewood t hl]
    · rfl
    · exact ClassicalGroups.LR.colLen_le_iff.1 h
  · rw [if_neg h]
    split_ifs
    · have h₁ (i : Fin (n + 1)) : μ.rowLen i = μ.rowLen i - 1 + 1 := by
        have : 0 < μ.rowLen i := YoungDiagram.mem_iff_lt_rowLen.1
          (YoungDiagram.mem_iff_lt_colLen.2 (by have := i.2; omega))
        omega
      rw [funext h₁, hallLittlewood_add_const t fun i j h => Nat.sub_le_sub_right (hl h) 1,
        map_mul, pow_one, map_prod, prod_eq_zero (mem_univ (Fin.last n)) (by simp), zero_mul]
    · exact map_zero _

end Science.SphericalFunctions
