import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Size
import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximate.Newton

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Approximate

variable {p : ℕ} [Fact p.Prime] {σ τ : Type} {t : σ → ℂ_[p]} {y : ℂ_[p]} {a b s ρ : ℕ}
  {P Q : MvPolynomial (Option σ) ℤ}

theorem inv_prime_pow_pos : 0 < ((p : ℝ) ^ a)⁻¹ := by
  have := (Fact.out : p.Prime).pos
  positivity

theorem inv_prime_pow_lt (h : a < b) : ((p : ℝ) ^ b)⁻¹ < ((p : ℝ) ^ a)⁻¹ :=
  inv_pow_lt_inv_pow_of_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt) h

theorem inv_prime_pow_le (h : a ≤ b) : ((p : ℝ) ^ b)⁻¹ ≤ ((p : ℝ) ^ a)⁻¹ :=
  inv_pow_le_inv_pow_of_le (Nat.one_le_cast.2 (Fact.out : p.Prime).one_le) h

theorem inv_prime_pow_le_one : ((p : ℝ) ^ a)⁻¹ ≤ 1 := by
  simpa using inv_prime_pow_le (p := p) a.zero_le

theorem isFree_mono (h : IsFree t s ρ) (hs : a ≤ s) (hρ : ρ ≤ b) : IsFree t a b :=
  fun P h0 hP => (inv_prime_pow_le hρ).trans (h P h0 (sizeLE_mono hP hs))

theorem isFree_comp (h : IsFree t s ρ) {f : τ → σ} (hf : f.Injective) : IsFree (t ∘ f) s ρ :=
  fun P h0 hP => by
    rw [← aeval_rename]
    exact h _ ((map_ne_zero_iff _ (rename_injective f hf)).2 h0) (sizeLE_rename hP hf)

noncomputable def specialize (t : σ → ℂ_[p]) (P : MvPolynomial (Option σ) ℤ) : Polynomial ℂ_[p] :=
  (optionEquivLeft ℤ σ P).map (aeval t).toRingHom

theorem coeff_specialize (k : ℕ) :
    (specialize t P).coeff k = aeval t ((optionEquivLeft ℤ σ P).coeff k) :=
  Polynomial.coeff_map _ k

theorem eval_specialize : (specialize t P).eval y = evalAt t y P := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hP, hQ]
  | mul_X P i hP =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hP]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem specialize_pderiv (t : σ → ℂ_[p]) (P : MvPolynomial (Option σ) ℤ) :
    specialize t (pderiv none P) = (specialize t P).derivative := by
  rw [specialize, specialize, Polynomial.derivative_map]
  congr 1
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    simp only [pderiv_mul, map_add, map_mul, Polynomial.derivative_mul, hP]
    cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem natDegree_specialize_le (hP : SizeLE a P) : (specialize t P).natDegree ≤ a := by
  refine Polynomial.natDegree_map_le.trans ?_
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree P none).trans hP.1

theorem specialize_ne_zero (h : IsFree t s ρ) (h0 : P ≠ 0) (hP : SizeLE s P) :
    specialize t P ≠ 0 := fun e => by
  have := h _ (Polynomial.leadingCoeff_ne_zero.2 (EmbeddingLike.map_ne_zero_iff.2 h0))
    (sizeLE_coeff hP _)
  rw [Polynomial.leadingCoeff, ← coeff_specialize, e, Polynomial.coeff_zero, norm_zero] at this
  exact this.not_gt inv_prime_pow_pos

theorem le_norm_coeff_specialize (h : IsFree t s ρ) (hP : SizeLE s P) {k : ℕ}
    (hk : (specialize t P).coeff k ≠ 0) : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖(specialize t P).coeff k‖ := by
  rw [coeff_specialize] at hk ⊢
  exact h _ (ne_zero_of_map hk) (sizeLE_coeff hP k)

theorem le_norm_root (ht : ∀ i, ‖t i‖ ≤ 1) (h : IsFree t s ρ) (h0 : P ≠ 0) (hP : SizeLE s P)
    (hy : evalAt t y P = 0) (hy0 : y ≠ 0) : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖y‖ := by
  rcases le_total 1 ‖y‖ with hy1 | hy1
  · exact inv_prime_pow_le_one.trans hy1
  obtain ⟨g, e, hg⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _
    (specialize_ne_zero h h0 hP) 0
  generalize (specialize t P).rootMultiplicity 0 = k at e
  rw [map_zero, sub_zero] at e hg
  have hc : ∀ i, g.coeff i = (specialize t P).coeff (i + k) := fun i => by
    rw [e, Polynomial.coeff_X_pow_mul]
  have hgy : g.eval y = 0 := by
    rw [← eval_specialize, e] at hy
    simpa [hy0] using hy
  rw [Polynomial.X_dvd_iff, hc] at hg
  refine (le_norm_coeff_specialize h hP hg).trans ?_
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one] at hgy
  rw [← hc, eq_neg_of_add_eq_zero_right hgy, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg y) fun i _ => ?_
  rw [mul_comm, hc, coeff_specialize]
  refine norm_mul_le_of_le_one ?_ (norm_aeval_le_one ht _)
  rw [norm_pow]
  exact pow_le_of_le_one (norm_nonneg y) hy1 i.succ_ne_zero

theorem liouville [Fintype σ] (ht : ∀ i, ‖t i‖ ≤ 1) (h : IsFree t s ρ) (ha : 1 ≤ a)
    (hs : (4 * Fintype.card σ + 12) * a ^ 2 ≤ s) (h0 : P ≠ 0) (hP : SizeLE a P) (hQ : SizeLE a Q)
    (hPy : evalAt t y P = 0) (hQy : evalAt t y Q ≠ 0) : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖evalAt t y Q‖ := by
  classical
  have hf : specialize t P ≠ 0 := specialize_ne_zero h h0 (sizeLE_mono hP
    ((Nat.le_self_pow two_ne_zero a).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hs)))
  let lift (F : MvPolynomial (Option σ) ℤ) : Polynomial (MvPolynomial (Option σ) ℤ) :=
    (optionEquivLeft ℤ σ F).map (rename some).toRingHom
  have hsize : ∀ {F}, SizeLE a F → ∀ k, SizeLE a ((lift F).coeff k) := fun hF k => by
    rw [Polynomial.coeff_map]
    exact sizeLE_rename (sizeLE_coeff hF k) (Option.some_injective σ)
  have hmap : ∀ F z, (lift F).map (evalAt t z).toRingHom = specialize t F := fun F z => by
    ext k
    rw [coeff_specialize, Polynomial.coeff_map, Polynomial.coeff_map]
    exact aeval_rename _ _ _
  let R := (lift P).resultant (Polynomial.C (X none) - lift Q) (specialize t P).natDegree a
  have hR : ∀ z, evalAt t z R = 0 ↔ ∃ w ∈ (specialize t P).roots, z = evalAt t w Q := fun z => by
    change (evalAt t z).toRingHom (Polynomial.resultant _ _ _ _) = 0 ↔ _
    rw [← Polynomial.resultant_map_map, Polynomial.map_sub, hmap, hmap, Polynomial.map_C,
      Polynomial.resultant_eq_prod_eval _ _ _ ((Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (natDegree_specialize_le hQ))) (IsAlgClosed.splits _)]
    simp [hf, sub_eq_zero, eval_specialize]
  refine le_norm_root (P := R) ht h (fun e => ?_) ?_
    ((hR _).2 ⟨y, (Polynomial.mem_roots hf).2 (eval_specialize.trans hPy), rfl⟩) hQy
  · obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset
      ((specialize t P).roots.toFinset.image fun w => evalAt t w Q)
    obtain ⟨w, hw, rfl⟩ := (hR z).1 (by rw [e, map_zero])
    exact hz (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 hw))
  refine sizeLE_mono (sizeLE_resultant (a := a + 1) (fun k => sizeLE_mono (hsize hP k) a.le_succ)
    (fun k => ?_) _ _) (le_trans ?_ hs)
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C]
    refine sizeLE_sub ?_ (hsize hQ k)
    split_ifs
    exacts [sizeLE_mono (sizeLE_X _) ha, sizeLE_zero]
  have hd := natDegree_specialize_le (t := t) hP
  calc _ ≤ (a + a) * ((Fintype.card (Option σ) + 1) * (a + a)) + (a + a) * (a + a) := by gcongr
    _ = _ := by rw [Fintype.card_option]; ring

end MainClauses.AnabelianReciprocity.ProP.Bound.Approximate
