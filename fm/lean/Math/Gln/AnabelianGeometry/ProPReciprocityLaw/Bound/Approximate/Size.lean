import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximation

set_option autoImplicit false

open MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Approximate

variable {σ τ : Type} {a b : ℕ} {P Q : MvPolynomial σ ℤ}

theorem sizeLE_mono (hP : SizeLE a P) (h : a ≤ b) : SizeLE b P :=
  ⟨hP.1.trans h, fun μ => (hP.2 μ).trans (pow_le_pow_right₀ one_le_two h)⟩

theorem sizeLE_zero : SizeLE a (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem sizeLE_one : SizeLE 0 (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, fun μ => ?_⟩
  rw [coeff_one]
  split_ifs <;> simp

theorem sizeLE_X (i : σ) : SizeLE 1 (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, fun μ => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp

theorem sizeLE_neg (hP : SizeLE a P) : SizeLE a (-P) := by
  simpa [SizeLE] using hP

theorem sizeLE_sub (hP : SizeLE a P) (hQ : SizeLE a Q) : SizeLE (a + 1) (P - Q) := by
  refine ⟨(totalDegree_sub P Q).trans ((max_le hP.1 hQ.1).trans a.le_succ), fun μ => ?_⟩
  rw [coeff_sub, pow_succ]
  linarith [abs_sub (P.coeff μ) (Q.coeff μ), hP.2 μ, hQ.2 μ]

theorem sizeLE_sum {ι : Type} {S : Finset ι} {f : ι → MvPolynomial σ ℤ}
    (hf : ∀ i ∈ S, SizeLE a (f i)) (hS : S.card ≤ 2 ^ b) : SizeLE (a + b) (∑ i ∈ S, f i) := by
  refine ⟨totalDegree_finsetSum_le fun i hi => (hf i hi).1.trans (by omega), fun μ => ?_⟩
  rw [coeff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2 μ).trans ?_)
  rw [nsmul_eq_mul, pow_add, mul_comm]
  gcongr
  exact_mod_cast hS

theorem apply_le_of_sizeLE (hP : SizeLE a P) {μ : σ →₀ ℕ} (hμ : μ ∈ P.support) (i : σ) :
    μ i ≤ a :=
  (monomial_le_degreeOf i hμ).trans ((degreeOf_le_totalDegree P i).trans hP.1)

theorem sizeLE_rename (hP : SizeLE a P) {f : σ → τ} (hf : f.Injective) :
    SizeLE a (rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, fun μ => ?_⟩
  by_cases h : (rename f P).coeff μ = 0
  · simp [h]
  obtain ⟨ν, rfl, -⟩ := coeff_rename_ne_zero f P μ h
  rw [coeff_rename_mapDomain f hf]
  exact hP.2 ν

theorem sizeLE_coeff {P : MvPolynomial (Option σ) ℤ} (hP : SizeLE a P) (k : ℕ) :
    SizeLE a ((optionEquivLeft ℤ σ P).coeff k) :=
  ⟨(totalDegree_coeff_optionEquivLeft_le _ _ P k).trans hP.1, fun μ => by
    rw [optionEquivLeft_coeff_coeff]; exact hP.2 _⟩

theorem sizeLE_iterate_pderiv (hP : SizeLE a P) (i : σ) (k : ℕ) :
    SizeLE (a + k * a) ((pderiv i)^[k] P) := by
  suffices h : ((pderiv i)^[k] P).totalDegree ≤ a ∧
      ∀ μ, |((pderiv i)^[k] P).coeff μ| ≤ 2 ^ (a + k * a) from ⟨h.1.trans (by omega), h.2⟩
  induction k with
  | zero => simpa [SizeLE] using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    generalize (pderiv i)^[k] P = Q at ih
    refine ⟨Finset.sup_le fun μ hμ => ?_, fun μ => ?_⟩
    · rw [mem_support_iff, coeff_pderiv] at hμ
      have := (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hμ))).trans ih.1
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl] at this
      omega
    rw [coeff_pderiv]
    by_cases h : Q.coeff (μ + Finsupp.single i 1) = 0
    · simp [h]
    have hμ : μ i + 1 ≤ a := by
      simpa using (monomial_le_degreeOf i (mem_support_iff.2 h)).trans
        ((degreeOf_le_totalDegree Q i).trans ih.1)
    rw [abs_mul, add_one_mul, ← add_assoc, pow_add]
    refine mul_le_mul (ih.2 _) ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hμ.trans Nat.lt_two_pow_self.le

variable [Fintype σ]

theorem card_support_le (hP : SizeLE a P) : P.support.card ≤ 2 ^ (a * Fintype.card σ) := by
  classical
  calc P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (2 ^ a)).card :=
        Finset.card_le_card_of_injOn (fun μ => ⇑μ) (fun μ hμ => Fintype.mem_piFinset.2 fun i =>
          Finset.mem_range.2 ((apply_le_of_sizeLE hP hμ i).trans_lt Nat.lt_two_pow_self))
          DFunLike.coe_injective.injOn
    _ = _ := by simp [pow_mul]

theorem sizeLE_mul (hP : SizeLE a P) (hQ : SizeLE b Q) :
    SizeLE ((Fintype.card σ + 1) * a + b) (P * Q) := by
  classical
  rw [P.as_sum, Finset.sum_mul]
  refine sizeLE_mono (sizeLE_sum (a := a + b) (fun ν hν => ⟨?_, fun μ => ?_⟩)
    (card_support_le hP)) (le_of_eq (by ring))
  · exact (totalDegree_mul _ _).trans
      (add_le_add ((totalDegree_monomial_le _ _).trans ((le_totalDegree hν).trans hP.1)) hQ.1)
  rw [coeff_monomial_mul']
  split_ifs
  · rw [abs_mul, pow_add]
    exact mul_le_mul (hP.2 _) (hQ.2 _) (abs_nonneg _) (by positivity)
  · simp

theorem sizeLE_prod {ι : Type} (S : Finset ι) {f : ι → MvPolynomial σ ℤ}
    (hf : ∀ i, SizeLE a (f i)) :
    SizeLE (S.card * ((Fintype.card σ + 1) * a)) (∏ i ∈ S, f i) := by
  induction S using Finset.cons_induction with
  | empty => simpa using sizeLE_one
  | cons i S hi ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact sizeLE_mono (sizeLE_mul (hf i) ih) (le_of_eq (by ring))

theorem sizeLE_det {k : ℕ} {M : Matrix (Fin k) (Fin k) (MvPolynomial σ ℤ)}
    (hM : ∀ i j, SizeLE a (M i j)) : SizeLE (k * ((Fintype.card σ + 1) * a) + k * k) M.det := by
  rw [Matrix.det_apply]
  refine sizeLE_sum (fun π _ => ?_) ?_
  · have h := sizeLE_prod Finset.univ fun i => hM (π i) i
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e | e
    · simpa [e] using h
    · simpa [e] using sizeLE_neg h
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, pow_mul]
    exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)

theorem sizeLE_resultant {f g : Polynomial (MvPolynomial σ ℤ)} (hf : ∀ k, SizeLE a (f.coeff k))
    (hg : ∀ k, SizeLE a (g.coeff k)) (d e : ℕ) :
    SizeLE ((d + e) * ((Fintype.card σ + 1) * a) + (d + e) * (d + e)) (f.resultant g d e) := by
  refine sizeLE_det fun i j => ?_
  induction j using Fin.addCases <;>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs
  exacts [hg _, sizeLE_zero, hf _, sizeLE_zero]

end MainClauses.AnabelianReciprocity.ProP.Bound.Approximate
