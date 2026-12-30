import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.IndexPLemmas

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful

open Polynomial

noncomputable section

variable {F : Type} [NormedField F] [IsUltrametricDist F]

def coeffsNormLe (P : F[X]) (M : ℝ) : Prop := ∀ n, ‖P.coeff n‖ ≤ M

theorem coeffsNormLe_mul {P Q : F[X]} {M1 M2 : ℝ} (hP : coeffsNormLe P M1) (hQ : coeffsNormLe Q M2)
    (h1 : 0 ≤ M1) (h2 : 0 ≤ M2) : coeffsNormLe (P * Q) (M1 * M2) := by
  intro n
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul (hP _) (hQ _) (norm_nonneg _) h1

theorem coeffsNormLe_prod {ι : Type} (s : Finset ι) (f : ι → F[X]) {R : ℝ} (hR : 1 ≤ R)
    (hf : ∀ i ∈ s, coeffsNormLe (f i) R) : coeffsNormLe (∏ i ∈ s, f i) (R ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro n
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact coeffsNormLe_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))) (by linarith) (by positivity)

theorem coeffsNormLe_sum {ι : Type} (s : Finset ι) (f : ι → F[X]) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, coeffsNormLe (f i) M) : coeffsNormLe (∑ i ∈ s, f i) M := by
  intro n
  rw [finsetSum_coeff]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM (fun i hi => hf i hi n)

theorem coeffsNormLe_C_mul {P : F[X]} {M : ℝ} (a : F) (hP : coeffsNormLe P M) :
    coeffsNormLe (C a * P) (‖a‖ * M) := by
  intro n
  rw [coeff_C_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hP n) (norm_nonneg _)

theorem coeffsNormLe_mono {P : F[X]} {M M' : ℝ} (hP : coeffsNormLe P M) (h : M ≤ M') : coeffsNormLe P M' :=
  fun n => (hP n).trans h

theorem coeffsNormLe_basisDivisor {x y : F} {R : ℝ} (hR : 1 ≤ R) (hxy : ‖x - y‖ = 1) (hy : ‖y‖ ≤ R) :
    coeffsNormLe (Lagrange.basisDivisor x y) R := by
  unfold Lagrange.basisDivisor
  have h := coeffsNormLe_C_mul (x - y)⁻¹ (P := X - C y) (M := R) (by
    intro n
    rw [coeff_sub, coeff_X, coeff_C]
    by_cases h1 : n = 1
    · subst h1; simp; linarith
    · by_cases h0 : n = 0
      · subst h0; simp [hy]
      · rw [if_neg (Ne.symm h1), if_neg h0, sub_zero, norm_zero]; linarith)
  rwa [norm_inv, hxy, inv_one, one_mul] at h

theorem lagrange_interpolate_coeff_bound_degree_eval {n : ℕ} (t v : ℕ → F) {R V : ℝ} (hR : 1 ≤ R) (hV : 0 ≤ V)
    (ht : ∀ j < n, ‖t j‖ ≤ R) (hd : ∀ j < n, ∀ k < n, j ≠ k → ‖t j - t k‖ = 1)
    (hv : ∀ j < n, ‖v j‖ ≤ V) :
    coeffsNormLe (Lagrange.interpolate (Finset.range n) t v) (V * R ^ n) ∧
      (Lagrange.interpolate (Finset.range n) t v).degree < n ∧
      ∀ j < n, (Lagrange.interpolate (Finset.range n) t v).eval (t j) = v j := by
  have hinj : Set.InjOn t (Finset.range n : Set ℕ) := by
    intro j hj k hk he
    by_contra hne
    have := hd j (Finset.mem_range.1 hj) k (Finset.mem_range.1 hk) hne
    rw [he, sub_self, norm_zero] at this
    exact zero_ne_one this
  refine ⟨?_, ?_, fun j hj => Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_range.2 hj)⟩
  · rw [Lagrange.interpolate_apply]
    refine coeffsNormLe_sum _ _ (by positivity) (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have hb : coeffsNormLe (Lagrange.basis (Finset.range n) t i) (R ^ n) := by
      unfold Lagrange.basis
      have := coeffsNormLe_prod ((Finset.range n).erase i)
        (fun j => Lagrange.basisDivisor (t i) (t j)) hR (fun j hj => by
          have hj' := Finset.mem_erase.1 hj
          exact coeffsNormLe_basisDivisor hR (hd i hi' j (Finset.mem_range.1 hj'.2) (Ne.symm hj'.1))
            (ht j (Finset.mem_range.1 hj'.2)))
      refine coeffsNormLe_mono this (pow_le_pow_right₀ hR ?_)
      exact (Finset.card_erase_le).trans (by rw [Finset.card_range])
    have := coeffsNormLe_C_mul (v i) hb
    exact coeffsNormLe_mono this (mul_le_mul_of_nonneg_right (hv i hi') (by positivity))
  · have := Lagrange.degree_interpolate_lt (r := v) hinj
    rwa [Finset.card_range] at this

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
