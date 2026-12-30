import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.GaussNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.OrthonormalBases.TraceNormsKey

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

def polynomialGaussNorm (Q : Polynomial CC) : ℝ := ⨆ i, ‖Q.coeff i‖

def isGaussElementOver (K : Subfield CC) (s : CC) : Prop :=
  ∀ Q : Polynomial CC, (∀ i, Q.coeff i ∈ K) → ‖Q.eval s‖ = polynomialGaussNorm Q

theorem gh_ne {a b : CC} (h : ‖b - a‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max a (b - a)
    rw [add_sub_cancel] at this
    exact this.trans (max_le le_rfl h.le)
  · have := IsUltrametricDist.norm_add_le_max b (a - b)
    rw [add_sub_cancel] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact h1
    · rw [norm_sub_rev] at h1; exact absurd h1 (not_le.2 h)

theorem bddAbove_range_norm_polynomial_coeff (Q : Polynomial CC) : BddAbove (Set.range fun i => ‖Q.coeff i‖) := by
  classical
  refine ⟨∑ i ∈ Q.support, ‖Q.coeff i‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  by_cases hi : i ∈ Q.support
  · exact Finset.single_le_sum (f := fun i => ‖Q.coeff i‖) (fun _ _ => norm_nonneg _) hi
  · show ‖Q.coeff i‖ ≤ _
    rw [Polynomial.notMem_support_iff.1 hi, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem norm_coeff_le_polynomialGaussNorm (Q : Polynomial CC) (i : ℕ) : ‖Q.coeff i‖ ≤ polynomialGaussNorm Q := le_ciSup (bddAbove_range_norm_polynomial_coeff Q) i

theorem polynomialGaussNorm_nonneg (Q : Polynomial CC) : 0 ≤ polynomialGaussNorm Q := (norm_nonneg _).trans (norm_coeff_le_polynomialGaussNorm Q 0)

theorem polynomialGaussNorm_le_of_coeff_le (Q : Polynomial CC) {r : ℝ} (h : ∀ i, ‖Q.coeff i‖ ≤ r) : polynomialGaussNorm Q ≤ r := ciSup_le h

theorem exists_norm_coeff_eq_polynomial_gaussNorm (Q : Polynomial CC) : ∃ i, ‖Q.coeff i‖ = polynomialGaussNorm Q := by
  classical
  rcases Q.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, le_antisymm (norm_coeff_le_polynomialGaussNorm Q 0) (polynomialGaussNorm_le_of_coeff_le Q fun i => ?_)⟩
    rw [Polynomial.support_eq_empty.1 h]; simp
  · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image Q.support (fun i => ‖Q.coeff i‖) h
    refine ⟨i0, le_antisymm (norm_coeff_le_polynomialGaussNorm Q i0) (polynomialGaussNorm_le_of_coeff_le Q fun i => ?_)⟩
    by_cases hi : i ∈ Q.support
    · exact hmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi, norm_zero]; exact norm_nonneg _

theorem norm_eval_le_polynomialGaussNorm (Q : Polynomial CC) {s : CC} (hs : ‖s‖ ≤ 1) : ‖Q.eval s‖ ≤ polynomialGaussNorm Q := by
  rw [Polynomial.eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (polynomialGaussNorm_nonneg Q) fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)).trans (norm_coeff_le_polynomialGaussNorm Q i)

theorem polynomialGaussNorm_mul_le (P Q : Polynomial CC) : polynomialGaussNorm (P * Q) ≤ polynomialGaussNorm P * polynomialGaussNorm Q := by
  refine polynomialGaussNorm_le_of_coeff_le _ fun n => ?_
  rw [Polynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (polynomialGaussNorm_nonneg P) (polynomialGaussNorm_nonneg Q)) fun x _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_coeff_le_polynomialGaussNorm P _) (norm_coeff_le_polynomialGaussNorm Q _) (norm_nonneg _) (polynomialGaussNorm_nonneg P)

theorem polynomialGaussNorm_one_le : polynomialGaussNorm (1 : Polynomial CC) ≤ 1 :=
  polynomialGaussNorm_le_of_coeff_le _ fun i => by rw [Polynomial.coeff_one]; split_ifs <;> simp

theorem polynomialGaussNorm_C_le (a : CC) : polynomialGaussNorm (C a) ≤ ‖a‖ :=
  polynomialGaussNorm_le_of_coeff_le _ fun i => by rw [Polynomial.coeff_C]; split_ifs <;> simp

theorem polynomialGaussNorm_X_sub_C_le (c : CC) : polynomialGaussNorm (X - C c) ≤ max 1 ‖c‖ := by
  refine polynomialGaussNorm_le_of_coeff_le _ fun i => ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases i with _ | _ | i
  · simp
  · simp
  · simp

theorem gn1_mprod (m : Multiset (Polynomial CC)) :
    polynomialGaussNorm m.prod ≤ (m.map polynomialGaussNorm).prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using polynomialGaussNorm_one_le
  | cons a m ih =>
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact (polynomialGaussNorm_mul_le a m.prod).trans (mul_le_mul_of_nonneg_left ih (polynomialGaussNorm_nonneg a))

theorem norm_multiset_prod_eq_prod_norm (m : Multiset CC) : ‖m.prod‖ = (m.map (‖·‖)).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

theorem multiset_map_prod_nonneg_and_le_one (m : Multiset CC) (f : CC → ℝ) (h : ∀ x ∈ m, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (m.map f).prod ∧ (m.map f).prod ≤ 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ha := h a (Multiset.mem_cons_self a m)
    have hm := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    exact ⟨mul_nonneg ha.1 hm.1, mul_le_one₀ ha.2 hm.1 hm.2⟩

theorem norm_eq_one_of_isGaussElementOver {K : Subfield CC} {s : CC} (h : isGaussElementOver K s) : ‖s‖ = 1 := by
  have hX : ∀ i, (X : Polynomial CC).coeff i ∈ K := fun i => by
    rw [Polynomial.coeff_X]; split_ifs
    · exact one_mem K
    · exact zero_mem K
  have := h X hX
  rw [Polynomial.eval_X] at this
  rw [this]
  refine le_antisymm (polynomialGaussNorm_le_of_coeff_le _ fun i => ?_) ?_
  · rw [Polynomial.coeff_X]; split_ifs <;> simp
  · have := norm_coeff_le_polynomialGaussNorm (X : Polynomial CC) 1
    rwa [Polynomial.coeff_X_one, norm_one] at this

end AbsoluteGrothendieck.W71.GaussFamilies
