import Gln.ForMathlib.Height.Absolute
later_mathlib

open Module Function Real Height Matrix

namespace NumberField

variable {K ι κ α : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] [Finite ι] [Finite κ]

theorem absLogHeight_le_of_range_subset {x : ι → K} {y : κ → K}
    (hxy : ∀ i, x i = 0 ∨ ∃ j, x i = y j) : absLogHeight x ≤ absLogHeight y := by
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  have subset : Set.range x ⊆ Set.range (Sum.elim y (0 : Unit → F)) :=
    Set.range_subset_iff.2 fun i ↦ by simpa [eq_comm, or_comm] using hxy i
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 subset
  simp only [absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank]
  grw [logHeight_comp_le, logHeight_sumElim_zero_eq]

theorem absLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    absLogHeight (fun j ↦ x (f j)) ≤ absLogHeight x :=
  absLogHeight_le_of_range_subset fun j ↦ .inr ⟨f j, rfl⟩

theorem absLogHeight_le_affineLogHeight (x : ι → K) : absLogHeight x ≤ affineLogHeight x :=
  absLogHeight_comp_le some fun o : Option ι ↦ o.elim 1 x

theorem affineLogHeight_le_of_range_subset {x : ι → K} {y : κ → K}
    (hxy : ∀ i, x i = 0 ∨ ∃ j, x i = y j) : affineLogHeight x ≤ affineLogHeight y := by
  refine absLogHeight_le_of_range_subset ?_
  rintro (_ | i)
  · exact .inr ⟨none, rfl⟩
  · exact (hxy i).imp_right fun ⟨j, hj⟩ ↦ ⟨some j, hj⟩

theorem affineLogHeight_comp_le (f : κ → ι) (x : ι → K) :
    affineLogHeight (fun j ↦ x (f j)) ≤ affineLogHeight x :=
  affineLogHeight_le_of_range_subset fun j ↦ .inr ⟨f j, rfl⟩

theorem absLogHeight₁_le_affineLogHeight (x : ι → K) (i : ι) :
    absLogHeight₁ (x i) ≤ affineLogHeight x := by
  rw [absLogHeight₁_eq_affineLogHeight]
  exact affineLogHeight_comp_le _ x

@[simp] theorem affineLogHeight_zero : affineLogHeight (fun _ : ι ↦ (0 : K)) = 0 := by
  refine le_antisymm ?_ (affineLogHeight_nonneg _)
  rw [← absLogHeight₁_zero (K := K), absLogHeight₁_eq_affineLogHeight]
  exact affineLogHeight_le_of_range_subset fun _ ↦ .inl rfl

theorem affineLogHeight_div_le_absLogHeight (x : ι → K) (f : κ → ι) (j : ι) :
    affineLogHeight (fun k ↦ x (f k) / x j) ≤ absLogHeight x := by
  obtain hj | hj := eq_or_ne (x j) 0
  · simpa [hj] using absLogHeight_nonneg x
  · rw [absLogHeight_eq_affineLogHeight_div hj]
    exact affineLogHeight_comp_le f fun i ↦ x i / x j

theorem absLogHeight₁_div_le_absLogHeight (x : ι → K) (i j : ι) :
    absLogHeight₁ (x i / x j) ≤ absLogHeight x :=
  (absLogHeight₁_eq_affineLogHeight _).trans_le
    (affineLogHeight_div_le_absLogHeight x (fun _ ↦ i) j)

theorem exists_affineLogHeight_mul_le_absLogHeight (x : ι → K) :
    ∃ c : K, c ≠ 0 ∧ affineLogHeight (fun i ↦ c * x i) ≤ absLogHeight x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨1, one_ne_zero, by simp⟩
  · obtain ⟨j, hj⟩ := ne_iff.mp hx
    refine ⟨(x j)⁻¹, inv_ne_zero hj, ?_⟩
    simp only [absLogHeight_eq_affineLogHeight_div hj, div_eq_inv_mul, le_refl]

theorem absLogHeight_mul_le (x y : ι → K) :
    absLogHeight (fun i ↦ x i * y i) ≤ absLogHeight x + absLogHeight y := by
  obtain ⟨F, _, x, y, rfl, rfl⟩ := exists_numberField_map_eq₂ x y
  simp only [← IntermediateField.coe_mul, absLogHeight_coe, absLogHeight_eq_logHeight_div_finrank,
    ← add_div]
  gcongr
  exact logHeight_mul_le x y

theorem affineLogHeight_mul_le (x y : ι → K) :
    affineLogHeight (fun i ↦ x i * y i) ≤ affineLogHeight x + affineLogHeight y := by
  refine le_trans (le_of_eq (congrArg absLogHeight ?_)) (absLogHeight_mul_le _ _)
  ext (_ | i) <;> simp

theorem absLogHeight₁_mul_le (x y : K) :
    absLogHeight₁ (x * y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simp only [absLogHeight₁_eq_affineLogHeight]
  exact affineLogHeight_mul_le _ _

theorem absLogHeight₁_div_le (x y : K) :
    absLogHeight₁ (x / y) ≤ absLogHeight₁ x + absLogHeight₁ y := by
  simpa [div_eq_mul_inv] using absLogHeight₁_mul_le x y⁻¹

theorem absLogHeight_prod_le_sum (s : Finset α) (x : α → ι → K) :
    absLogHeight (fun i ↦ ∏ a ∈ s, x a i) ≤ ∑ a ∈ s, absLogHeight (x a) := by
  rw [← Finset.prod_fn]
  exact Finset.apply_prod_le_sum_apply s absLogHeight absLogHeight_one.le absLogHeight_mul_le

theorem affineLogHeight_sigma_le [Fintype α] {ι : α → Type*} [∀ a, Finite (ι a)]
    (x : ∀ a, ι a → K) :
    affineLogHeight (fun p : Σ a, ι a ↦ x p.1 p.2) ≤ ∑ a, affineLogHeight (x a) := by
  classical
  let factor : Option (Σ a, ι a) → ∀ a, Option (ι a)
    | none => fun _ ↦ none
    | some p => update (fun _ ↦ none) p.1 (some p.2)
  have product : ∀ o, o.elim 1 (fun p ↦ x p.1 p.2) = ∏ a, (factor o a).elim 1 (x a)
    | none => by simp [factor]
    | some ⟨a, i⟩ => by rw [Fintype.prod_eq_single a] <;> simp +contextual [factor]
  grw [affineLogHeight, funext product, absLogHeight_prod_le_sum]
  exact Finset.sum_le_sum fun a _ ↦ absLogHeight_comp_le (factor · a) fun o : Option (ι a) ↦ o.elim 1 (x a)

omit [Finite ι] in
theorem affineLogHeight_le_sum [Fintype ι] (x : ι → K) :
    affineLogHeight x ≤ ∑ i, absLogHeight₁ (x i) := by
  simp only [absLogHeight₁_eq_affineLogHeight]
  exact (affineLogHeight_comp_le (⟨·, 0⟩) _).trans
    (affineLogHeight_sigma_le fun i (_ : Fin 1) ↦ x i)

section Veronese

variable {D : ℕ}

theorem _root_.MvPolynomial.affineLogHeight_monomial_le {a : κ → ι →₀ ℕ}
    (hD : ∀ j, (a j).degree ≤ D) (x : ι → K) :
    affineLogHeight (fun j ↦ (a j).prod fun i (n : ℕ) ↦ x i ^ n) ≤ D * affineLogHeight x := by
  obtain ⟨F, _, x, rfl⟩ := exists_numberField_tuple_eq_coe x
  simp only [Finsupp.prod, ← IntermediateField.coe_pow, ← SubmonoidClass.coe_finsetProd,
    affineLogHeight_coe]
  have local_le (w : Place F) (M : ℝ) (hM : 1 ≤ M) (le : ∀ i, w.abs (x i) ≤ M) (j : κ) :
      w.abs (∏ i ∈ (a j).support, x i ^ a j i) ≤ M ^ D :=
    calc _ ≤ ∏ i ∈ (a j).support, M ^ a j i := by
          rw [map_prod]
          gcongr with i
          grw [map_pow, le]
      _ ≤ M ^ D := (Finset.prod_pow_eq_pow_sum ..).trans_le (pow_le_pow_right₀ hM (hD j))
  simpa using affineLogHeight_le_of_forall_place zero_le_one D (by simpa using local_le)

theorem affineLogHeight_powers_le (x : K) {n : ι → ℕ} (hn : ∀ i, n i ≤ D) :
    affineLogHeight (fun i ↦ x ^ n i) ≤ D * absLogHeight₁ x := by
  simpa [absLogHeight₁_eq_affineLogHeight] using MvPolynomial.affineLogHeight_monomial_le
    (a := fun i ↦ .single (0 : Fin 1) (n i)) (by simpa using hn) fun _ ↦ x

theorem absLogHeight_prod_pow_le [Fintype α] (x : α → K) {n : ι → α → ℕ} (hn : ∀ i a, n i a ≤ D) :
    absLogHeight (fun i ↦ ∏ a, x a ^ n i a) ≤ D * ∑ a, absLogHeight₁ (x a) := by
  grw [absLogHeight_prod_le_sum, Finset.mul_sum]
  gcongr with a
  grw [absLogHeight_le_affineLogHeight, affineLogHeight_powers_le (x a) (hn · a)]

end Veronese

section Sums

variable [Fintype α]

theorem affineLogHeight_sum_le (z : κ × α → K) :
    affineLogHeight (fun j ↦ ∑ a, z (j, a)) ≤ affineLogHeight z + log (Fintype.card α) := by
  obtain ⟨F, _, z, rfl⟩ := exists_numberField_tuple_eq_coe z
  simp only [← IntermediateField.coe_sum, affineLogHeight_coe]
  have local_le (w : Place F) (M : ℝ) (hM : 1 ≤ M) (le : ∀ p, w.abs (z p) ≤ M) (j : κ) :
      w.abs (∑ a, z (j, a)) ≤ Fintype.card α ^ w.arch * M :=
    w.abs_sum_le_card_pow_arch_mul (by positivity) fun a _ ↦ le (j, a)
  simpa [← log_of_nat_eq_posLog] using
    affineLogHeight_le_of_forall_place (Nat.cast_nonneg _) 1 (by simpa using local_le)

theorem absLogHeight_sum_le (z : κ × α → K) :
    absLogHeight (fun j ↦ ∑ a, z (j, a)) ≤ absLogHeight z + log (Fintype.card α) := by
  obtain ⟨c, hc, scaled_le⟩ := exists_affineLogHeight_mul_le_absLogHeight z
  calc _ = absLogHeight fun j ↦ ∑ a, c * z (j, a) := by
        simp only [← Finset.mul_sum, absLogHeight_const_mul _ hc]
    _ ≤ _ := by
        grw [absLogHeight_le_affineLogHeight, affineLogHeight_sum_le fun p ↦ c * z p, scaled_le]

theorem absLogHeight_mulVec_le (A : Matrix κ α K) (x : α → K) :
    absLogHeight (A.mulVec x) ≤
      log (Fintype.card α) + absLogHeight (fun p : κ × α ↦ A p.1 p.2) + absLogHeight x := by
  refine (absLogHeight_sum_le fun p : κ × α ↦ A p.1 p.2 * x p.2).trans ?_
  grw [absLogHeight_mul_le, absLogHeight_comp_le Prod.snd x]
  linarith

theorem absLogHeight₁_sum_le_affineLogHeight (x : α → K) :
    absLogHeight₁ (∑ a, x a) ≤ affineLogHeight x + log (Fintype.card α) := by
  grw [absLogHeight₁_eq_affineLogHeight, affineLogHeight_sum_le fun p : Fin 1 × α ↦ x p.2,
    affineLogHeight_comp_le Prod.snd x]

end Sums

theorem absLogHeight₁_add_le (x y : K) :
    absLogHeight₁ (x + y) ≤ absLogHeight₁ x + absLogHeight₁ y + log 2 := by
  simpa using (absLogHeight₁_sum_le_affineLogHeight ![x, y]).trans
    (add_le_add_left (affineLogHeight_le_sum _) _)

theorem absLogHeight₁_sub_le (x y : K) :
    absLogHeight₁ (x - y) ≤ absLogHeight₁ x + absLogHeight₁ y + log 2 := by
  simpa [sub_eq_add_neg] using absLogHeight₁_add_le x (-y)

end NumberField
