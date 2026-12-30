import Gln.ForMathlib.NumberTheory.SphericalFunctions.CauchyExpand
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ForMathlib.NumberTheory.SphericalFunctions.HallLittlewood

open Finset MvPolynomial

noncomputable section

namespace Science.SphericalFunctions

variable {A : Type*} [CommRing A] {n : ℕ}

private theorem eq_mul_of_triangular_of_symm {ι L : Type*} [Fintype ι] [LinearOrder L]
    {key : ι → L} (hk : Function.Injective key) {p a : ι → ι → A}
    (hp : ∀ l b, p l b ≠ 0 → key b ≤ key l) (hp₁ : ∀ l, p l l = 1)
    (ha : ∀ b l, a b l ≠ 0 → key b ≤ key l)
    (hs : ∀ b b', ∑ l, a b l * p l b' = ∑ l, a b' l * p l b) (b l : ι) :
    a b l = p l b * a l l := by
  let _ : LinearOrder ι := LinearOrder.lift' key hk
  let U : Matrix ι ι A := (Matrix.of p).transpose
  have hU : U.BlockTriangular id := fun i j h => by
    by_contra hne
    exact not_le.2 h (hp j i hne)
  have hA : (Matrix.of a).BlockTriangular id := fun i j h => by
    by_contra hne
    exact not_le.2 h (ha i j hne)
  have hdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    exact prod_eq_one fun i _ => hp₁ i
  have hu : IsUnit U.det := hdet ▸ isUnit_one
  let _ := U.invertibleOfIsUnitDet hu
  have hc := (Matrix.blockTriangular_inv_of_blockTriangular hU).mul hA
  set c := U⁻¹ * Matrix.of a with hc'
  have h1 : Matrix.of a = U * c := by rw [hc', Matrix.mul_inv_cancel_left_of_invertible]
  have h2 : (U * c * U.transpose).transpose = U * c * U.transpose := by
    rw [← h1]
    ext i j
    exact hs j i
  have h3 : c.transpose = c := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc] at h2
    have h4 := congrArg (fun M => U⁻¹ * (M * (U.transpose)⁻¹)) h2
    simpa only [Matrix.mul_inv_cancel_right_of_invertible,
      Matrix.inv_mul_cancel_left_of_invertible] using h4
  have h5 (i j : ι) : a i j = p j i * c j j := by
    have := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply, sum_eq_single j (fun k _ hkj => ?_) (by simp)] at this
    · exact this
    rcases lt_or_gt_of_ne hkj with h | h
    · rw [← h3, Matrix.transpose_apply, hc h, mul_zero]
    · rw [hc h, mul_zero]
  rw [h5 b l, h5 l l, hp₁, one_mul]

private theorem pow_mul_qFactorial (t : A) (m : ℕ) :
    (1 - t) ^ m * qFactorial t m = ∏ i ∈ range m, (1 - t ^ (i + 1)) := by
  rw [qFactorial, ← card_range m, ← prod_const, card_range, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => mul_neg_geom_sum t (i + 1)

private theorem prod_mul_stabilizerFactor [IsDomain A] {t : A} (ht : 1 - t ≠ 0) {l : Fin n → ℕ}
    (hl : Antitone l) :
    (∏ i : Fin n, if l i = 0 then 1 else 1 - t ^ (n - i)) * stabilizerFactor t l =
      qFactorial t n * tupleB t l := by
  apply mul_left_cancel₀ (pow_ne_zero n ht)
  have h1 : (1 - t) ^ n * stabilizerFactor t l =
      (∏ i ∈ range #{i | l i = 0}, (1 - t ^ (i + 1))) * tupleB t l := by
    have hn : n = ∑ k ∈ univ.image l, #{i | l i = k} := by
      simpa using card_eq_sum_card_image l univ
    have : (1 - t) ^ n = ∏ k ∈ univ.image l, (1 - t) ^ #{i | l i = k} := by
      rw [prod_pow_eq_pow_sum, ← hn]
    rw [this, stabilizerFactor, ← prod_mul_distrib, tupleB]
    simp only [pow_mul_qFactorial]
    by_cases h0 : 0 ∈ univ.image l
    · rw [← mul_prod_erase _ _ h0]
    · have : #{i | l i = 0} = 0 := by simpa using h0
      rw [erase_eq_of_notMem h0, this, prod_range_zero, one_mul]
  set k := #{i | 0 < l i} with hk
  have hk' : k + #{i | l i = 0} = n := by
    simpa [hk, pos_iff_ne_zero, add_comm] using
      card_filter_add_card_filter_not (s := univ) fun i => l i = 0
  have h2 : (∏ i : Fin n, if l i = 0 then 1 else 1 - t ^ (n - i)) =
      ∏ i ∈ range k, (1 - t ^ (n - i)) := by
    rw [← prod_subset (range_subset_range.2 (by omega : k ≤ n)) (f := fun i =>
      if i < k then 1 - t ^ (n - i) else 1) (by simp +contextual) |>.symm.trans
        (prod_congr rfl fun i hi => if_pos (mem_range.1 hi)), prod_range]
    refine prod_congr rfl fun i _ => ?_
    simp only [hk, Tuple.lt_card_gt_iff_apply_gt_of_antitone hl]
    simp only [pos_iff_ne_zero, ite_not]
  rw [mul_left_comm, h1, ← mul_assoc, ← mul_assoc, pow_mul_qFactorial, h2]
  congr 1
  generalize #{i | l i = 0} = z at hk'
  rw [← hk', add_comm k z, prod_range_add, mul_comm, ← prod_range_reflect _ k]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  congr 2
  omega

private theorem coeff_prod_qPoly_symm (t : A) {α β : Fin n →₀ ℕ} (h : ∑ i, α i = ∑ i, β i) :
    coeff β (∏ j, qPoly n t (α j)) = coeff α (∏ j, qPoly n t (β j)) := by
  have h1 := coeff_prod_prod_factorSeries (C (C t))
    (fun i : Fin n => (C (X i) : MvPolynomial (Fin n) (MvPolynomial (Fin n) A))) X (∑ i, α i)
  have h2 := coeff_prod_prod_factorSeries (C (C t)) X
    (fun i : Fin n => (C (X i) : MvPolynomial (Fin n) (MvPolynomial (Fin n) A))) (∑ i, α i)
  rw [prod_comm] at h2
  simp only [mul_comm (X _ : MvPolynomial (Fin n) (MvPolynomial (Fin n) A))] at h2
  rw [h1] at h2
  have e1 (s : ℕ) : qValue (C (C t))
      (fun i : Fin n => (C (X i) : MvPolynomial (Fin n) (MvPolynomial (Fin n) A))) s = C (qPoly n t s) :=
    (map_qValue C _ _ _).symm
  have e2 (s : ℕ) : qValue (C (C t)) X s =
      (map C (qPoly n t s) : MvPolynomial (Fin n) (MvPolynomial (Fin n) A)) := by
    simp [qPoly, map_qValue]
  have h3 := congrArg (fun p => coeff β (coeff α p)) h2
  simp only [e1, e2, ← map_prod, ← map_pow, prod_X_pow_eq_monomial_equiv,
    Finsupp.equivFunOnFinite_symm_coe, coeff_sum, coeff_C_mul,
    mul_comm _ (C _ : MvPolynomial (Fin n) (MvPolynomial (Fin n) A)), coeff_map,
    mul_comm _ (C _ : MvPolynomial (Fin n) A), coeff_monomial, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_finsuppAntidiag, subset_univ, and_true,
    h, if_true] at h3
  exact h3

theorem mem_partitions {d : ℕ} {l : Fin n → ℕ} :
    l ∈ partitions n d ↔ ∑ i, l i = d ∧ Antitone l := by
  simp [partitions]

private theorem exists_prod_qPoly_eq [IsDomain A] [CharZero A] {t : A} (ht : 1 - t ≠ 0) {d : ℕ}
    (μ : partitions n d) : ∃ a : partitions n d → A, (∀ l, a l ≠ 0 → toLex μ.1 ≤ toLex l.1) ∧
      a μ = qFactorial t n * tupleB t μ.1 ∧
      C (qFactorial t n) * ∏ i, qPoly n t (μ.1 i) = ∑ l, a l • hallLittlewood t l.1 := by
  obtain ⟨hd, hμ⟩ := mem_partitions.1 μ.2
  have h := prod_qPoly_sub_mem t μ.1
  rw [symmetrize_prod_X_pow t hμ, ← smul_eq_C_mul (hallLittlewood _ _), smul_smul,
    prod_mul_stabilizerFactor ht hμ, hd] at h
  have key : ∀ f ∈ symmetrizeSpan t d fun κ => toLex μ.1 < toLex κ,
      ∃ a : partitions n d → A, (∀ l, a l ≠ 0 → toLex μ.1 < toLex l.1) ∧
        f = ∑ l, a l • hallLittlewood t l.1 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨κ, ⟨h₁, h₂, h₃⟩, rfl⟩ := hf
      refine ⟨Pi.single ⟨κ, mem_partitions.2 ⟨h₂, h₁⟩⟩ (stabilizerFactor t κ), fun l hl => ?_, ?_⟩
      · obtain rfl : l = ⟨κ, mem_partitions.2 ⟨h₂, h₁⟩⟩ := by
          by_contra hne
          exact hl (Pi.single_eq_of_ne hne _)
        exact h₃
      · simp [Pi.single_apply, symmetrize_prod_X_pow t h₁, smul_eq_C_mul]
    | zero => exact ⟨0, by simp, by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨a, ha, rfl⟩ := hf
      obtain ⟨b, hb, rfl⟩ := hg
      refine ⟨a + b, fun l hl => ?_, by simp [add_smul, sum_add_distrib]⟩
      by_cases h : a l = 0
      · exact hb l (by simpa [h] using hl)
      · exact ha l h
    | smul c f _ hf =>
      obtain ⟨a, ha, rfl⟩ := hf
      exact ⟨c • a, fun l hl => ha l (right_ne_zero_of_mul hl), by simp [smul_sum, smul_smul]⟩
  obtain ⟨a, ha, he⟩ := key _ h
  have h0 : a μ = 0 := by
    by_contra hne
    exact lt_irrefl _ (ha μ hne)
  refine ⟨a + Pi.single μ (qFactorial t n * tupleB t μ.1), fun l hl => ?_, by simp [h0], ?_⟩
  · by_cases hlμ : l = μ
    · rw [hlμ]
    · exact (ha l (by simpa [Pi.single_eq_of_ne hlμ] using hl)).le
  · rw [sub_eq_iff_eq_add.1 he]
    simp [add_smul, sum_add_distrib, Pi.single_apply]

private theorem prod_qPoly_eq_sum [IsDomain A] [CharZero A] {t : A} (ht : 1 - t ≠ 0)
    (hv : qFactorial t n ≠ 0) {d : ℕ} (α : Fin n →₀ ℕ) (hα : ∑ i, α i = d) :
    ∏ i, qPoly n t (α i) =
      ∑ l ∈ partitions n d, (coeff α (hallLittlewood t l) * tupleB t l) • hallLittlewood t l := by
  choose a ha₁ ha₂ ha₃ using exists_prod_qPoly_eq (n := n) (d := d) ht
  have key := eq_mul_of_triangular_of_symm (ι := partitions n d) (key := fun l => toLex l.1)
    (fun _ _ h => Subtype.ext (toLex.injective h))
    (p := fun l b => coeff (Finsupp.equivFunOnFinite.symm b.1) (hallLittlewood t l.1)) (a := a)
    (fun l b h => toLex_le_of_coeff_hallLittlewood t (mem_partitions.1 l.2).2 h)
    (fun l => coeff_hallLittlewood_self t (mem_partitions.1 l.2).2) ha₁ (fun b b' => by
      have h1 := congrArg (coeff (Finsupp.equivFunOnFinite.symm b'.1)) (ha₃ b)
      have h2 := congrArg (coeff (Finsupp.equivFunOnFinite.symm b.1)) (ha₃ b')
      simp only [CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_smul, smul_eq_mul, CompatibilityTheory.MvPolynomial.coeff_C_mul] at h1 h2
      rw [← h1, ← h2]
      congr 1
      exact coeff_prod_qPoly_symm t (α := Finsupp.equivFunOnFinite.symm b.1)
        (β := Finsupp.equivFunOnFinite.symm b'.1)
        ((mem_partitions.1 b.2).1.trans (mem_partitions.1 b'.2).1.symm))
  let w : Equiv.Perm (Fin n) := Fin.revPerm.trans (Tuple.sort α)
  have hw : α ∘ w ∈ partitions n d := mem_partitions.2 ⟨(Equiv.sum_comp w α).trans hα,
    (Tuple.monotone_sort α).comp_antitone Fin.rev_anti⟩
  have h := ha₃ ⟨_, hw⟩
  simp only [Function.comp_apply] at h
  rw [Equiv.prod_comp w fun i => qPoly n t (α i)] at h
  apply mul_left_cancel₀ (C_ne_zero.2 hv)
  rw [h, mul_sum, ← sum_coe_sort (partitions n d)]
  refine sum_congr rfl fun l _ => ?_
  have hc : coeff (Finsupp.equivFunOnFinite.symm (α ∘ w)) (hallLittlewood t l.1) =
      coeff α (hallLittlewood t l.1) := by
    rw [← CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain w w.injective,
      hallLittlewood_isSymmetric t (mem_partitions.1 l.2).2 w]
    congr 1
    ext i
    simp [Finsupp.mapDomain_equiv_apply]
  rw [key, ha₂, hc, ← smul_eq_C_mul, smul_smul]
  congr 1
  ring

theorem coeff_prod_prod_eq_sum_partitions (t : A) (x y : Fin n → A) (d : ℕ) :
    PowerSeries.coeff d (∏ i, ∏ j, factorSeries t (x i * y j)) =
      ∑ l ∈ partitions n d,
        eval x (hallLittlewood t l) * (tupleB t l * eval y (hallLittlewood t l)) := by
  let φ := (Polynomial.aeval t : Polynomial ℤ →ₐ[ℤ] A).toRingHom
  have hφ : φ Polynomial.X = t := Polynomial.aeval_X t
  have h0 (p : Polynomial ℤ) (h : p.eval 0 = 1) : p ≠ 0 := by
    rintro rfl
    simp at h
  have key (α : Fin n →₀ ℕ) (hα : ∑ i, α i = d) : ∏ j, qValue t x (α j) =
      ∑ l ∈ partitions n d, coeff α (hallLittlewood t l) * tupleB t l *
        eval x (hallLittlewood t l) := by
    have h := congrArg (fun p => eval x (map φ p)) (prod_qPoly_eq_sum (t := Polynomial.X)
      (h0 _ (by simp)) (h0 _ (by simp [qFactorial, Polynomial.eval_prod])) α hα)
    simp only [map_prod, map_sum, smul_eq_C_mul, map_mul, map_C, eval_C, ← coeff_map,
      map_hallLittlewood, hφ, qPoly, map_qValue, map_X, eval_X] at h
    rw [h]
    simp [tupleB, hφ]
  rw [coeff_prod_prod_factorSeries,
    sum_congr rfl fun α hα => by rw [key α (mem_finsuppAntidiag.1 hα).1, sum_mul], sum_comm]
  refine sum_congr rfl fun l hl => ?_
  obtain ⟨hd, hl⟩ := mem_partitions.1 hl
  rw [eval_eq' y, sum_subset (s₁ := (hallLittlewood t l).support) (s₂ := finsuppAntidiag univ d), mul_sum, mul_sum]
  · exact sum_congr rfl fun α _ => by ring
  · intro α hα
    have := hallLittlewood_isHomogeneous t hl (mem_support_iff.1 hα)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [mem_finsuppAntidiag, hd] using this
  · intro α _ hα
    rw [notMem_support_iff.1 hα, zero_mul]

end Science.SphericalFunctions
