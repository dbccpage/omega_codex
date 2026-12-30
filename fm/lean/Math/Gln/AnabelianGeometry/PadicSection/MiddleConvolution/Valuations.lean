import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Tame

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Gauss
open scoped IntermediateField
open Polynomial

variable {K L : Type} [Field K] [Field L] [Algebra K L] {w w' : ValuationSubring L} {t : L}

theorem valuation_aeval (hw : ∀ a, algebraMap K L a ∈ w) (ht : t ∉ w) {P : K[X]} (hP : P ≠ 0) :
    w.valuation (aeval t P) = w.valuation t ^ P.natDegree := by
  have term {i} (hi : i ∈ P.support) :
      w.valuation (algebraMap K L (P.coeff i) * t ^ i) = w.valuation t ^ i := by
    rw [map_mul, Tame.valuation_eq_one _ hw (mem_support_iff.1 hi), one_mul, map_pow]
  have top := natDegree_mem_support_of_nonzero hP
  rw [aeval_def, eval₂_eq_sum, sum_def, w.valuation.map_sum_eq_of_lt top, term top]
  simp only [Finset.mem_sdiff, Finset.mem_singleton]
  rintro i ⟨hi, hne⟩
  rw [term hi, term top]
  exact pow_lt_pow_right₀ (not_le.1 (mt (w.valuation_le_one_iff t).1 ht))
    ((le_natDegree_of_mem_supp i hi).lt_of_ne hne)

theorem mem_iff_of_pole (hw : ∀ a, algebraMap K L a ∈ w) (hw' : ∀ a, algebraMap K L a ∈ w')
    (ht : t ∉ w) (ht' : t ∉ w') {x : L} (hx : x ∈ K⟮t⟯) : x ∈ w ↔ x ∈ w' := by
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K x).1 hx
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  have key {w : ValuationSubring L} (hw : ∀ a, algebraMap K L a ∈ w) (ht : t ∉ w) :
      aeval t P / aeval t Q ∈ w ↔ P.natDegree ≤ Q.natDegree := by
    have h := not_le.1 (mt (w.valuation_le_one_iff t).1 ht)
    rw [← w.valuation_le_one_iff, map_div₀, valuation_aeval hw ht hP, valuation_aeval hw ht hQ,
      div_le_one₀ (pow_pos (one_pos.trans h) _), pow_le_pow_iff_right₀ h]
  rw [key hw ht, key hw' ht']

theorem exists_pole {A : Type} [Field A] [IsAlgClosed A] (i : A →+* L) (ht : t ∉ i.range) :
    ∃ w : ValuationSubring L, (∀ a, i a ∈ w) ∧ t ∉ w := by
  let := i.toAlgebra
  have : IsIntegrallyClosedIn (integralClosure A L).toSubring L :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure A L) L)
  obtain ⟨w, hw, h⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure A L).toSubring) (x := t) fun h => ht <| minpoly.mem_range_of_degree_eq_one
      A t (IsAlgClosed.degree_eq_one_of_irreducible A (minpoly.irreducible h))
  exact ⟨w, fun a => hw ((integralClosure A L).algebraMap_mem a), h⟩

theorem exists_valuation_pow_eq (w : ValuationSubring L) (ht : IsAlgebraic K t) :
    ∃ (n : ℕ) (a : K), 0 < n ∧ w.valuation t ^ n = w.valuation (algebraMap K L a) := by
  rcases eq_or_ne t 0 with rfl | h0
  · exact ⟨1, 0, by simp⟩
  obtain ⟨P, hP, e⟩ := ht
  let u i := w.valuation (algebraMap K L (P.coeff i) * t ^ i)
  obtain ⟨i, j, hj, hij, h⟩ : ∃ i, ∃ j ∈ P.support, i < j ∧ u i = u j := by
    by_contra! h
    obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image u (support_nonempty.2 hP)
    apply_fun w.valuation at e
    rw [aeval_def, eval₂_eq_sum, sum_def, w.valuation.map_sum_eq_of_lt hj] at e
    · simp [h0, mem_support_iff.1 hj] at e
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    rintro i ⟨hi, hne⟩
    exact (hmax i hi).lt_of_ne ((lt_or_gt_of_ne hne).elim (h i j hj) fun l => (h j i hi l).symm)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hij.le
  refine ⟨n, P.coeff i / P.coeff (n + i), by omega, ?_⟩
  simp only [u, map_mul, map_pow, pow_add, ← mul_assoc] at h
  rw [map_div₀, map_div₀, mul_right_cancel₀ (by simp [h0]) h, mul_div_cancel_left₀]
  simpa using hj

theorem exists_residue_of_isAlgebraic {A : Type} [Field A] [IsAlgClosed A] (i : A →+* L)
    (hi : ∀ a, i a ∈ w)
    (hK : ∀ c, algebraMap K L c ∈ w → ∃ a, w.valuation (algebraMap K L c - i a) < 1)
    (ht : IsAlgebraic K t) (hw : t ∈ w) : ∃ a, w.valuation (t - i a) < 1 := by
  obtain ⟨P, hP, e⟩ := ht
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image
    (fun n => w.valuation (algebraMap K L (P.coeff n))) (support_nonempty.2 hP)
  choose! a ha using fun n hn => hK (P.coeff n / P.coeff j) <| (w.valuation_le_one_iff _).1 <| by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hmax n hn) zero_le
  let Q := ∑ n ∈ P.support, monomial n (a n)
  have hQ : Q ≠ 0 := fun h => by
    have : a j = 0 := by
      simpa [Q, coeff_monomial, mem_support_iff.1 hj] using congrArg (coeff · j) h
    simpa [this, mem_support_iff.1 hj] using ha j hj
  have small : w.valuation (Q.eval₂ i t) < 1 := by
    have : aeval t P / algebraMap K L (P.coeff j) - Q.eval₂ i t =
        ∑ n ∈ P.support, (algebraMap K L (P.coeff n / P.coeff j) - i (a n)) * t ^ n := by
      rw [aeval_def, eval₂_eq_sum, sum_def, Finset.sum_div, eval₂_finsetSum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [eval₂_monomial, map_div₀]
      ring
    rw [e, zero_div, zero_sub] at this
    rw [← Valuation.map_neg, this]
    refine w.valuation.map_sum_lt one_ne_zero fun n hn => ?_
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (pow_mem hw n))).trans_lt (ha n hn)
  by_contra! h
  rw [(IsAlgClosed.splits Q).eq_prod_roots, eval₂_mul, eval₂_C, map_mul,
    Tame.valuation_eq_one i hi (leadingCoeff_ne_zero.2 hQ), one_mul, eval₂_multiset_prod,
    map_multiset_prod, Multiset.map_map, Multiset.map_map] at small
  exact small.not_ge (Multiset.one_le_prod_of_one_le <|
    Multiset.forall_mem_map_iff.2 fun a _ => by simpa using h a)

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Gauss
