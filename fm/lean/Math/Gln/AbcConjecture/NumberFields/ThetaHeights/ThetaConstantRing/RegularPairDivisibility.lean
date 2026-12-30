module

public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.Depth

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

variable {A : Type} [CommRing A] {a b : A}

private lemma dvd_of_dvd_mul_left_of_regular (hb : IsSMulRegular (A ⧸ Ideal.span {a}) b)
    {x : A} (h : a ∣ b * x) : a ∣ x := by
  rw [← Ideal.Quotient.eq_zero_iff_dvd] at h ⊢
  refine hb ?_
  simpa [Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using h

private lemma exists_eq_pow_mul_of_mul_eq (ha : IsSMulRegular A a)
    (hb : IsSMulRegular (A ⧸ Ideal.span {a}) b) (m : ℕ) {x y : A} (h : b * x = a ^ m * y) :
    ∃ t, x = a ^ m * t := by
  induction m generalizing x y with
  | zero => exact ⟨x, by simp⟩
  | succ m ih =>
    obtain ⟨x', rfl⟩ := dvd_of_dvd_mul_left_of_regular hb ⟨a ^ m * y, by rw [h, pow_succ']; ring⟩
    have hx' : b * x' = a ^ m * y := ha <| by
      simp only [smul_eq_mul]
      rw [pow_succ'] at h
      linear_combination h
    obtain ⟨t, rfl⟩ := ih hx'
    exact ⟨t, by ring⟩

private lemma exists_eq_pow_mul_of_pow_mul_eq (ha : IsSMulRegular A a)
    (hb : IsSMulRegular (A ⧸ Ideal.span {a}) b) (m n : ℕ) {u v : A}
    (h : b ^ n * u = a ^ m * v) : ∃ t, u = a ^ m * t := by
  induction n generalizing u v with
  | zero => exact ⟨v, by simpa using h⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih (u := b * u) (v := v) (by rw [← h]; ring)
    exact exists_eq_pow_mul_of_mul_eq ha hb m hs

theorem regular_pair_dvd_holds : RegularPairDvd := by
  intro A _ a b ha hb m n u v h
  obtain ⟨t, rfl⟩ := exists_eq_pow_mul_of_pow_mul_eq ha hb m n h
  refine ⟨t, rfl, (ha.pow m) ?_⟩
  simp only [smul_eq_mul]
  linear_combination -h

end AbcNumberFields.ThetaHeights.Ring
