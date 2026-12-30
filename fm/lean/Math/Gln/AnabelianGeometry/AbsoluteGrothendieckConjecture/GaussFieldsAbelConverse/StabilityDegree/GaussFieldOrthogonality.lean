import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.PolynomialOrthogonality

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.CyclicTowerValuations AbsoluteGrothendieck.GaussFieldAbelConverse

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem closure_constants_variables_le_range_ev (S : gaussFieldSetting p CC) :
    Subring.closure ((S.C' : Set CC) ∪ Set.range S.y) ≤ (ev S).range := by
  rw [Subring.closure_le]
  rintro t (ht | ⟨i, rfl⟩)
  · exact ⟨MvPolynomial.C ⟨t, ht⟩, by simp [ev]⟩
  · exact ⟨MvPolynomial.X i, by simp [ev]⟩

theorem exists_common_denominator_range_ev (S : gaussFieldSetting p CC) {n : ℕ} (r : Fin n → CC)
    (hr : ∀ i, r i ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y)) :
    ∃ d : CC, d ≠ 0 ∧ ∀ i, d * r i ∈ (ev S).range := by
  classical
  have h : ∀ i, ∃ q : CC, q ≠ 0 ∧ q ∈ (ev S).range ∧ q * r i ∈ (ev S).range := by
    intro i
    obtain ⟨u, hu, v, hv, huv⟩ := Subfield.mem_closure_iff.mp (hr i)
    by_cases hv0 : v = 0
    · refine ⟨1, one_ne_zero, Subring.one_mem _, ?_⟩
      rw [← huv, hv0, div_zero, mul_zero]; exact Subring.zero_mem _
    · refine ⟨v, hv0, closure_constants_variables_le_range_ev S hv, ?_⟩
      rw [← huv, show v * (u / v) = u by field_simp]; exact closure_constants_variables_le_range_ev S hu
  choose q hq0 hqR hqr using h
  refine ⟨∏ i, q i, Finset.prod_ne_zero_iff.mpr fun i _ => hq0 i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)]
  rw [show q i * (∏ k ∈ Finset.univ.erase i, q k) * r i =
    (∏ k ∈ Finset.univ.erase i, q k) * (q i * r i) by ring]
  exact Subring.mul_mem _ (Subring.prod_mem _ fun k _ => hqR k) (hqr i)

theorem norm_rational_le_norm_sum_of_resInd (S : gaussFieldSetting p CC) {n : ℕ} (b : Fin n → CC) (hb : ResInd S b)
    (r : Fin n → CC) (hr : ∀ i, r i ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y))
    (j : Fin n) : ‖r j‖ ≤ ‖∑ i, r i * b i‖ := by
  obtain ⟨d, hd0, hd⟩ := exists_common_denominator_range_ev S r hr
  have hd' : ∀ i, ∃ P, ev S P = d * r i := fun i => RingHom.mem_range.mp (hd i)
  choose P hP using hd'
  have h := norm_ev_le_norm_sum_of_resInd S b hb P j
  simp only [hP] at h
  have e : ∑ i, d * r i * b i = d * ∑ i, r i * b i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [e, norm_mul, norm_mul] at h
  exact le_of_mul_le_mul_left h (norm_pos_iff.mpr hd0)

theorem norm_le_norm_sum_of_resInd_of_mem_FF0 (S : gaussFieldSetting p CC) {n : ℕ} (b : Fin n → CC) (hb : ResInd S b)
    (a : Fin n → CC) (ha : ∀ i, a i ∈ S.FF0) (j : Fin n) : ‖a j‖ ≤ ‖∑ i, a i * b i‖ := by
  by_contra hlt
  push Not at hlt
  have hε : 0 < ‖a j‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  have happ : ∀ i, ∃ r ∈ Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y),
      dist (a i) r < ‖a j‖ := by
    intro i
    have hi : a i ∈ closure ((Subfield.closure ((S.C' : Set CC) ∪ Set.range S.y) : Set CC)) := by
      rw [← S.FF0_eq]; exact ha i
    exact Metric.mem_closure_iff.mp hi _ hε
  choose r hr hdr using happ
  have hrj : ‖a j‖ ≤ ‖r j‖ := by
    by_contra h; push Not at h
    have h1 := IsUltrametricDist.norm_add_le_max (r j) (a j - r j)
    rw [show r j + (a j - r j) = a j by ring] at h1
    have h2 : ‖a j - r j‖ < ‖a j‖ := by rw [← dist_eq_norm]; exact hdr j
    exact absurd (h1.trans_lt (max_lt h h2)) (lt_irrefl _)
  have ht : ‖∑ i, (a i - r i) * b i‖ < ‖a j‖ := by
    obtain ⟨i, -, hi⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨j⟩) (fun i => (a i - r i) * b i)
    refine hi.trans_lt ?_
    rw [norm_mul]
    calc ‖a i - r i‖ * ‖b i‖ ≤ ‖a i - r i‖ * 1 :=
          mul_le_mul_of_nonneg_left (hb.1 i) (norm_nonneg _)
      _ < ‖a j‖ := by rw [mul_one, ← dist_eq_norm]; exact hdr i
  have heq : ∑ i, r i * b i = (∑ i, a i * b i) + -(∑ i, (a i - r i) * b i) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := IsUltrametricDist.norm_add_le_max (∑ i, a i * b i) (-(∑ i, (a i - r i) * b i))
  rw [← heq, norm_neg] at h3
  have h4 := norm_rational_le_norm_sum_of_resInd S b hb r hr j
  exact absurd ((hrj.trans h4).trans h3) (not_le.mpr (max_lt hlt ht))

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
