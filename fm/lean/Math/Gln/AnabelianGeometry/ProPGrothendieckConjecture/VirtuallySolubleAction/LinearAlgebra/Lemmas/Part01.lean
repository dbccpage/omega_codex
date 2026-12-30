import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Regularity

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open scoped Classical
section
variable {R J : Type} [CommRing R] {ξ : J → R} (h : IsRegularInEveryOrder ξ)
include h
theorem koszul_eq_zero_of_mul_eq_zero (a : J) {x : R} (hx : ξ a * x = 0) : x = 0 := by
  simpa using h ∅ a (by simp) x (by simp [mul_comm x, hx])

theorem koszul_exists_eq_mul_of_mul_eq_mul {a b : J} (ab : a ≠ b) {x y : R} (hx : ξ b * x = ξ a * y) : ∃ t, x = ξ a * t := by
  have := h {a} b (by simpa using ab.symm) x (by
    rw [Set.image_singleton, Ideal.mem_span_singleton, mul_comm, hx]
    exact ⟨y, rfl⟩)
  rwa [Set.image_singleton, Ideal.mem_span_singleton] at this

theorem koszul_exists_alternating_of_sum_eq_zero (T : Finset J) : ∀ w : J → R, ∑ i ∈ T, ξ i * w i = 0 → ∃ m : Matrix J J R, (∀ i j, m i i = 0 ∧ m i j = -m j i) ∧ ∀ i ∈ T, w i = ∑ j ∈ T, m i j * ξ j := by
  induction T using Finset.induction_on with
  | empty => exact fun _ _ => ⟨0, by simp, by simp⟩
  | insert a T ha ih =>
    intro w hw
    rw [Finset.sum_insert ha] at hw
    have h1 := h T a (by simpa using ha) (w a) (by
      rw [mul_comm, eq_neg_of_add_eq_zero_left hw]
      exact neg_mem (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)))
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' R).1 h1
    simp only [smul_eq_mul] at hc
    obtain ⟨m, m1, m2⟩ := ih (fun i => w i + c i * ξ a) (by
      rw [← hw, ← hc, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    have ne : ∀ j ∈ T, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨.of fun i j => if i = a then (if j = a then 0 else c j) else if j = a then -c i else m i j, fun i j => ?_, fun i hi => ?_⟩
    · by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi, hj, (m1 i i).1]
      exact (m1 i j).2
    · rw [Finset.sum_insert ha]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hc]
        simpa using Finset.sum_congr rfl fun j hj => by simp [ne j hj]
      · have e : ∑ j ∈ T, (Matrix.of fun i j => if i = a then (if j = a then 0 else c j) else if j = a then -c i else m i j) i j * ξ j = ∑ j ∈ T, m i j * ξ j :=
          Finset.sum_congr rfl fun j hj => by simp [ne j hj, ne i hi]
        rw [e, ← m2 i hi]
        simp [ne i hi]
end

theorem koszulExactAtEnds_holds : KoszulExactAtEnds := by
  intro R J _ _ ξ h
  refine ⟨fun w hw => ?_, fun hJ => ?_⟩
  · obtain ⟨m, m1, m2⟩ := koszul_exists_alternating_of_sum_eq_zero h Finset.univ w hw
    exact ⟨m, m1, funext fun i => m2 i (Finset.mem_univ _)⟩
  obtain ⟨a, b, c, ab, ac, bc⟩ := Fintype.two_lt_card_iff.1 hJ
  refine ⟨fun w hw => ?_, fun m hm => ?_⟩
  · obtain ⟨t, ht⟩ := koszul_exists_eq_mul_of_mul_eq_mul h ab (hw b a)
    refine ⟨t, funext fun k => sub_eq_zero.1 (koszul_eq_zero_of_mul_eq_zero h a ?_)⟩
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination hw a k + ξ k * ht
  · have h1 := h {a, b} c (by simp [ac.symm, bc.symm]) (m a b) (by
      rw [Set.image_pair, Ideal.mem_span_pair]
      exact ⟨-m b c, -m c a, by linear_combination -(hm a b c).2.2⟩)
    rw [Set.image_pair, Ideal.mem_span_pair] at h1
    obtain ⟨u, v, huv⟩ := h1
    have h2 : ∀ j, ∃ t, m a j - v * ξ j = ξ a * t := fun j => koszul_exists_eq_mul_of_mul_eq_mul h ab (y := m b j + u * ξ j) (by
      linear_combination -(hm a b j).2.2 + ξ b * (hm a j a).2.1 - ξ j * huv)
    choose w hw using h2
    refine ⟨w, fun i j => sub_eq_zero.1 (koszul_eq_zero_of_mul_eq_zero h a ?_)⟩
    linear_combination (hm a i j).2.2 - ξ i * (hm j a a).2.1 + ξ i * hw j - ξ j * hw i
end ProPGrothendieck.VirtuallySolubleAction
