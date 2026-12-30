import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField Polynomial ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ}

theorem exists_ne_val_eq_of_sum_eq_zero (na : IsNonarchimedean w) {I : Type} (s : Finset I) (t : I → F) (h0 : ∑ i ∈ s, t i = 0)
    (i₀ : I) (hi : i₀ ∈ s) (ht : t i₀ ≠ 0) : ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ t i ≠ 0 ∧ w (t i) = w (t j) := by
  classical
  obtain ⟨i, hi', hmax⟩ := Finset.exists_max_image s (fun i => w (t i)) ⟨i₀, hi⟩
  have hti : t i ≠ 0 := fun h => ht (by
    have := hmax i₀ hi
    simp only [h, map_zero] at this
    exact w.eq_zero.1 (le_antisymm this (w.nonneg _)))
  have e : t i = -∑ j ∈ s.erase i, t j := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase s t hi']
    exact h0
  have hne : (s.erase i).Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    rw [hn] at e
    simp at e
    exact hti e
  obtain ⟨j, hj, hle⟩ := na.finset_image_add_of_nonempty t hne
  refine ⟨i, hi', j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm, hti,
    le_antisymm ?_ (hmax j (Finset.mem_of_mem_erase hj))⟩
  rw [e, w.map_neg]
  exact hle

def hasValueOfConstant (w : AbsoluteValue F ℝ) (z : F) : Prop := ∃ c : Qb p, c ≠ 0 ∧ w z = ‖c‖

omit [Algebra (Qb p) F] in
theorem valuePred_mul {a b : F} (ha : hasValueOfConstant (p := p) w a) (hb : hasValueOfConstant (p := p) w b) : hasValueOfConstant (p := p) w (a * b) := by
  obtain ⟨c, c0, hc⟩ := ha
  obtain ⟨e, e0, he⟩ := hb
  exact ⟨c * e, mul_ne_zero c0 e0, by rw [map_mul, hc, he, norm_mul]⟩

omit [Algebra (Qb p) F] in
theorem valuePred_inv {a : F} (ha : hasValueOfConstant (p := p) w a) : hasValueOfConstant (p := p) w a⁻¹ := by
  obtain ⟨c, c0, hc⟩ := ha
  exact ⟨c⁻¹, inv_ne_zero c0, by rw [map_inv₀, hc, norm_inv]⟩

theorem hasValueOfConstant_aeval {y : F} (g : LiesOverDiscBoundary p w y) (f : (Qb p)[X]) (f0 : f ≠ 0) : hasValueOfConstant (p := p) w (aeval y f) := by
  have hm : ∀ m : Multiset (Qb p), hasValueOfConstant (p := p) w ((m.map fun a => y - algebraMap _ F a).prod) := by
    intro m
    induction m using Multiset.induction_on with
    | empty => exact ⟨1, one_ne_zero, by simp⟩
    | cons a m ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      refine valuePred_mul ?_ ih
      rcases le_total ‖a‖ 1 with h | h
      · exact ⟨1, one_ne_zero, by rw [g.2 a, max_eq_left h, norm_one]⟩
      · exact ⟨a, fun h0 => by rw [h0, norm_zero] at h; linarith, by rw [g.2 a, max_eq_right h]⟩
  have e := (IsAlgClosed.splits f).eq_prod_roots
  rw [e, map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  refine valuePred_mul ⟨f.leadingCoeff, leadingCoeff_ne_zero.2 f0, g.1.2 _⟩ ?_
  convert hm f.roots using 4
  simp

theorem hasValueOfConstant_of_isAlgebraic {y : F} (g : LiesOverDiscBoundary p w y) [Algebra.IsAlgebraic (Qb p)⟮y⟯ F] (a : F) (a0 : a ≠ 0) :
    hasValueOfConstant (p := p) w a := by
  obtain ⟨q, q0, hq⟩ := Algebra.IsAlgebraic.isAlgebraic (R := (Qb p)⟮y⟯) a
  have hc : ∀ z : (Qb p)⟮y⟯, z ≠ 0 → hasValueOfConstant (p := p) w (z : F) := by
    intro z z0
    obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff _ _).1 z.2
    have z0' : (z : F) ≠ 0 := fun h => z0 (Subtype.ext h)
    rw [e] at z0' ⊢
    have r0 : r ≠ 0 := fun h => z0' (by rw [h]; simp)
    have s0 : s ≠ 0 := fun h => z0' (by rw [h]; simp)
    rw [div_eq_mul_inv]
    exact valuePred_mul (hasValueOfConstant_aeval g r r0) (valuePred_inv (hasValueOfConstant_aeval g s s0))
  rw [aeval_eq_sum_range] at hq
  have hl : q.coeff q.natDegree • a ^ q.natDegree ≠ 0 :=
    smul_ne_zero (leadingCoeff_ne_zero.2 q0) (pow_ne_zero _ a0)
  obtain ⟨i, -, j, -, ij, ti, e⟩ := exists_ne_val_eq_of_sum_eq_zero g.1.1 _ (fun i => q.coeff i • a ^ i) hq q.natDegree
    (Finset.mem_range.2 (Nat.lt_succ_self _)) hl
  have tj : q.coeff j • a ^ j ≠ 0 := fun h => by
    rw [h, map_zero] at e
    exact ti (w.eq_zero.1 e)
  have ci : q.coeff i ≠ 0 := fun h => ti (by rw [h, zero_smul])
  have cj : q.coeff j ≠ 0 := fun h => tj (by rw [h, zero_smul])
  simp only [Algebra.smul_def, map_mul, map_pow, IntermediateField.algebraMap_apply] at e
  have wa : 0 < w a := w.pos a0
  have key : ∀ (i j : ℕ) (x z : F), i < j → hasValueOfConstant (p := p) w x → hasValueOfConstant (p := p) w z → w x * w a ^ i = w z * w a ^ j →
      hasValueOfConstant (p := p) w a := by
    intro i j x z ij hx hz e
    obtain ⟨c, c0, hc'⟩ := valuePred_mul hx (valuePred_inv hz)
    obtain ⟨z', z0', hz'⟩ := hz
    have zp : 0 < w z := by rw [hz']; exact norm_pos_iff.2 z0'
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.sub_pos_of_lt ij)
    refine ⟨r, fun h => c0 (by rw [← hr, h, zero_pow (Nat.sub_pos_of_lt ij).ne']), ?_⟩
    have e2 : w a ^ (j - i) = ‖r‖ ^ (j - i) := by
      rw [← norm_pow, hr, ← hc', map_mul, map_inv₀]
      have : w a ^ j = w a ^ (j - i) * w a ^ i := by rw [← pow_add, Nat.sub_add_cancel ij.le]
      rw [this] at e
      have e3 : w x = w z * w a ^ (j - i) := mul_right_cancel₀ (pow_pos wa i).ne' (by rw [e]; ring)
      rw [e3]
      field_simp
    exact (pow_left_inj₀ wa.le (norm_nonneg _) (Nat.sub_pos_of_lt ij).ne').1 e2
  rcases lt_or_gt_of_ne ij with h | h
  · exact key i j _ _ h (hc _ ci) (hc _ cj) e
  · exact key j i _ _ h (hc _ cj) (hc _ ci) e.symm
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
