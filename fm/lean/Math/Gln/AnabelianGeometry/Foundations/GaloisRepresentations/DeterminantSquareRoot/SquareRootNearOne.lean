import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DeterminantSquareRoot.NormOfPrime

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime]

theorem norm_sub_le_max_Om (x y : EllAdicAlgClosure l) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa using IsUltrametricDist.norm_add_le_max x (-y)

theorem ellAdicAlgClosure_norm_ell_sq_lt_norm_two : ‖(l : EllAdicAlgClosure l)‖ ^ 2 < ‖(2 : EllAdicAlgClosure l)‖ := by
  have h0 := norm_prime_Om_pos l
  have h1 := norm_prime_Om_lt_one l
  have h2 := norm_prime_le_norm_two l
  nlinarith

theorem norm_le_one_of_norm_sub_one_le_norm_ell_sq (r : EllAdicAlgClosure l) (h : ‖r - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) : ‖r‖ ≤ 1 := by
  have h1 := norm_prime_Om_lt_one l
  have h0 := norm_prime_Om_pos l
  have hr : r = (r - 1) + 1 := by ring
  rw [hr]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (by simp))
  exact h.trans (by nlinarith)

theorem norm_two_le_norm_add_of_near_one (r r' : EllAdicAlgClosure l) (hr : ‖r - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2)
    (hr' : ‖r' - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) : ‖(2 : EllAdicAlgClosure l)‖ ≤ ‖r + r'‖ := by
  have e : (2 : EllAdicAlgClosure l) = (r + r') - ((r - 1) + (r' - 1)) := by ring
  have hs : ‖(r - 1) + (r' - 1)‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hr hr')
  have h2 := ellAdicAlgClosure_norm_ell_sq_lt_norm_two (l := l)
  by_contra hc
  push Not at hc
  have : ‖(2 : EllAdicAlgClosure l)‖ ≤ max ‖r + r'‖ ‖(r - 1) + (r' - 1)‖ := by
    rw [e]; exact norm_sub_le_max_Om _ _
  rcases le_max_iff.1 this with h | h <;> linarith

theorem eq_of_sq_eq_sq_of_near_one (r r' : EllAdicAlgClosure l) (h : r ^ 2 = r' ^ 2) (hr : ‖r - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2)
    (hr' : ‖r' - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) : r = r' := by
  have hm : (r - r') * (r + r') = 0 := by ring_nf; rw [h]; ring
  rcases mul_eq_zero.1 hm with h1 | h1
  · exact sub_eq_zero.1 h1
  · have := norm_two_le_norm_add_of_near_one r r' hr hr'
    rw [h1, norm_zero] at this
    have h2 := ellAdicAlgClosure_norm_ell_sq_lt_norm_two (l := l)
    have := norm_prime_Om_pos l
    nlinarith

theorem exists_sq_eq_and_norm_sub_one_le (d : EllAdicAlgClosure l) (hd : ‖d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3) :
    ∃ r : EllAdicAlgClosure l, r ^ 2 = d ∧ ‖r - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq d (by norm_num : 0 < 2)
  have h0 := norm_prime_Om_pos l
  have h1 := norm_prime_Om_lt_one l
  have htwo := norm_prime_le_norm_two l
  have hab : ‖t - 1‖ * ‖t + 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3 := by
    rw [← norm_mul]
    have : (t - 1) * (t + 1) = d - 1 := by rw [← ht]; ring
    rw [this]; exact hd
  have hmax : ‖(2 : EllAdicAlgClosure l)‖ ≤ max ‖t + 1‖ ‖t - 1‖ := by
    have e : (2 : EllAdicAlgClosure l) = (t + 1) - (t - 1) := by ring
    rw [e]; exact norm_sub_le_max_Om _ _
  have ha0 := norm_nonneg (t - 1)
  have hb0 := norm_nonneg (t + 1)
  by_cases ha : ‖t - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2
  · exact ⟨t, ht, ha⟩
  · push Not at ha
    refine ⟨-t, by rw [neg_sq, ht], ?_⟩
    have e : -t - 1 = -(t + 1) := by ring
    rw [e, norm_neg]
    rcases le_max_iff.1 hmax with hb | hb
    · nlinarith
    · by_contra hc
      push Not at hc
      nlinarith

def sqrtNearOne (l : ℕ) [Fact l.Prime] (d : EllAdicAlgClosure l) : EllAdicAlgClosure l :=
  if h : ‖d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3 then Classical.choose (exists_sq_eq_and_norm_sub_one_le d h) else 1

theorem sqrtNearOne_spec (d : EllAdicAlgClosure l) (h : ‖d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3) :
    sqrtNearOne l d ^ 2 = d ∧ ‖sqrtNearOne l d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
  unfold sqrtNearOne
  rw [dif_pos h]
  exact Classical.choose_spec (exists_sq_eq_and_norm_sub_one_le d h)

theorem lipschitz_norm_sqrtNearOne_sub_mul_norm_two_le (d d' : EllAdicAlgClosure l) (h : ‖d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3)
    (h' : ‖d' - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3) :
    ‖sqrtNearOne l d - sqrtNearOne l d'‖ * ‖(2 : EllAdicAlgClosure l)‖ ≤ ‖d - d'‖ := by
  obtain ⟨e1, n1⟩ := sqrtNearOne_spec d h
  obtain ⟨e2, n2⟩ := sqrtNearOne_spec d' h'
  have hs := norm_two_le_norm_add_of_near_one _ _ n1 n2
  have e : d - d' = (sqrtNearOne l d - sqrtNearOne l d') * (sqrtNearOne l d + sqrtNearOne l d') := by
    linear_combination -e1 + e2
  rw [e, norm_mul]
  exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

theorem continuousOn_sqrtNearOne :
    ContinuousOn (sqrtNearOne l) {d : EllAdicAlgClosure l | ‖d - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 3} := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have h2 : 0 < ‖(2 : EllAdicAlgClosure l)‖ := lt_of_le_of_lt' (norm_prime_le_norm_two l) (norm_prime_Om_pos l)
  refine ⟨ε * ‖(2 : EllAdicAlgClosure l)‖, by positivity, fun a ha hab => ?_⟩
  rw [dist_eq_norm] at hab ⊢
  have := lipschitz_norm_sqrtNearOne_sub_mul_norm_two_le a b ha hb
  by_contra hc
  push Not at hc
  nlinarith
end FunctionFieldLFunctionRoots
end G
end PadicSections
