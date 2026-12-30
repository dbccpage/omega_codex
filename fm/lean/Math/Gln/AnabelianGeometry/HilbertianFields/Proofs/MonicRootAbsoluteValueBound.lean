import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs
open Polynomial
namespace MonicRootBound
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem nonarchimedean_sum_le (hv : IsNonarchimedean v) {ι : Type} (s : Finset ι) (f : ι → K) (C : ℝ) (C0 : 0 ≤ C) (h : ∀ i ∈ s, v (f i) ≤ C) :
    v (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact C0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem absoluteValue_root_mul_pow_natDegree_eq (h : K[X][X]) (hm : h.Monic) (t ξ : K) (e : h.evalEval t ξ = 0) :
    v ξ * v ξ ^ h.natDegree = v (∑ i ∈ Finset.range h.natDegree, (h.coeff i).eval t * ξ ^ (i + 1)) := by
  rw [← map_evalRingHom_eval, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), Finset.sum_range_succ, coeff_map,
    hm.coeff_natDegree, map_one, one_mul, add_eq_zero_iff_eq_neg] at e
  have e2 : ∑ i ∈ Finset.range h.natDegree, (h.coeff i).eval t * ξ ^ (i + 1) = -(ξ * ξ ^ h.natDegree) := by
    rw [← mul_neg, ← e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_map, coe_evalRingHom]
    ring
  rw [e2, v.map_neg, v.map_mul, v.map_pow]

theorem term (c t : K) (j g : ℕ) (hj : j ≤ g) : v (c * t ^ j) ≤ v c * max 1 (v t) ^ g := by
  rw [v.map_mul, v.map_pow]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (v.nonneg t) (le_max_right _ _) j).trans
    (pow_le_pow_right₀ (le_max_left _ _) hj)) (v.nonneg c)

theorem absoluteValue_mul_pow_succ_le (a ξ : K) (i n : ℕ) (hi : i < n) (A : ℝ) (ha : v a ≤ A) (h1 : 1 ≤ v ξ) : v (a * ξ ^ (i + 1)) ≤ A * v ξ ^ n := by
  rw [v.map_mul, v.map_pow]
  exact mul_le_mul ha (pow_le_pow_right₀ h1 hi) (pow_nonneg (v.nonneg ξ) _) ((v.nonneg a).trans ha)

end MonicRootBound

theorem monic_root_absolute_value_bound : HilbertianFields.MonicRootAbsoluteValueBound := by
  intro K _ v h g hm hg
  have M1 : ∀ t : K, (1 : ℝ) ≤ max 1 (v t) ^ g := fun t => one_le_pow₀ (le_max_left _ _)
  have ev : ∀ i (t : K), (h.coeff i).eval t = ∑ j ∈ Finset.range (g + 1), (h.coeff i).coeff j * t ^ j :=
    fun i t => eval_eq_sum_range' (Nat.lt_succ_of_le (hg i)) t
  by_cases na : IsNonarchimedean v ∧ ∀ i j, v ((h.coeff i).coeff j) ≤ 1
  · refine ⟨1, fun t ξ e => ?_, fun _ _ => rfl⟩
    rw [one_mul]
    rcases le_total (v ξ) 1 with h1 | h1
    · exact h1.trans (M1 t)
    have p0 : 0 < v ξ ^ h.natDegree := pow_pos (zero_lt_one.trans_le h1) _
    have M0 : (0 : ℝ) ≤ max 1 (v t) ^ g := zero_le_one.trans (M1 t)
    refine le_of_mul_le_mul_right ?_ p0
    rw [MonicRootBound.absoluteValue_root_mul_pow_natDegree_eq v h hm t ξ e]
    refine MonicRootBound.nonarchimedean_sum_le v na.1 _ _ _ (mul_nonneg M0 p0.le) fun i hi => MonicRootBound.absoluteValue_mul_pow_succ_le v _ ξ i _ (Finset.mem_range.mp hi) _ ?_ h1
    rw [ev]
    refine MonicRootBound.nonarchimedean_sum_le v na.1 _ _ _ M0 fun j hj => (MonicRootBound.term v _ t j g (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans ?_
    exact mul_le_of_le_one_left M0 (na.2 i j)
  · refine ⟨1 + ∑ i ∈ Finset.range h.natDegree, ∑ j ∈ Finset.range (g + 1), v ((h.coeff i).coeff j), fun t ξ e => ?_,
      fun a b => absurd ⟨a, b⟩ na⟩
    have M0 : (0 : ℝ) ≤ max 1 (v t) ^ g := zero_le_one.trans (M1 t)
    have S0 : (0 : ℝ) ≤ ∑ i ∈ Finset.range h.natDegree, ∑ j ∈ Finset.range (g + 1), v ((h.coeff i).coeff j) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => v.nonneg _
    rw [add_mul, one_mul]
    rcases le_total (v ξ) 1 with h1 | h1
    · exact (h1.trans (M1 t)).trans (le_add_of_nonneg_right (mul_nonneg S0 M0))
    refine le_trans ?_ (le_add_of_nonneg_left M0)
    refine le_of_mul_le_mul_right ?_ (pow_pos (zero_lt_one.trans_le h1) h.natDegree)
    rw [MonicRootBound.absoluteValue_root_mul_pow_natDegree_eq v h hm t ξ e, Finset.sum_mul, Finset.sum_mul]
    refine (v.sum_le _ _).trans (Finset.sum_le_sum fun i hi => MonicRootBound.absoluteValue_mul_pow_succ_le v _ ξ i _ (Finset.mem_range.mp hi) _ ?_ h1)
    rw [ev, Finset.sum_mul]
    exact (v.sum_le _ _).trans (Finset.sum_le_sum fun j hj => MonicRootBound.term v _ t j g (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

end HilbertianFields.HilbertianProofs
