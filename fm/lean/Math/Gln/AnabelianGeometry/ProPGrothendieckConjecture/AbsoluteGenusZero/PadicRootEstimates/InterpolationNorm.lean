import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.Defs
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Finset Polynomial

theorem sub_one_pow_dvd_alternating_sum_eval {B : Type*} [CommRing B] (e : B) (j : ℕ) (f : B[X]) :
    (e - 1) ^ j ∣ ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : B) * f.eval (e ^ i) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [eval_add, mul_add, sum_add_distrib]
    exact dvd_add hf hg
  | monomial m c =>
    have h : ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : B) * (monomial m c).eval (e ^ i)
        = c * (-e ^ m + 1) ^ j := by
      rw [add_pow, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [eval_monomial, neg_pow (e ^ m), ← pow_mul, ← pow_mul, mul_comm i m]
      ring
    rw [h]
    refine Dvd.dvd.mul_left (pow_dvd_pow_of_dvd ?_ j) c
    have h2 : -e ^ m + 1 = -(e ^ m - 1) := by ring
    rw [h2, dvd_neg]
    simpa using sub_dvd_pow_sub_pow e 1 m

theorem sub_one_pow_dvd_alternating_sum_prod_erase {A : Type*} [CommRing A] (e : A) (j : ℕ) :
    (C e - 1) ^ j ∣ ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : A[X]) *
      ∏ l ∈ (range (j + 1)).erase i, (X - C e ^ l) := by
  obtain ⟨P, hP⟩ := X_sub_C_dvd_sub_C_eval (p := ∏ l ∈ range (j + 1), ((X : A[X][X]) - C (C e ^ l)))
    (a := (X : A[X]))
  have h : ∀ i ∈ range (j + 1), ∏ l ∈ (range (j + 1)).erase i, (X - C e ^ l) = P.eval (C e ^ i) := by
    intro i hi
    have h1 := congrArg (eval (C e ^ i)) hP
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_prod] at h1
    rw [prod_eq_zero hi (sub_self _), ← mul_prod_erase _ _ hi] at h1
    have hm : (X - C e ^ i : A[X]).Monic := by rw [← C_pow]; exact monic_X_sub_C _
    apply hm.isRegular.left
    simp only
    linear_combination -h1
  rw [sum_congr rfl fun i hi => by rw [h i hi]]
  exact sub_one_pow_dvd_alternating_sum_eval _ _ _

theorem exists_alternating_sum_prod_erase_eq {A : Type*} [CommRing A] (e z : A) (j : ℕ) :
    ∃ c : A, ∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : A) *
      ∏ l ∈ (range (j + 1)).erase i, (z - e ^ l) =
      ∏ l ∈ (range (j + 1)).erase 0, (1 - e ^ l) + (e - 1) ^ j * (z - 1) * c := by
  obtain ⟨Q, hQ⟩ := sub_one_pow_dvd_alternating_sum_prod_erase e j
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub z 1 Q
  have hz := congrArg (eval z) hQ
  have h1 := congrArg (eval 1) hQ
  simp only [eval_finset_sum, eval_mul, eval_pow, eval_neg, eval_one, eval_natCast, eval_prod,
    eval_sub, eval_X, eval_C] at hz h1
  rw [sum_eq_single_of_mem 0 (by simp)] at h1
  · refine ⟨c, ?_⟩
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1
    rw [hz, h1]
    linear_combination (e - 1) ^ j * hc
  · intro i _ hi
    rw [prod_eq_zero (i := 0) (by simp [hi.symm]) (by simp), mul_zero]

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

def closedUnitBallSubring₂ (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem ultrametric_norm_add_eq_of_lt {x y : K} (h : ‖y‖ < ‖x‖) : ‖x + y‖ = ‖x‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem ultrametric_norm_add_le_of_le₇ {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

theorem frobenius_norm_one_add_pow_prime_pow_sub_le {p : ℕ} (hp : p.Prime) (k : ℕ) {w : K} (hw : ‖w‖ ≤ 1) :
    ‖(1 + w) ^ p ^ k - 1 - w ^ p ^ k‖ ≤ ‖(p : K)‖ := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (1 : closedUnitBallSubring₂ K) ⟨w, hw⟩ k
  have h := congrArg Subtype.val hr
  have hr1 : ‖(r : K)‖ ≤ 1 := r.2
  push_cast at h
  rw [h]
  have : ‖(p : K) * w * r‖ ≤ ‖(p : K)‖ := by
    rw [mul_assoc, norm_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ hw (norm_nonneg _) hr1)
  convert this using 2
  ring

theorem norm_eq_one_of_norm_sub_one_lt {e : K} (he : ‖e - 1‖ < 1) : ‖e‖ = 1 := by
  have := ultrametric_norm_add_eq_of_lt (x := (1 : K)) (y := e - 1) (by simpa using he)
  simpa using this

theorem norm_pow_sub_one_le_of_lt_one₂ {e : K} (he : ‖e - 1‖ < 1) (i : ℕ) : ‖e ^ i - 1‖ ≤ ‖e - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : e ^ (i + 1) - 1 = e * (e ^ i - 1) + (e - 1) := by ring
    rw [h]
    exact ultrametric_norm_add_le_of_le₇ (by rw [norm_mul, norm_eq_one_of_norm_sub_one_lt he, one_mul]; exact ih) le_rfl

theorem norm_pow_sub_one_eq_of_norm_natCast_eq_one {e : K} (he : ‖e - 1‖ < 1) (i : ℕ) (hi : ‖(i : K)‖ = 1) :
    ‖e ^ i - 1‖ = ‖e - 1‖ := by
  have h1 : ∑ m ∈ range i, e ^ m = (i : K) + ∑ m ∈ range i, (e ^ m - 1) := by
    simp [sum_sub_distrib]
  have h2 : ‖∑ m ∈ range i, (e ^ m - 1)‖ ≤ ‖e - 1‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun m _ => norm_pow_sub_one_le_of_lt_one₂ he m
  rw [← geom_sum_mul, norm_mul, h1, ultrametric_norm_add_eq_of_lt (by rw [hi]; exact h2.trans_lt he), hi, one_mul]

theorem norm_interpolation_sum_key {p : ℕ} (j : ℕ) {e z : K} (b : ℕ → ℤ) (he : ‖e - 1‖ < 1) (hz : ‖z - 1‖ < 1)
    (hu : ∀ i, 0 < i → i ≤ j → ‖(i : K)‖ = 1) (hp : ‖(p : K)‖ < ‖e - 1‖ ^ j)
    (hb : ∀ i, (p : ℤ) ∣ b i - (-1) ^ i * (j.choose i : ℤ)) :
    ‖∑ i ∈ range (j + 1), (b i : K) * ∏ l ∈ (range (j + 1)).erase i, (z - e ^ l)‖ = ‖e - 1‖ ^ j := by
  obtain ⟨c, hc⟩ := exists_alternating_sum_prod_erase_eq (⟨e, (norm_eq_one_of_norm_sub_one_lt he).le⟩ : closedUnitBallSubring₂ K) ⟨z, (norm_eq_one_of_norm_sub_one_lt hz).le⟩ j
  have h := congrArg Subtype.val hc
  have hc1 : ‖(c : K)‖ ≤ 1 := c.2
  push_cast at h
  have hpos : 0 < ‖e - 1‖ ^ j := (norm_nonneg _).trans_lt hp
  have h0 : ‖∏ l ∈ (range (j + 1)).erase 0, (1 - e ^ l)‖ = ‖e - 1‖ ^ j := by
    rw [norm_prod, prod_congr rfl (g := fun _ => ‖e - 1‖), prod_const, card_erase_of_mem (by simp)]
    · simp
    · intro l hl
      simp only [mem_erase, mem_range] at hl
      rw [norm_sub_rev]
      exact norm_pow_sub_one_eq_of_norm_natCast_eq_one he l (hu l (by omega) (by omega))
  have h1 : ‖∑ i ∈ range (j + 1), (-1) ^ i * (j.choose i : K) *
      ∏ l ∈ (range (j + 1)).erase i, (z - e ^ l)‖ = ‖e - 1‖ ^ j := by
    rw [h, ultrametric_norm_add_eq_of_lt, h0]
    rw [h0, mul_assoc, norm_mul, norm_mul, norm_pow]
    refine mul_lt_of_lt_one_right hpos ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) hc1).trans_lt hz
  have h2 : ‖∑ i ∈ range (j + 1), ((b i : K) - (-1) ^ i * (j.choose i : K)) *
      ∏ l ∈ (range (j + 1)).erase i, (z - e ^ l)‖ ≤ ‖(p : K)‖ := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
    obtain ⟨d, hd⟩ := hb i
    have hd' : (b i : K) - (-1) ^ i * (j.choose i : K) = p * d := by exact_mod_cast congrArg (Int.cast : ℤ → K) hd
    rw [hd', mul_assoc, norm_mul, norm_mul, norm_prod]
    refine mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K d)
      (prod_nonneg fun _ _ => norm_nonneg _) (prod_le_one₀ (fun _ _ => norm_nonneg _) fun l _ => ?_))
    rw [sub_eq_add_neg]
    exact ultrametric_norm_add_le_of_le₇ (norm_eq_one_of_norm_sub_one_lt hz).le (by simp [norm_eq_one_of_norm_sub_one_lt he])
  rw [← h1, ← ultrametric_norm_add_eq_of_lt (h2.trans_lt (hp.trans_eq h1.symm)), ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by ring

end ProPGrothendieck.AbsoluteGenusZero
