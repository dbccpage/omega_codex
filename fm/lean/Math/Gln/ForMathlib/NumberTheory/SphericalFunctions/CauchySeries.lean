import Gln.ForMathlib.NumberTheory.SphericalFunctions.Proof.Defs

open Finset

noncomputable section

namespace Science.SphericalFunctions

variable {A B : Type*} [CommRing A] [CommRing B]

theorem mk_pow_mul (a : A) :
    (PowerSeries.mk fun k => a ^ k) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext k
  rw [mul_sub, mul_one, ← mul_assoc, map_sub]
  cases k with
  | zero => simp
  | succ k => simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one, pow_succ]

theorem invOfUnit_eq_mk (a : A) :
    PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 =
      PowerSeries.mk fun k => a ^ k := by
  have h := PowerSeries.mul_invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 (by simp)
  have h' := mk_pow_mul a
  linear_combination (PowerSeries.mk fun k => a ^ k) * h -
    PowerSeries.invOfUnit (1 - PowerSeries.C a * PowerSeries.X) 1 * h'

theorem factorSeries_eq (t a : A) : factorSeries t a =
    (1 - PowerSeries.C (t * a) * PowerSeries.X) * PowerSeries.mk fun k => a ^ k := by
  have h := mk_pow_mul a
  rw [factorSeries, map_sub, map_mul, map_one]
  linear_combination (-PowerSeries.C t) * h

theorem coeff_factorSeries (t a : A) (k : ℕ) :
    PowerSeries.coeff k (factorSeries t a) = if k = 0 then 1 else (1 - t) * a ^ k := by
  rw [factorSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem factorSeries_zero (t : A) : factorSeries t 0 = 1 := by
  ext k
  rw [coeff_factorSeries, PowerSeries.coeff_one]
  split_ifs with h
  · rfl
  · simp [h]

private theorem map_factorSeries (φ : A →+* B) (t a : A) :
    PowerSeries.map φ (factorSeries t a) = factorSeries (φ t) (φ a) := by
  ext k
  rw [PowerSeries.coeff_map, coeff_factorSeries, coeff_factorSeries]
  split_ifs <;> simp

private theorem rescale_factorSeries (t a y : A) :
    PowerSeries.rescale y (factorSeries t a) = factorSeries t (a * y) := by
  ext k
  rw [PowerSeries.coeff_rescale, coeff_factorSeries, coeff_factorSeries]
  split_ifs with h
  · simp [h]
  · ring

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem map_qValue (φ : A →+* B) (t : A) (x : ι → A) (s : ℕ) :
    φ (qValue t x s) = qValue (φ t) (fun i => φ (x i)) s := by
  rw [qValue, qValue, ← PowerSeries.coeff_map, map_prod]
  simp only [map_factorSeries]

theorem qValue_zero (t : A) (x : ι → A) : qValue t x 0 = 1 := by
  rw [qValue, PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  refine prod_eq_one fun i _ => ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_factorSeries, if_pos rfl]

theorem coeff_prod_prod_factorSeries [DecidableEq κ] (t : A) (x : ι → A) (y : κ → A) (d : ℕ) :
    PowerSeries.coeff d (∏ i, ∏ j, factorSeries t (x i * y j)) =
      ∑ α ∈ finsuppAntidiag univ d, (∏ j, qValue t x (α j)) * ∏ j, y j ^ α j := by
  rw [prod_comm, PowerSeries.coeff_prod]
  refine sum_congr rfl fun α _ => ?_
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [← rescale_factorSeries]
  rw [← map_prod, PowerSeries.coeff_rescale, qValue, mul_comm]

section Field

variable {F : Type*} [Field F] [DecidableEq ι]

omit [Fintype ι] in
open Polynomial in
private theorem partialFractions_poly (t : F) (s : Finset ι) {x : ι → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    (∏ j ∈ s, (X - C (t * x j)) : F[X]) = C (t ^ #s) * ∏ j ∈ s, (X - C (x j)) +
      ∑ i ∈ s, C ((1 - t) * ∏ j ∈ s.erase i, (x i - t * x j) / (x i - x j)) *
        (X * ∏ j ∈ s.erase i, (X - C (x j))) := by
  classical
  have hc : #(insert 0 (s.image x)) = #s + 1 := by
    rw [card_insert_of_notMem (by simp [h0]), card_image_of_injective _ hx]
  have hd (u : Finset ι) (c : ι → F) : (∏ j ∈ u, (X - C (c j)) : F[X]).natDegree = #u := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]; simp
  refine eq_of_natDegree_lt_card_of_eval_eq' _ _ (insert 0 (s.image x)) ?_ ?_
  · intro y hy
    simp only [eval_add, eval_mul, eval_prod, eval_finsetSum, eval_sub, eval_X, eval_C]
    rcases mem_insert.1 hy with rfl | hy
    · simp only [zero_mul, mul_zero, sum_const_zero, add_zero, zero_sub, ← mul_neg]
      rw [prod_mul_distrib, prod_const]
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      rw [prod_eq_zero (f := fun j => x i - x j) hi (sub_self _), mul_zero, zero_add,
        sum_eq_single_of_mem i hi, ← mul_prod_erase s _ hi, prod_div_distrib]
      · have : ∏ j ∈ s.erase i, (x i - x j) ≠ 0 :=
          prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => (mem_erase.1 hj).1 (hx h).symm
        field_simp
      · intro k _ hk
        rw [prod_eq_zero (f := fun j => x i - x j) (mem_erase.2 ⟨hk.symm, hi⟩) (sub_self _)]
        simp
  · rw [hc, hd, Nat.lt_succ_iff, max_le_iff]
    refine ⟨le_rfl, (natDegree_add_le _ _).trans (max_le ?_ ?_)⟩
    · exact (natDegree_C_mul_le _ _).trans (hd _ _).le
    · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
      refine natDegree_mul_le.trans ?_
      rw [hd, natDegree_X, card_erase_of_mem hi]
      have := card_pos.2 ⟨i, hi⟩
      omega

omit [Fintype ι] in
private theorem partialFractions_eval (t : F) (s : Finset ι) {x : ι → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) {y : F} (hy : ∀ i ∈ s, y - x i ≠ 0) :
    ∏ j ∈ s, (y - t * x j) / (y - x j) = t ^ #s +
      ∑ i ∈ s, ((1 - t) * ∏ j ∈ s.erase i, (x i - t * x j) / (x i - x j)) * (y / (y - x i)) := by
  have h := congrArg (Polynomial.eval y) (partialFractions_poly t s hx h0)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h
  have hp : ∏ j ∈ s, (y - x j) ≠ 0 := prod_ne_zero_iff.2 hy
  rw [prod_div_distrib, h, add_div, mul_div_cancel_right₀ _ hp, sum_div]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h1 : ∏ j ∈ s.erase i, (y - x j) ≠ 0 :=
    prod_ne_zero_iff.2 fun j hj => hy j (mem_of_mem_erase hj)
  have h2 := hy i hi
  rw [← mul_prod_erase s _ hi]
  field_simp

private theorem mk_mul_mk {a b : F} (h : a - b ≠ 0) :
    ((PowerSeries.mk fun k => a ^ k) * PowerSeries.mk fun k => b ^ k) =
      PowerSeries.C (a / (a - b)) * (PowerSeries.mk fun k => a ^ k) +
        PowerSeries.C (b / (b - a)) * PowerSeries.mk fun k => b ^ k := by
  have ha := mk_pow_mul a
  have hb := mk_pow_mul b
  have h' : b - a ≠ 0 := fun e => h (by linear_combination -e)
  have h1 : PowerSeries.C (a / (a - b)) + PowerSeries.C (b / (b - a)) = (1 : PowerSeries F) := by
    rw [← map_add, ← map_one PowerSeries.C]
    congr 1
    field_simp
    ring
  have h2 : PowerSeries.C (a / (a - b)) * PowerSeries.C b +
      PowerSeries.C (b / (b - a)) * PowerSeries.C a = (0 : PowerSeries F) := by
    rw [← map_mul, ← map_mul, ← map_add, ← map_zero PowerSeries.C]
    congr 1
    field_simp
    ring
  set Ga := PowerSeries.mk fun k => a ^ k
  set Gb := PowerSeries.mk fun k => b ^ k
  linear_combination (-(Ga * Gb)) * h1 + (Ga * Gb * PowerSeries.X) * h2 +
    (PowerSeries.C (a / (a - b)) * Ga) * hb + (PowerSeries.C (b / (b - a)) * Gb) * ha

omit [Fintype ι] in
private theorem prod_factorSeries_eq (t : F) (s : Finset ι) {x : ι → F}
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    ∏ i ∈ s, factorSeries t (x i) = PowerSeries.C (t ^ #s) +
      ∑ i ∈ s, PowerSeries.C ((1 - t) * ∏ j ∈ s.erase i, (x i - t * x j) / (x i - x j)) *
        PowerSeries.mk fun k => x i ^ k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne (i) (hi : i ∈ s) : x a - x i ≠ 0 := sub_ne_zero.2 fun h => ha (hx h ▸ hi)
    have hne' (i) (hi : i ∈ s) : x i - x a ≠ 0 := sub_ne_zero.2 (sub_ne_zero.1 (hne i hi)).symm
    rw [prod_insert ha, ih, sum_insert ha, erase_insert ha, partialFractions_eval t s hx h0 hne,
      card_insert_of_notMem ha, factorSeries]
    have h : ∀ i ∈ s, PowerSeries.C ((1 - t) * ∏ j ∈ (insert a s).erase i,
        (x i - t * x j) / (x i - x j)) * (PowerSeries.mk fun k => x i ^ k) =
        (PowerSeries.C t + PowerSeries.C (1 - t) * PowerSeries.mk fun k => x a ^ k) *
          (PowerSeries.C ((1 - t) * ∏ j ∈ s.erase i, (x i - t * x j) / (x i - x j)) *
            PowerSeries.mk fun k => x i ^ k) -
          PowerSeries.C ((1 - t) * (((1 - t) * ∏ j ∈ s.erase i, (x i - t * x j) / (x i - x j)) *
            (x a / (x a - x i)))) * PowerSeries.mk fun k => x a ^ k := by
      intro i hi
      have hia : a ≠ i := fun h => ha (h ▸ hi)
      rw [erase_insert_of_ne hia, prod_insert (fun h => ha (mem_of_mem_erase h))]
      have h1 := mk_mul_mk (hne' i hi)
      have h2 : PowerSeries.C ((x i - t * x a) / (x i - x a)) =
          PowerSeries.C t + PowerSeries.C (1 - t) * PowerSeries.C (x i / (x i - x a)) := by
        rw [← map_mul, ← map_add]
        congr 1
        have := hne' i hi
        field_simp
        ring
      simp only [map_mul, h2]
      linear_combination (-(PowerSeries.C (1 - t) * PowerSeries.C (1 - t) *
        PowerSeries.C (∏ j ∈ s.erase i, (x i - t * x j) / (x i - x j)))) * h1
    rw [sum_congr rfl h, sum_sub_distrib, ← mul_sum, ← sum_mul, ← map_sum, ← mul_sum]
    simp only [map_mul, map_add, pow_succ]
    ring

theorem qValue_eq_sum (t : F) {x : ι → F} (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) {s : ℕ}
    (hs : s ≠ 0) :
    qValue t x s =
      (1 - t) * ∑ i, x i ^ s * ∏ j ∈ univ.erase i, (x i - t * x j) / (x i - x j) := by
  rw [qValue, prod_factorSeries_eq t _ hx h0, map_add, PowerSeries.coeff_C, if_neg hs, zero_add,
    map_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  ring

end Field

end Science.SphericalFunctions
