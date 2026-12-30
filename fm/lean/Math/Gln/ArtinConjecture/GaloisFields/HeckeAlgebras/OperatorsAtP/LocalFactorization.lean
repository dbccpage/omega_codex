import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.OppositePositions
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugateDecomposition
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation ArtinGaloisProofs.LevelSubgroupCompactOpen
open NumberField IsDedekindDomain
section dec
variable {B : Base} {D : Datum B} {w : RamanujanSelberg.Pl D.K}

def IsIntegralLocalFactor (X Q : GL (Fin D.N) (w.adicCompletion D.K)) : Prop :=
  (∀ i j, Valued.v (Q.val i j) ≤ 1) ∧ (∀ i j, Valued.v ((Q⁻¹).val i j) ≤ 1) ∧
  (∀ i j, blk D w (D.N - 1) i j → Q.val i j = 0) ∧ (∀ i j, blk D w (D.N - 1) i j → (Q⁻¹).val i j = 0) ∧
  (∀ i j, op w i j → (Q⁻¹ * X).val i j = 0) ∧ (∀ i j, op w i j → ((Q⁻¹ * X)⁻¹).val i j = 0) ∧
  (∀ i j, blk D w (D.N - 1) i j → (Q⁻¹ * X).val i j = X.val i j)

lemma exp_lt_one {c : ℕ} (hc : 1 ≤ c) : WithZero.exp (-(c : ℤ)) < 1 := by
  rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega)

lemma v_delta (i j : Fin D.N) (z : w.adicCompletion D.K) (hz : Valued.v z ≤ 1) (s : Bool) :
    Valued.v ((1 : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) i j + (if s then z else -z)) ≤ 1 := by
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · split_ifs
    · exact hz
    · rw [Valuation.map_neg]; exact hz

def uni (N : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (h : N * N = 0) : GL (Fin D.N) (w.adicCompletion D.K) :=
  ⟨1 + N, 1 - N, by rw [show (1 + N) * (1 - N) = 1 - N * N by noncomm_ring, h, sub_zero],
    by rw [show (1 - N) * (1 + N) = 1 - N * N by noncomm_ring, h, sub_zero]⟩

lemma uni_val (N : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (h : N * N = 0) : (uni N h).val = 1 + N := rfl
lemma uni_inv (N : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)) (h : N * N = 0) : ((uni N h)⁻¹).val = 1 - N := rfl

lemma dec_str (hS : Str D w) {c : ℕ} (hc : 1 ≤ c) (X : GL (Fin D.N) (w.adicCompletion D.K))
    (hX : X ∈ BlockCongruenceSubgroup D w (D.N - 1) c) : ∃ Q, IsIntegralLocalFactor X Q := by
  set l0 := lastIndex₂ D with hl0
  have hsm : ∀ i j, blk D w (D.N - 1) i j ↔ (i = l0 ∧ j ≠ l0) := fun i j => by
    rw [blk_iff, ← hl0]; simp only [hS, if_true]
  have hop : ∀ i j, op w i j ↔ (i ≠ l0 ∧ j = l0) := fun i j => by unfold op; rw [← hl0]; simp only [hS, if_true]
  have hunit := (unit_diag l0 (P := X.val) (Q := (X⁻¹).val) hX.1.1 hX.1.2
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq])
    (fun l hl => Or.inl ((hX.2 l0 l ((hsm l0 l).2 ⟨rfl, hl⟩)).trans_lt (exp_lt_one hc)))).1
  have hx0 : X.val l0 l0 ≠ 0 := fun h => by rw [h, map_zero] at hunit; exact zero_ne_one hunit
  let N : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) :=
    Matrix.of fun i j => if j = l0 ∧ i ≠ l0 then X.val i l0 * (X.val l0 l0)⁻¹ else 0
  have hNe : ∀ i j, N i j = if j = l0 ∧ i ≠ l0 then X.val i l0 * (X.val l0 l0)⁻¹ else 0 := fun _ _ => rfl
  have hNN : N * N = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hNe, hNe]
    by_cases hl : l = l0 <;> simp [hl]
  have hNv : ∀ i j, Valued.v (N i j) ≤ 1 := by
    intro i j; rw [hNe]; split_ifs
    · rw [map_mul, map_inv₀, hunit, inv_one, mul_one]; exact hX.1.1 i l0
    · simp
  have hrow : ∀ j, N l0 j = 0 := fun j => by rw [hNe]; simp
  have hM : ∀ i j, ((uni N hNN)⁻¹ * X).val i j = X.val i j - ∑ l, N i l * X.val l j := by
    intro i j
    rw [Units.val_mul, uni_inv, sub_mul, one_mul, Matrix.sub_apply, Matrix.mul_apply]
  have hMl0 : ∀ j, ((uni N hNN)⁻¹ * X).val l0 j = X.val l0 j := fun j => by
    rw [hM]; simp [hrow]
  have hMop : ∀ i, i ≠ l0 → ((uni N hNN)⁻¹ * X).val i l0 = 0 := by
    intro i hi
    rw [hM, Finset.sum_eq_single l0 (fun l _ hl => by rw [hNe]; simp [hl]) (fun h => (h (Finset.mem_univ _)).elim),
      hNe, if_pos ⟨rfl, hi⟩, mul_assoc, inv_mul_cancel₀ hx0, mul_one, sub_self]
  refine ⟨uni N hNN, fun i j => ?_, fun i j => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_,
    fun i j h => ?_, fun i j h => ?_⟩
  · rw [uni_val, Matrix.add_apply]; exact v_delta i j _ (hNv i j) true
  · rw [uni_inv, Matrix.sub_apply, sub_eq_add_neg]; exact v_delta i j _ (hNv i j) false
  · rw [hsm] at h
    rw [uni_val, Matrix.add_apply, Matrix.one_apply, if_neg (fun e => h.2 (by rw [← e]; exact h.1)), h.1, hrow, add_zero]
  · rw [hsm] at h
    rw [uni_inv, Matrix.sub_apply, Matrix.one_apply, if_neg (fun e => h.2 (by rw [← e]; exact h.1)), h.1, hrow, sub_zero]
  · rw [hop] at h
    rw [h.2]; exact hMop i h.1
  · rw [hop] at h
    rw [h.2]
    exact inv_col _ l0 hMop (by rw [hMl0]; exact hx0) i h.1
  · rw [hsm] at h
    rw [h.1]; exact hMl0 j

lemma exists_isIntegralLocalFactor_of_not_str (hS : ¬ Str D w) {c : ℕ} (hc : 1 ≤ c) (X : GL (Fin D.N) (w.adicCompletion D.K))
    (hX : X ∈ BlockCongruenceSubgroup D w (D.N - 1) c) : ∃ Q, IsIntegralLocalFactor X Q := by
  set l0 := lastIndex₂ D with hl0
  have hsm : ∀ i j, blk D w (D.N - 1) i j ↔ (i ≠ l0 ∧ j = l0) := fun i j => by
    rw [blk_iff, ← hl0]; simp only [hS, if_false]
  have hop : ∀ i j, op w i j ↔ (i = l0 ∧ j ≠ l0) := fun i j => by unfold op; rw [← hl0]; simp only [hS, if_false]
  have hYX : (X⁻¹).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hunit := (unit_diag l0 (P := (X⁻¹).val) (Q := X.val) hX.1.2 hX.1.1
    (by rw [hYX, Matrix.one_apply_eq])
    (fun l hl => Or.inr ((hX.2 l l0 ((hsm l l0).2 ⟨hl, rfl⟩)).trans_lt (exp_lt_one hc)))).1
  have hy0 : (X⁻¹).val l0 l0 ≠ 0 := fun h => by rw [h, map_zero] at hunit; exact zero_ne_one hunit
  let N : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K) :=
    Matrix.of fun i j => if i = l0 ∧ j ≠ l0 then (X⁻¹).val l0 j * ((X⁻¹).val l0 l0)⁻¹ else 0
  have hNe : ∀ i j, N i j = if i = l0 ∧ j ≠ l0 then (X⁻¹).val l0 j * ((X⁻¹).val l0 l0)⁻¹ else 0 :=
    fun _ _ => rfl
  have hNN : N * N = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hNe, hNe]
    by_cases hl : l = l0 <;> simp [hl]
  have hNv : ∀ i j, Valued.v (N i j) ≤ 1 := by
    intro i j; rw [hNe]; split_ifs
    · rw [map_mul, map_inv₀, hunit, inv_one, mul_one]; exact hX.1.2 l0 j
    · simp
  have hrow : ∀ i j, i ≠ l0 → N i j = 0 := fun i j hi => by rw [hNe]; simp [hi]
  have hQ : ((uni N hNN)⁻¹ : GL (Fin D.N) (w.adicCompletion D.K)) = uni (-N) (by rw [neg_mul_neg, hNN]) := by
    apply Units.ext; rw [uni_inv, uni_val, sub_eq_add_neg]
  have hM : ∀ i j, ((uni (-N) (by rw [neg_mul_neg, hNN]))⁻¹ * X).val i j = X.val i j + ∑ l, N i l * X.val l j := by
    intro i j
    rw [Units.val_mul, uni_inv, sub_neg_eq_add, add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  have hMl0 : ∀ j, ((uni (-N) (by rw [neg_mul_neg, hNN]))⁻¹ * X).val l0 j =
      ((X⁻¹).val l0 l0)⁻¹ * ((X⁻¹).val * X.val) l0 j := by
    intro j
    have hNl : ∀ l, N l0 l = (X⁻¹).val l0 l * ((X⁻¹).val l0 l0)⁻¹ - if l = l0 then 1 else 0 := by
      intro l; rw [hNe]; by_cases hl : l = l0
      · rw [hl, mul_inv_cancel₀ hy0]; simp
      · simp [hl]
    rw [hM, Matrix.mul_apply, Finset.mul_sum]
    simp only [hNl, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [add_sub_cancel]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hMop : ∀ j, j ≠ l0 → ((uni (-N) (by rw [neg_mul_neg, hNN]))⁻¹ * X).val l0 j = 0 := by
    intro j hj
    rw [hMl0, hYX, Matrix.one_apply, if_neg (Ne.symm hj), mul_zero]
  have hM0 : ((uni (-N) (by rw [neg_mul_neg, hNN]))⁻¹ * X).val l0 l0 ≠ 0 := by
    rw [hMl0, hYX, Matrix.one_apply_eq, mul_one]; exact inv_ne_zero hy0
  refine ⟨uni (-N) (by rw [neg_mul_neg, hNN]), fun i j => ?_, fun i j => ?_, fun i j h => ?_, fun i j h => ?_,
    fun i j h => ?_, fun i j h => ?_, fun i j h => ?_⟩
  · rw [uni_val, Matrix.add_apply, Matrix.neg_apply]; exact v_delta i j _ (hNv i j) false
  · rw [uni_inv, Matrix.sub_apply, Matrix.neg_apply, sub_neg_eq_add]; exact v_delta i j _ (hNv i j) true
  · rw [hsm] at h
    rw [uni_val, Matrix.add_apply, Matrix.one_apply, if_neg (fun e => h.1 (e.trans h.2)), Matrix.neg_apply,
      hrow i j h.1, neg_zero, add_zero]
  · rw [hsm] at h
    rw [uni_inv, Matrix.sub_apply, Matrix.one_apply, if_neg (fun e => h.1 (e.trans h.2)), Matrix.neg_apply,
      hrow i j h.1, neg_zero, sub_zero]
  · rw [hop] at h
    rw [h.1]; exact hMop j h.2
  · rw [hop] at h
    rw [h.1]
    exact inv_row _ l0 hMop hM0 j h.2
  · rw [hsm] at h
    rw [hM]; simp [hrow i _ h.1]

theorem dec_exists {c : ℕ} (hc : 1 ≤ c) (X : GL (Fin D.N) (w.adicCompletion D.K))
    (hX : X ∈ BlockCongruenceSubgroup D w (D.N - 1) c) : ∃ Q, IsIntegralLocalFactor X Q := by
  by_cases hS : Str D w
  · exact dec_str hS hc X hX
  · exact exists_isIntegralLocalFactor_of_not_str hS hc X hX

end dec
end ArtinGaloisProofs.LevelConjugateDecomposition
