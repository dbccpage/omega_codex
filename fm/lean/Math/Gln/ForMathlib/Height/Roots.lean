import Gln.ForMathlib.Height.Combination
import Gln.ForMathlib.Polynomial.Homogeneous.Direction
import Gln.ForMathlib.Polynomial.Norm.Growth
import Gln.ForMathlib.Valuation.AbsoluteValue.Basic
import Gln.ForMathlib.Valuation.Gauss.Norm
import Gln.ForMathlib.Valuation.IntegralClosure.Basic

open Function Real NumberField IntermediateField

namespace MvPolynomial

variable {σ K : Type*} [Field K] [CharZero K]

noncomputable def coeffHeight (P : MvPolynomial σ K) : ℝ :=
  ∑ a ∈ P.support, absLogHeight₁ (P.coeff a)

theorem totalDegree_map_of_injective {R S : Type*} [CommSemiring R] [CommSemiring S] {φ : R →+* S}
    (P : MvPolynomial σ R) (hφ : Injective φ) : (map φ P).totalDegree = P.totalDegree := by
  rw [totalDegree, totalDegree, support_map_of_injective P hφ]

end MvPolynomial

namespace Polynomial

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {α : K} {N : ℕ}

theorem absLogHeight₁_le_of_isRoot {P : K[X]} (hP : P ≠ 0) (root : P.IsRoot α) :
    absLogHeight₁ α ≤
      absLogHeight (fun i : Fin (P.natDegree + 1) ↦ P.coeff i) + log P.natDegree := by
  set d := P.natDegree with hd
  have d_pos : 0 < d := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hP root)
  let a (i : Fin (d + 1)) := P.coeff i
  let c (i : Fin d) := a i.castSucc / a (.last d)
  have pow_eq : ∑ i, c i * α ^ (i : ℕ) = -α ^ d := by
    rw [IsRoot, eval_eq_sum_range, Finset.sum_range_succ, Finset.sum_range,
      add_eq_zero_iff_eq_neg] at root
    simp [c, a, d, div_mul_eq_mul_div, ← Finset.sum_div, root, neg_div, hP]
  have c_le : affineLogHeight c ≤ absLogHeight a := affineLogHeight_div_le_absLogHeight a _ _
  have powers_le : affineLogHeight (fun i : Fin d ↦ α ^ (i : ℕ)) ≤ (d - 1) * absLogHeight₁ α := by
    grw [affineLogHeight_powers_le α fun i : Fin d ↦ Nat.le_sub_one_of_lt i.2, Nat.cast_pred d_pos]
  have le : d * absLogHeight₁ α ≤ absLogHeight a + (d - 1) * absLogHeight₁ α + log d := by
    grw [← absLogHeight₁_pow, ← absLogHeight₁_neg, ← pow_eq, absLogHeight₁_sum_le_affineLogHeight,
      affineLogHeight_mul_le, c_le, powers_le, Fintype.card_fin]
  linarith

theorem affineLogHeight_coeff_X_sub_C_mul_le (α : K) (P : K[X]) :
    affineLogHeight (fun i : Fin N ↦ ((X - C α) * P).coeff i) ≤
      absLogHeight₁ α + affineLogHeight (fun i : Fin N ↦ P.coeff i) + log 2 := by
  let scalar : Fin N × Fin 2 → K := fun (_, j) ↦ (-α) ^ (1 - j : ℕ)
  let shifted : Fin N × Fin 2 → K := fun (i, j) ↦ (X ^ (j : ℕ) * P).coeff i
  have expand (i : Fin N) : ((X - C α) * P).coeff i = ∑ j, scalar (i, j) * shifted (i, j) := by
    simp [scalar, shifted, sub_mul, neg_add_eq_sub]
  have scalar_le : affineLogHeight scalar ≤ absLogHeight₁ α := by
    simpa using affineLogHeight_powers_le (-α) fun p : Fin N × Fin 2 ↦ Nat.sub_le 1 p.2
  have shifted_le : affineLogHeight shifted ≤ affineLogHeight fun i : Fin N ↦ P.coeff i := by
    refine affineLogHeight_le_of_range_subset fun (i, j) ↦ ?_
    by_cases le : (j : ℕ) ≤ i
    · exact .inr ⟨⟨i - j, by omega⟩, by simp [shifted, coeff_X_pow_mul', le]⟩
    · exact .inl (by simp [shifted, coeff_X_pow_mul', le])
  calc _ ≤ affineLogHeight (fun p ↦ scalar p * shifted p) + log 2 := by
        simpa only [expand, Fintype.card_fin, Nat.cast_ofNat] using
          affineLogHeight_sum_le fun p ↦ scalar p * shifted p
    _ ≤ _ := by grw [affineLogHeight_mul_le, scalar_le, shifted_le]

theorem affineLogHeight_coeff_prod_X_sub_C_le {s : Multiset K} {B : ℝ}
    (le : ∀ α ∈ s, absLogHeight₁ α ≤ B) :
    affineLogHeight (fun i : Fin N ↦ (s.map (X - C ·)).prod.coeff i) ≤ s.card * (B + log 2) := by
  induction s using Multiset.induction with
  | empty =>
    grw [affineLogHeight_le_sum]
    simp [coeff_one, apply_ite absLogHeight₁]
  | cons α s ih =>
    obtain ⟨α_le, s_le⟩ := Multiset.forall_mem_cons.1 le
    grw [Multiset.map_cons, Multiset.prod_cons, affineLogHeight_coeff_X_sub_C_mul_le, ih s_le, α_le,
      Multiset.card_cons, Nat.cast_succ]
    linarith

theorem _root_.NumberField.affineLogHeight_coeff_minpoly_le {L : Type*} [Field L] [CharZero L]
    [Algebra K L] {x : L} (hx : IsIntegral K x) :
    affineLogHeight (fun i : Fin N ↦ (minpoly K x).coeff i) ≤
      (minpoly K x).natDegree * (absLogHeight₁ x + log 2) := by
  have root_le (y) (hy : y ∈ (minpoly K x).aroots (AlgebraicClosure K)) :
      absLogHeight₁ y ≤ absLogHeight₁ x := by
    obtain ⟨φ, rfl⟩ : ∃ φ : K⟮x⟯ →ₐ[K] AlgebraicClosure K, φ (AdjoinSimple.gen K x) = y :=
      ⟨_, algHomAdjoinIntegralEquiv_symm_apply_gen K hx ⟨y, hy⟩⟩
    rw [absLogHeight₁_map, ← absLogHeight₁_coe, AdjoinSimple.coe_gen]
  have factor := (IsAlgClosed.splits _).eq_prod_roots_of_monic
    ((minpoly.monic hx).map (algebraMap K (AlgebraicClosure K)))
  simpa [← factor, IsAlgClosed.card_roots_eq_natDegree] using
    affineLogHeight_coeff_prod_X_sub_C_le (N := N) root_le

end Polynomial
