import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

noncomputable section
namespace FiniteCoverTheory.Isolation
open Filter Polynomial Finset

def geometric : Submodule (algebraicClosure ℚ ℂ) (ℕ → ℂ) := .span _ (Set.range fun (α : ℂˣ) r => α.1 ^ r)

namespace Poles
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {A : Finset ι} {c α : ι → Ω} {s : ℕ → Ω} (e : ∀ r, s r = ∑ i ∈ A, c i * α i ^ r) {U : Submodule k Ω}
include e

theorem sum_shifts (P : Ω[X]) (r) : ∑ m ∈ range (P.natDegree + 1), P.coeff m * s (r + m) = ∑ i ∈ A, P.eval (α i) * c i * α i ^ r := by
  simp only [e, mul_sum, eval_eq_sum_range, sum_mul]
  rw [sum_comm]; congr! 2; ring

theorem isAlgebraic_ratio [FiniteDimensional k U] (inj : α.Injective) (h : ∀ᶠ r in atTop, s r ∈ U) {i} (m : i ∈ A) (ne : c i ≠ 0) (ne' : α i ≠ 0) :
    IsAlgebraic k (α i) := by
  classical
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  obtain ⟨P, zero, one⟩ : ∃ P : Ω[X], (∀ j ∈ A, j ≠ i → P.eval (α j) = 0) ∧ P.eval (α i) ≠ 0 :=
    ⟨∏ j ∈ A.erase i, (X - C (α j)), by simp +contextual [eval_prod, prod_eq_zero_iff, sub_eq_zero, inj.eq_iff]⟩
  let W := (range (P.natDegree + 1)).sup fun m => U.map (.mulLeft k (P.coeff m))
  let T := LinearMap.mulLeft k (P.eval (α i) * c i * α i ^ n) ∘ₗ (aeval (R := k) (α i)).toLinearMap
  have mem (Q) : T Q ∈ W := by
    induction Q using Polynomial.induction_on' with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | monomial r a =>
      rw [← smul_X_eq_monomial, map_smul]
      refine W.smul_mem _ ?_
      have := sum_shifts e P (n + r)
      rw [sum_eq_single_of_mem i m (by simp +contextual [zero])] at this
      rw [show T (X ^ r) = P.eval (α i) * c i * α i ^ (n + r) by simp [T]; ring, ← this]
      exact sum_mem fun j l => le_sup (f := fun m => U.map (.mulLeft k (P.coeff m))) l ⟨_, h _ (by omega), rfl⟩
  by_contra t
  refine Polynomial.not_finite (R := k) (.of_injective (T.codRestrict W mem) fun _ _ e => transcendental_iff_injective.1 t ?_)
  exact mul_left_cancel₀ (by simp [one, ne, ne']) (congrArg Subtype.val e)

theorem mem_of_eventually (alg : ∀ i ∈ A, IsAlgebraic k (α i)) (ne : ∀ i, α i ≠ 0) (h : ∀ᶠ r in atTop, s r ∈ U) (r) : s r ∈ U := by
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  obtain ⟨P, zero, one⟩ : ∃ P : k[X], (∀ i ∈ A, aeval (α i) P = 0) ∧ P.coeff 0 ≠ 0 := by
    refine ⟨∏ i ∈ A, minpoly k (α i), fun i m => by rw [map_prod]; exact prod_eq_zero m (minpoly.aeval ..), ?_⟩
    rw [coeff_zero_prod]; exact prod_ne_zero_iff.2 fun i m => minpoly.coeff_zero_ne_zero (alg i m).isIntegral (ne i)
  induction n with
  | zero => exact h r r.zero_le
  | succ n ih =>
    refine ih fun r l => (U.smul_mem_iff one).1 ?_
    have := (sum_shifts e (P.map (algebraMap k Ω)) r).trans (sum_eq_zero fun i m => by simp [zero i m])
    simp only [sum_range_succ', coeff_map, ← Algebra.smul_def, add_zero] at this
    rw [eq_neg_of_add_eq_zero_right this]
    exact neg_mem (sum_mem fun m _ => U.smul_mem _ (h _ (by omega)))

end Poles

theorem geometric_mem {K : Type} [Field K] [Algebra ℝ K] {k : Subfield K} {U : Submodule k K} [FiniteDimensional k U] {s : ℕ → ℝ}
    (g : (fun r => (s r : ℂ)) ∈ geometric) (h : ∀ᶠ r in atTop, algebraMap ℝ K (s r) ∈ U) (r) :
    algebraMap ℝ K (s r) ∈ U ∧ IsAlgebraic k (algebraMap ℝ K (s r)) := by
  obtain ⟨c, sum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 g
  let j : ℂ →ₐ[ℝ] AlgebraicClosure K := IsAlgClosed.lift
  let i := IsScalarTower.toAlgHom k K (AlgebraicClosure K)
  have e (r) : i (algebraMap ℝ K (s r)) = ∑ α ∈ c.support, j (c α) * j α ^ r := by
    refine ((IsScalarTower.algebraMap_apply ..).symm.trans (j.commutes (s r)).symm).trans ((congrArg j (congrFun sum r)).symm.trans ?_)
    simp [Finsupp.sum, IntermediateField.smul_def]
  have h' : ∀ᶠ r in atTop, i (algebraMap ℝ K (s r)) ∈ U.map i.toLinearMap := h.mono fun _ => Submodule.mem_map_of_mem
  have alg (α) (m : α ∈ c.support) := Poles.isAlgebraic_ratio e (j.injective.comp Units.val_injective) h' m (by simpa using m) (by simp)
  constructor
  · obtain ⟨x, m, e⟩ := Poles.mem_of_eventually e alg (by simp) h' r
    exact i.injective e ▸ m
  rw [← isAlgebraic_algHom_iff i i.injective, e]
  refine (IsIntegral.sum _ fun α m => .mul (IsAlgebraic.isIntegral ?_) ((alg α m).isIntegral.pow r)).isAlgebraic
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
  exact (mem_algebraicClosure_iff.1 (c α).2).ringHom_of_comp_eq (Rat.castHom k) j.toRingHom (RingHom.injective _) (Subsingleton.elim ..)

end FiniteCoverTheory.Isolation
