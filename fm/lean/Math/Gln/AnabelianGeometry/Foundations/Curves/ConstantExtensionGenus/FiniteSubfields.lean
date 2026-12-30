import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.Galois

noncomputable section

namespace PadicSections
namespace G

open B ConstantElementsSubfield ConstantsAlgebraicClosure

section
variable (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]

theorem algebraicClosure_frobenius_pow_apply (N : ℕ) (x : AlgebraicClosure K) :
    letI := Fintype.ofFinite ka
    ((FiniteField.frobeniusAlgHom ka (AlgebraicClosure K)) ^ N) x = x ^ (Nat.card ka ^ N) := by
  letI := Fintype.ofFinite ka
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]

def FrobeniusFixedField (N : ℕ) : IntermediateField ka (AlgebraicClosure K) where
  carrier := {x | x ^ (Nat.card ka ^ N) = x}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [mul_pow, ha, hb]
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    letI := Fintype.ofFinite ka
    rw [← algebraicClosure_frobenius_pow_apply, map_add, algebraicClosure_frobenius_pow_apply, algebraicClosure_frobenius_pow_apply, ha, hb]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact zero_pow (pow_ne_zero _ (by have := Finite.one_lt_card (α := ka); omega))
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_ofPred_eq]
    have : c ^ (Nat.card ka ^ N) = c := by
      letI := Fintype.ofFinite ka
      rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_pow N c
    rw [← map_pow, this]
  inv_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [inv_pow, hx]

theorem mem_frobeniusFixedField_iff (N : ℕ) (x : AlgebraicClosure K) :
    x ∈ FrobeniusFixedField ka K N ↔ x ^ (Nat.card ka ^ N) = x := Iff.rfl

theorem finite_frobeniusFixedField (N : ℕ) (hN : 1 ≤ N) : Finite (FrobeniusFixedField ka K N) := by
  classical
  have hp : (Polynomial.X ^ (Nat.card ka ^ N) - Polynomial.X : Polynomial (AlgebraicClosure K)) ≠ 0 :=
    FiniteField.X_pow_card_pow_sub_X_ne_zero _ (by omega) Finite.one_lt_card
  have hfin : (FrobeniusFixedField ka K N : Set (AlgebraicClosure K)).Finite := by
    refine (Polynomial.roots (Polynomial.X ^ (Nat.card ka ^ N) - Polynomial.X :
      Polynomial (AlgebraicClosure K))).toFinset.finite_toSet.subset ?_
    intro x hx
    have hx' : x ^ (Nat.card ka ^ N) = x := hx
    simp [Multiset.mem_toFinset, Polynomial.mem_roots hp, sub_eq_zero, hx']
  exact hfin.to_subtype

theorem mem_constExt_of_mem_constSet (x : AlgebraicClosure K) (hx : x ∈ constSet ka (AlgebraicClosure K)) :
    x ∈ ConstantFieldCompositum₃ ka K := IntermediateField.subset_adjoin K _ hx

theorem frobeniusFixedField_mem_constExt (N : ℕ) (hN : 1 ≤ N) (x : FrobeniusFixedField ka K N) :
    (x : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K := mem_constExt_of_mem_constSet ka K _ ⟨N, hN, x.2⟩

def FrobeniusFixedInclusion (N : ℕ) (hN : 1 ≤ N) : FrobeniusFixedField ka K N →+* ConstantFieldCompositum₃ ka K where
  toFun x := ⟨x, frobeniusFixedField_mem_constExt ka K N hN x⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def FrobeniusFixedRestrict (N : ℕ) (hN : 1 ≤ N) (σ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K) :
    FrobeniusFixedField ka K N →ₐ[ka] FrobeniusFixedField ka K N :=
  { RingHom.codRestrict (((ConstantFieldCompositum₃ ka K).val.toRingHom).comp
        ((σ : ConstantFieldCompositum₃ ka K ≃+* ConstantFieldCompositum₃ ka K).toRingHom.comp (FrobeniusFixedInclusion ka K N hN)))
      (FrobeniusFixedField ka K N) (fun x => by
        show (σ (FrobeniusFixedInclusion ka K N hN x) : AlgebraicClosure K) ^ (Nat.card ka ^ N) = _
        have hx : (FrobeniusFixedInclusion ka K N hN x) ^ (Nat.card ka ^ N) = FrobeniusFixedInclusion ka K N hN x :=
          Subtype.ext (by
            rw [SubmonoidClass.coe_pow]
            exact x.2)
        rw [← SubmonoidClass.coe_pow, ← map_pow, hx]
        rfl) with
    commutes' := fun c => by
      apply Subtype.ext
      show (σ (FrobeniusFixedInclusion ka K N hN (algebraMap ka _ c)) : AlgebraicClosure K) =
        algebraMap ka (AlgebraicClosure K) c
      have h1 : FrobeniusFixedInclusion ka K N hN (algebraMap ka _ c) = algebraMap K (ConstantFieldCompositum₃ ka K)
          (algebraMap ka K c) := Subtype.ext (IsScalarTower.algebraMap_apply ka K _ c)
      rw [h1, σ.commutes]
      exact (IsScalarTower.algebraMap_apply ka K _ c).symm }

theorem frobeniusFixedRestrict_apply (N : ℕ) (hN : 1 ≤ N) (σ : ConstantFieldCompositum₃ ka K ≃ₐ[K] ConstantFieldCompositum₃ ka K)
    (x : FrobeniusFixedField ka K N) :
    (FrobeniusFixedRestrict ka K N hN σ x : AlgebraicClosure K) =
      (σ (FrobeniusFixedInclusion ka K N hN x) : AlgebraicClosure K) := rfl

end

end G
end PadicSections

end
