import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.FrobeniusPolynomial

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem le_card_pow_eq_self_of_card_eq_pow {F : Type*} [Field F] [Finite F] (Q k : ℕ) (hQ : 2 ≤ Q) (hk : 1 ≤ k)
    (hc : Nat.card F = Q ^ k) : Q ≤ Nat.card {a : F // a ^ Q = a} := by
  haveI := Fintype.ofFinite F
  have hc' : Fintype.card F = Q ^ k := by rw [← Nat.card_eq_fintype_card, hc]
  have h1 : 1 < Q := by omega
  have h1' : 1 < Q ^ k := Nat.one_lt_pow (by omega) h1
  obtain ⟨Z, hZ⟩ := X_pow_sub_X_dvd_X_pow_pow_sub_X (F := F) Q k
  have hP0 : (X ^ (Q ^ k) - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F h1'
  have hY0 : (X ^ Q - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F h1
  have hZ0 : Z ≠ 0 := by rintro rfl; rw [mul_zero] at hZ; exact hP0 hZ
  have hroots : (X ^ (Q ^ k) - X : F[X]).roots = Finset.univ.val := by
    rw [← hc']; exact FiniteField.roots_X_pow_card_sub_X F
  have hnd : (X ^ (Q ^ k) - X : F[X]).roots.Nodup := by rw [hroots]; exact Finset.univ.nodup
  have hcardP : (X ^ (Q ^ k) - X : F[X]).roots.card = Q ^ k := by
    rw [hroots, Finset.card_val, Finset.card_univ, hc']
  have hdeg : (X ^ (Q ^ k) - X : F[X]).natDegree = (X ^ Q - X : F[X]).natDegree + Z.natDegree := by
    rw [hZ, natDegree_mul hY0 hZ0]
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq F h1', FiniteField.X_pow_card_sub_X_natDegree_eq F h1] at hdeg
  have hrm : (X ^ (Q ^ k) - X : F[X]).roots = (X ^ Q - X : F[X]).roots + Z.roots := by
    rw [hZ, roots_mul (by rw [← hZ]; exact hP0)]
  have hY1 : (X ^ Q - X : F[X]).roots.card ≤ Q := by
    have := card_roots' (X ^ Q - X : F[X])
    rwa [FiniteField.X_pow_card_sub_X_natDegree_eq F h1] at this
  have hZ1 := card_roots' Z
  have hcY : (X ^ Q - X : F[X]).roots.card = Q := by
    have := congrArg Multiset.card hrm
    rw [Multiset.card_add, hcardP] at this
    omega
  have hndY : (X ^ Q - X : F[X]).roots.Nodup :=
    Multiset.nodup_of_le (by rw [hrm]; exact Multiset.le_add_right _ _) hnd
  have hfc : (X ^ Q - X : F[X]).roots.toFinset.card = Q := by
    rw [Multiset.toFinset_card_of_nodup hndY, hcY]
  have hsub : ∀ w ∈ (X ^ Q - X : F[X]).roots.toFinset, w ^ Q = w := by
    intro w hw
    rw [Multiset.mem_toFinset, mem_roots hY0] at hw
    simpa [sub_eq_zero] using hw
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc Q = (X ^ Q - X : F[X]).roots.toFinset.card := hfc.symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsub w hw

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
