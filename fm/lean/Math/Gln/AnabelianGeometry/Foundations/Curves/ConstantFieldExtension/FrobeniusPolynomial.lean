import Mathlib

noncomputable section
open scoped Classical
open Polynomial

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem pow_pow_eq_self_of_pow_eq_self₂ {M : Type*} [Monoid M] (a : M) (Q : ℕ) (h : a ^ Q = a) :
    ∀ k : ℕ, a ^ (Q ^ k) = a
  | 0 => by simp
  | k + 1 => by rw [pow_succ, pow_mul, pow_pow_eq_self_of_pow_eq_self₂ a Q h k, h]

theorem exists_eq_of_pow_eq_self_of_card_eq {A F : Type*} [Field F] [Finite A] (ψ : A → F)
    (hψ : Function.Injective ψ) (N : ℕ) (h2 : 2 ≤ N) (hN : Nat.card A = N)
    (hr : ∀ a, ψ a ^ N = ψ a) (z : F) (hz : z ^ N = z) : ∃ a, ψ a = z := by
  haveI := Fintype.ofFinite A
  have h1 : 1 < N := by omega
  set T := ((X ^ N - X : F[X]).roots.toFinset) with hT
  have hne := FiniteField.X_pow_card_sub_X_ne_zero F h1
  have hmem : ∀ w : F, w ^ N = w → w ∈ T := by
    intro w hw
    rw [hT, Multiset.mem_toFinset, mem_roots hne]
    simp [hw]
  have hTc : T.card ≤ N := by
    calc T.card ≤ (X ^ N - X : F[X]).roots.card := Multiset.toFinset_card_le _
      _ ≤ (X ^ N - X : F[X]).natDegree := card_roots' _
      _ = N := FiniteField.X_pow_card_sub_X_natDegree_eq F h1
  set S := Finset.univ.image ψ
  have hS : S ⊆ T := by
    intro w hw
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hw
    exact hmem _ (hr a)
  have hSc : S.card = N := by
    rw [Finset.card_image_of_injective _ hψ, Finset.card_univ, ← Nat.card_eq_fintype_card, hN]
  have hEq : S = T := Finset.eq_of_subset_of_card_le hS (by omega)
  have hzT := hmem z hz
  rw [← hEq] at hzT
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hzT
  exact ⟨a, ha⟩

theorem X_pow_sub_X_dvd_X_pow_pow_sub_X {F : Type*} [Field F] (Q k : ℕ) :
    (X ^ Q - X : F[X]) ∣ X ^ (Q ^ k) - X := by
  rw [← AdjoinRoot.mk_eq_zero]
  have h : (AdjoinRoot.root (X ^ Q - X : F[X])) ^ Q = AdjoinRoot.root (X ^ Q - X : F[X]) := by
    have := AdjoinRoot.mk_self (f := (X ^ Q - X : F[X]))
    rw [map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero] at this
    exact this
  rw [map_sub, map_pow, AdjoinRoot.mk_X, pow_pow_eq_self_of_pow_eq_self₂ _ Q h k, sub_self]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
