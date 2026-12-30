import Mathlib

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

section
variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

theorem card_pow_char_eq_self₂ [IsAlgClosed k] : Nat.card {c : k // c ^ p = c} = p := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsep : (X ^ p - X : k[X]).Separable := galois_poly_separable p p dvd_rfl
  have hdeg : (X ^ p - X : k[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
  have h1 := card_rootSet_eq_natDegree (K := k) hsep (IsAlgClosed.splits _)
  rw [hdeg] at h1
  have hne : (X ^ p - X : k[X]) ≠ 0 := by
    intro h; rw [h, natDegree_zero] at hdeg; omega
  have h2 : Nat.card {c : k // c ^ p = c} = Nat.card ((X ^ p - X : k[X]).rootSet k) := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun c => ?_
    rw [mem_rootSet_of_ne hne]
    simp [sub_eq_zero]
  rw [h2, Nat.card_eq_fintype_card, h1]

theorem artinSchreier_surjective_of_isAlgClosed [IsAlgClosed k] (y : k) : ∃ b : k, b ^ p - b = y := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdeg0 : (X ^ p - X : k[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
  have hdeg : (X ^ p - X - C y : k[X]).natDegree = p := by
    rw [natDegree_sub_C, hdeg0]
  have hne : (X ^ p - X - C y : k[X]) ≠ 0 := fun h => by rw [h, natDegree_zero] at hdeg; omega
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (X ^ p - X - C y : k[X]) (by
    rw [degree_eq_natDegree hne, hdeg]; exact_mod_cast (show p ≠ 0 by omega))
  refine ⟨b, ?_⟩
  simpa [sub_eq_zero] using hb
end

section
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] (σ : k →+* k)

def toSemilinearOfSmul (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) : V →ₛₗ[σ] V where
  toFun := T
  map_add' := T.map_add
  map_smul' := hT

def semilinearQuotientMap (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (L : Submodule k V)
    (hL : ∀ v ∈ L, T v ∈ L) : (V ⧸ L) →+ (V ⧸ L) :=
  (L.mapQ L (toSemilinearOfSmul σ T hT) (fun v hv => hL v hv)).toAddMonoidHom

theorem semilinearQuotientMap_mk (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (L : Submodule k V)
    (hL : ∀ v ∈ L, T v ∈ L) (v : V) :
    semilinearQuotientMap σ T hT L hL (L.mkQ v) = L.mkQ (T v) := rfl

theorem semilinearQuotientMap_smul (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (L : Submodule k V)
    (hL : ∀ v ∈ L, T v ∈ L) (c : k) (x : V ⧸ L) :
    semilinearQuotientMap σ T hT L hL (c • x) = σ c • semilinearQuotientMap σ T hT L hL x :=
  (L.mapQ L (toSemilinearOfSmul σ T hT) (fun v hv => hL v hv)).map_smulₛₗ c x

theorem semilinearQuotientMap_iter (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v) (L : Submodule k V)
    (hL : ∀ v ∈ L, T v ∈ L) (i : ℕ) (v : V) :
    (semilinearQuotientMap σ T hT L hL)^[i] (L.mkQ v) = L.mkQ (T^[i] v) := by
  induction i generalizing v with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, semilinearQuotientMap_mk, ih]
end

end FunctionFieldLFunctionRoots
end G
end PadicSections
