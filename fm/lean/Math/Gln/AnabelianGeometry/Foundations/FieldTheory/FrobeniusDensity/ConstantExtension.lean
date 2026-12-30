import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.FrobeniusPowers

noncomputable section

namespace PadicSections.G.FiniteConstantSubfields

open HE

theorem pow_pow_self {R : Type} [Monoid R] {x : R} {N : ℕ} (h : x ^ N = x) (j : ℕ) :
    x ^ (N ^ j) = x := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, pow_mul, ih, h]

variable (ka : Type) [Field ka] [Fintype ka] (K : Type) [Field K] [Algebra ka K]

def km (m : ℕ) : IntermediateField ka (Cl K) :=
  (AlgHom.equalizer (FiniteField.frobeniusAlgHom ka (Cl K) ^ m) (AlgHom.id ka (Cl K))).toIntermediateField
    (by
      intro x hx
      have hx' : (FiniteField.frobeniusAlgHom ka (Cl K) ^ m) x = x := hx
      show (FiniteField.frobeniusAlgHom ka (Cl K) ^ m) x⁻¹ = x⁻¹
      rw [map_inv₀, hx'])

variable {ka K}

theorem mem_constantExtension_iff {m : ℕ} {x : Cl K} : x ∈ km ka K m ↔ x ^ (Fintype.card ka ^ m) = x := by
  show (FiniteField.frobeniusAlgHom ka (Cl K) ^ m) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

theorem km_le_km_mul (m j : ℕ) : km ka K m ≤ km ka K (m * j) := by
  intro x hx
  rw [mem_constantExtension_iff] at hx ⊢
  rw [pow_mul]
  exact pow_pow_self hx j

theorem finite_constantExtension {m : ℕ} (hm : 1 ≤ m) : Finite (km ka K m) := by
  classical
  have hq : 1 < Fintype.card ka := Fintype.one_lt_card
  set P : Polynomial (Cl K) := Polynomial.X ^ (Fintype.card ka ^ m) - Polynomial.X with hP
  have hP0 : P ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero (Cl K) (by omega) hq
  have hsub : ((km ka K m : IntermediateField ka (Cl K)) : Set (Cl K)) ⊆ (P.roots.toFinset : Set (Cl K)) := by
    intro x hx
    have hx' : x ^ (Fintype.card ka ^ m) = x := mem_constantExtension_iff.mp hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, hP]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx', sub_self]
  exact Set.finite_coe_iff.mpr ((P.roots.toFinset.finite_toSet).subset hsub)

theorem map_mem_constantExtension₂ (g : GK K) {m : ℕ} {x : Cl K} (hx : x ∈ km ka K m) : g x ∈ km ka K m := by
  rw [mem_constantExtension_iff] at hx ⊢
  rw [← map_pow, hx]

theorem kSet_iff (p : ℕ) (f : ℕ) (hf : 1 ≤ f) (hq : Fintype.card ka = p ^ f) (x : Cl K) :
    x ∈ kSet (K := K) p ↔ ∃ m : ℕ, 1 ≤ m ∧ x ∈ km ka K m := by
  constructor
  · rintro ⟨n, hn, h⟩
    refine ⟨n, hn, ?_⟩
    rw [mem_constantExtension_iff, hq, ← pow_mul, mul_comm, pow_mul]
    exact pow_pow_self h f
  · rintro ⟨m, hm, h⟩
    rw [mem_constantExtension_iff, hq, ← pow_mul] at h
    exact ⟨f * m, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), h⟩

end PadicSections.G.FiniteConstantSubfields
