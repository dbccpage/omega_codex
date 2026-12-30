import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.SmallDegreePoints

noncomputable section
namespace PadicSections
namespace G
namespace ChebotarevResidueCount
open Polynomial

theorem pow_sub_lt {F : Type} [Field F] (A : ValuationSubring F) {b c : F} (hb : b ∈ A) (hc : c ∈ A)
    (h : A.valuation (b - c) < 1) (N : ℕ) : A.valuation (b ^ N - c ^ N) < 1 := by
  rw [← geom_sum₂_mul, map_mul]
  have hg : (∑ i ∈ Finset.range N, b ^ i * c ^ (N - 1 - i)) ∈ A :=
    A.toSubring.sum_mem fun i _ => A.mul_mem _ _ (A.toSubring.pow_mem hb _) (A.toSubring.pow_mem hc _)
  rw [mul_comm]
  exact mul_lt_one_of_lt_of_le h ((A.valuation_le_one_iff _).2 hg)

theorem res_iff {E : Type} [Field E] (v : ValuationSubring E) (N : ℕ) :
    (∀ a ∈ v, v.valuation (a ^ N - a) < 1) ↔ ∀ y : IsLocalRing.ResidueField v, y ^ N = y := by
  constructor
  · intro h y
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact h a.1 a.2
  · intro h a ha
    have e := h (IsLocalRing.residue v ⟨a, ha⟩)
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff] at e
    exact e

theorem mem_of_pow {E : Type} [Field E] (v : ValuationSubring E) {a : E} {N : ℕ} (hN : 2 ≤ N)
    (h : a ^ N = a) : a ∈ v := by
  by_cases h0 : a = 0
  · rw [h0]; exact v.zero_mem
  rcases v.mem_or_inv_mem a with h1 | h1
  · exact h1
  · have e : a = a⁻¹ ^ (N - 2) := by
      have e1 : a ^ (N - 1) = 1 := by
        have : a ^ (N - 1) * a = 1 * a := by rw [← pow_succ, Nat.sub_add_cancel (by omega), h, one_mul]
        exact mul_right_cancel₀ h0 this
      rw [inv_pow]; apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ', show N - 2 + 1 = N - 1 by omega, e1]
    rw [e]; exact v.pow_mem h1 _

theorem pow_ne_of_trans {ka E : Type} [Field ka] [Field E] [Algebra ka E] {t : E}
    (ht : Transcendental ka t) {N : ℕ} (hN : 1 < N) : t ^ N ≠ t := by
  intro h
  apply ht
  refine ⟨X ^ N - X, FiniteField.X_pow_card_sub_X_ne_zero ka hN, ?_⟩
  simp [h]

theorem card_res {ka E : Type} [Field ka] [Finite ka] [Field E] [Algebra ka E] (v : ValuationSubring E)
    {N : ℕ} (hN : 1 < N) (h : ∀ y : IsLocalRing.ResidueField v, y ^ N = y) :
    Finite (IsLocalRing.ResidueField v) ∧
      ∃ d : ℕ, 1 ≤ d ∧ Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ d := by
  classical
  have hfin : Finite (IsLocalRing.ResidueField v) := ChebotarevSmallDegreeRoots.fin_of_pow hN h
  refine ⟨hfin, ?_⟩
  have := Fintype.ofFinite ka
  have := Fintype.ofFinite (IsLocalRing.ResidueField v)
  have hq : 2 ≤ Nat.card ka := Finite.one_lt_card_iff_nontrivial.2 inferInstance
  have hmem : ∀ c : ka, algebraMap ka E c ∈ v.toSubring := fun c =>
    mem_of_pow v hq (by rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card])
  let _ : Algebra ka (IsLocalRing.ResidueField v) :=
    ((IsLocalRing.residue v).comp ((algebraMap ka E).codRestrict v.toSubring hmem)).toAlgebra
  have e := Module.card_eq_pow_finrank (K := ka) (V := IsLocalRing.ResidueField v)
  refine ⟨Module.finrank ka (IsLocalRing.ResidueField v), ?_, ?_⟩
  · by_contra h0
    push Not at h0
    have h1 : Fintype.card (IsLocalRing.ResidueField v) = 1 := by
      rw [e, Nat.lt_one_iff.1 h0, pow_zero]
    have h2 := Fintype.one_lt_card (α := IsLocalRing.ResidueField v)
    omega
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, e]

end ChebotarevResidueCount
end G
end PadicSections
