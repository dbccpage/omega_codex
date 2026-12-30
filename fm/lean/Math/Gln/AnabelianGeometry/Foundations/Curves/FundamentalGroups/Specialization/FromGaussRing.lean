import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.SplitDiscs
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.SameResidue
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.ConjugationAction.Main

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace InertiaActionGluing

section Gen
variable {K : Type} [Field K] (U : ValuationSubring K)

theorem lt_one_iff (z : K) : U.valuation z < 1 ↔ z ∈ U ∧ (z = 0 ∨ z⁻¹ ∉ U) := by
  constructor
  · intro h
    refine ⟨(U.valuation_le_one_iff _).1 h.le, ?_⟩
    by_cases hz : z = 0
    · exact Or.inl hz
    · right; intro hi
      have h1 : U.valuation z * U.valuation z⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hz, map_one]
      have h2 : U.valuation z * U.valuation z⁻¹ ≤ U.valuation z :=
        mul_le_of_le_one_right' ((U.valuation_le_one_iff _).2 hi)
      rw [h1] at h2
      exact absurd h (not_lt.2 h2)
  · rintro ⟨hz, h0 | hi⟩
    · simp [h0]
    · refine lt_of_le_of_ne ((U.valuation_le_one_iff _).2 hz) fun he => hi ?_
      rw [← U.valuation_le_one_iff, map_inv₀, he, inv_one]

theorem small_map (σ : K ≃+* K) (hσ : ∀ a, σ a ∈ U ↔ a ∈ U) (z : K) :
    U.valuation (σ z) < 1 ↔ U.valuation z < 1 := by
  rw [lt_one_iff, lt_one_iff, hσ, ← map_inv₀, hσ, map_eq_zero_iff σ σ.injective]

def ActsTriviallyOnResidueField (t : K ≃+* K) : Prop := ∀ m ∈ U, U.valuation (t m - m) < 1

variable {U}

theorem small_sub {a b c : K} (h1 : U.valuation (a - b) < 1) (h2 : U.valuation (b - c) < 1) :
    U.valuation (a - c) < 1 := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact lt_of_le_of_lt (U.valuation.map_add _ _) (max_lt h1 h2)

theorem stabilizes_maps {t : K ≃+* K} (ht : ActsTriviallyOnResidueField U t) {m : K} (hm : m ∈ U) : t m ∈ U :=
  ConstantPointResidues.mem_of_small hm (ht m hm)

theorem pres_of {t : K ≃+* K} (ht : ActsTriviallyOnResidueField U t) (ht' : ActsTriviallyOnResidueField U t.symm) (a : K) : t a ∈ U ↔ a ∈ U :=
  ⟨fun h => by simpa using stabilizes_maps ht' h, stabilizes_maps ht⟩

theorem actsTriviallyOnResidueField_conj {t t' σ : K ≃+* K} (hσ : ∀ a, σ a ∈ U ↔ a ∈ U) (ht : ActsTriviallyOnResidueField U t)
    (h : ∀ m, t' m = σ (t (σ.symm m))) : ActsTriviallyOnResidueField U t' := by
  intro m hm
  have hn : σ.symm m ∈ U := (hσ _).1 (by rw [σ.apply_symm_apply]; exact hm)
  have e : t' m - m = σ (t (σ.symm m) - σ.symm m) := by
    rw [h, map_sub, σ.apply_symm_apply]
  rw [e, small_map U σ hσ]
  exact ht _ hn

end Gen

section Loc
variable {L Om : Type} [Field L] [Field Om] [Algebra L Om]

theorem inv_mem_in {O : ValuationSubring Om} {γ : Om ≃ₐ[L] Om} (hγ : γ ∈ ConstantsInertiaGroup (L := L) O) :
    γ⁻¹ ∈ ConstantsInertiaGroup (L := L) O := by
  have e : ∀ c, γ (γ⁻¹ c) = c := fun c => γ.apply_symm_apply c
  refine ⟨fun c => ?_, fun c hc => ?_⟩
  · have := hγ.1 (γ⁻¹ c); rw [e] at this; exact this.symm
  · have hd : γ⁻¹ c ∈ O := by have := hγ.1 (γ⁻¹ c); rw [e] at this; exact this.1 hc
    have h := hγ.2 _ hd
    rw [e] at h
    rw [← Valuation.map_neg, neg_sub]; exact h

end Loc

end InertiaActionGluing
end K
end PadicSections

end
