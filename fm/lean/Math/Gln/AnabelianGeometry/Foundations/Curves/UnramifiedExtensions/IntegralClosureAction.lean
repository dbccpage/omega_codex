import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNorm.PlacesAsPrimes
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

section

variable {k L M : Type} [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] [FiniteDimensional L M] [IsGalois L M]
  (V : HPlace k L) [Algebra V.1 M] [IsScalarTower V.1 L M] [IsDiscreteValuationRing V.1]

set_option linter.unusedSectionVars false

attribute [local instance] isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂

noncomputable def galoisActionIntegralClosure : MulSemiringAction (M ≃ₐ[L] M) (integralClosure V.1 M) :=
  IsIntegralClosure.MulSemiringAction V.1 L M (integralClosure V.1 M)

attribute [local instance] galoisActionIntegralClosure

theorem coe_smul_integralClosure (σ : M ≃ₐ[L] M) (b : integralClosure V.1 M) :
    ((σ • b : integralClosure V.1 M) : M) = σ (b : M) :=
  algebraMap_galRestrict_apply V.1 σ b

theorem galoisIntegralClosure_mem (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V)
    (x : integralClosure V.1 M) : x ∈ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal ↔ Q.1.valuation (x : M) < 1 :=
  LNormD_mem_m V Q hQ x

theorem galoisIntegralClosure_le (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V)
    (x : integralClosure V.1 M) : Q.1.valuation (x : M) ≤ 1 :=
  (Q.1.valuation_le_one_iff _).2 (LNormD_le V Q hQ x)

theorem galoisIntegralClosure_unit (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V)
    (x : integralClosure V.1 M) (hx : x ∉ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal) : Q.1.valuation (x : M) = 1 :=
  le_antisymm (galoisIntegralClosure_le V Q hQ x) (not_lt.1 fun h => hx ((galoisIntegralClosure_mem V Q hQ x).2 h))

theorem toweruC_key (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V) (τ : M ≃ₐ[L] M)
    (hτ : ∀ x : integralClosure V.1 M, Q.1.valuation (τ (x : M) - x) < 1)
    (a : M) (ha : a ∈ Q.1) : τ a ∈ Q.1 ∧ Q.1.valuation (τ a - a) < 1 := by
  rw [← integralClosure_sub_place_above V Q hQ, ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at ha
  obtain ⟨r, s, hs, rfl⟩ := ha
  change τ ((r : M) * (s : M)⁻¹) ∈ Q.1 ∧ Q.1.valuation (τ ((r : M) * (s : M)⁻¹) - (r : M) * (s : M)⁻¹) < 1
  have hS : Q.1.valuation (s : M) = 1 := galoisIntegralClosure_unit V Q hQ s hs
  have hR : Q.1.valuation (r : M) ≤ 1 := galoisIntegralClosure_le V Q hQ r
  have hS0 : (s : M) ≠ 0 := fun h => by rw [h, map_zero] at hS; exact zero_ne_one hS
  have hτS : Q.1.valuation (τ (s : M)) = 1 := by
    have e : τ (s : M) = (s : M) + (τ (s : M) - s) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left, hS]
    rw [hS]; exact hτ s
  have hτS0 : τ (s : M) ≠ 0 := fun h => by rw [h, map_zero] at hτS; exact zero_ne_one hτS
  have hτR : Q.1.valuation (τ (r : M)) ≤ 1 := by
    have e : τ (r : M) = (r : M) + (τ (r : M) - r) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hR (hτ r).le)
  rw [map_mul, map_inv₀]
  constructor
  · rw [← Q.1.valuation_le_one_iff, map_mul, map_inv₀, hτS, inv_one, mul_one]
    exact hτR
  · have e : τ (r : M) * (τ (s : M))⁻¹ - (r : M) * (s : M)⁻¹ =
        ((τ (r : M) - r) * s - r * (τ (s : M) - s)) * (τ (s : M) * s)⁻¹ := by
      field_simp
      ring
    rw [e, map_mul, map_inv₀, map_mul, hτS, hS, mul_one, inv_one, mul_one]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_mul, hS, mul_one]; exact hτ r
    · rw [map_mul]
      calc Q.1.valuation (r : M) * Q.1.valuation (τ (s : M) - s)
          ≤ 1 * Q.1.valuation (τ (s : M) - s) := mul_le_mul_left hR _
        _ < 1 := by rw [one_mul]; exact hτ s


theorem galoisIntegralClosure_hτ (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V) (σ : M ≃ₐ[L] M)
    (h : σ ∈ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.inertia (M ≃ₐ[L] M)) (x : integralClosure V.1 M) :
    Q.1.valuation (σ (x : M) - x) < 1 := by
  have := (galoisIntegralClosure_mem V Q hQ _).1 ((AddSubgroup.mem_inertia).1 h x)
  rwa [Subalgebra.coe_sub, coe_smul_integralClosure] at this

theorem integralClosure_inertia_of_place_over (Q : HPlace k M) (hQ : LNormA_res (F' := L) Q = V) (σ : M ≃ₐ[L] M) :
    σ ∈ galoisInertiaSet L M Q.1 ↔ σ ∈ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.inertia (M ≃ₐ[L] M) := by
  constructor
  · rintro ⟨-, h2⟩
    refine (AddSubgroup.mem_inertia).2 fun x => ?_
    change _ ∈ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal
    rw [galoisIntegralClosure_mem, Subalgebra.coe_sub, coe_smul_integralClosure]
    exact h2 _ (LNormD_le V Q hQ x)
  · intro h
    have hi : σ⁻¹ ∈ (HeightOnePrimeOfPlaceAbove₂ V Q hQ).asIdeal.inertia (M ≃ₐ[L] M) := inv_mem h
    refine ⟨fun a => ⟨fun ha => ?_, fun ha => (toweruC_key V Q hQ σ (galoisIntegralClosure_hτ V Q hQ σ h) a ha).1⟩,
      fun a ha => (toweruC_key V Q hQ σ (galoisIntegralClosure_hτ V Q hQ σ h) a ha).2⟩
    have := (toweruC_key V Q hQ σ⁻¹ (galoisIntegralClosure_hτ V Q hQ σ⁻¹ hi) _ ha).1
    rwa [AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at this

end

end G
end PadicSections
