import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldCard
import Gln.AnabelianGeometry.Foundations.Curves.DivisorOfNorm.ResidueFieldsAbove

namespace PadicSections
namespace G

open PadicSections.H PadicSections.B IsDedekindDomain

theorem algebraMap_mem_valuationSubring_of_finite₃ {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]
    (V : ValuationSubring F) (c : k) : algebraMap k F c ∈ V := by
  by_cases hc : c = 0
  · rw [hc, map_zero]; exact V.zero_mem
  have h1 : (algebraMap k F c) ^ (Nat.card k - 1) = 1 := by
    have := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one c hc, map_one]
  have hn : 0 < Nat.card k - 1 := by
    have := Fintype.ofFinite k
    have := Fintype.one_lt_card (α := k)
    rw [Nat.card_eq_fintype_card]; omega
  have hi : IsIntegral V (algebraMap k F c) := by
    apply IsIntegral.of_pow hn
    rw [h1]; exact isIntegral_one
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hy]; exact y.2

section

variable {k F' F : Type} [Field k] [Finite k] [Field F'] [Field F] [Algebra k F'] [Algebra k F]
  [Algebra F' F] [IsScalarTower k F' F] [FiniteDimensional F' F] [Algebra.IsSeparable F' F]
  [Fact (IsFunField k F')]

@[reducible] noncomputable def PlaceRingAlgebra₂ (P : HPlace k F') : Algebra P.1 F :=
  ((algebraMap F' F).comp (algebraMap P.1 F')).toAlgebra

attribute [local instance 10] PlaceRingAlgebra₂

theorem place_isScalarTower (P : HPlace k F') : IsScalarTower P.1 F' F :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem place_isDiscreteValuationRing (P : HPlace k F') : IsDiscreteValuationRing P.1 :=
  place_isDiscreteValuationRing₂ (Fact.out : IsFunField k F') P

attribute [local instance] place_isScalarTower place_isDiscreteValuationRing isDedekindDomain_integralClosure_place₂ isFractionRing_integralClosure_place₂ finite_integralClosure_place₃ isTorsionFree_integralClosure_place

noncomputable def RelativeResidueDegree (Q : HPlace k F) : ℕ :=
  ResidueDegreeAbovePlace (LNormA_res (F' := F') Q) Q

theorem card_residueField_restrict (Q : HPlace k F) :
    Nat.card (IsLocalRing.ResidueField Q.1) =
      Nat.card (IsLocalRing.ResidueField (LNormA_res (F' := F') Q).1) ^ RelativeResidueDegree (F' := F') Q := by
  rw [← card_residueField_place_above (LNormA_res (F' := F') Q) Q rfl, card_quotient_eq_card_pow_inertiaDeg, RelativeResidueDegree,
    residueDegreeAbove_eq_of_restrict_eq _ rfl]
  rfl

theorem finite_residueField_restrict (Q : HPlace k F) (h : Finite (IsLocalRing.ResidueField Q.1)) :
    Finite (IsLocalRing.ResidueField (LNormA_res (F' := F') Q).1) := by
  have h0 : Nat.card (IsLocalRing.ResidueField Q.1) ≠ 0 := Nat.card_pos.ne'
  rw [← card_residueField_place_above (LNormA_res (F' := F') Q) Q rfl] at h0
  exact finite_quotient_maximalIdeal_of_finite_quotient _ _ (Nat.finite_of_card_ne_zero h0)

end

end G
end PadicSections
