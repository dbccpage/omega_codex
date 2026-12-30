import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.ConstantApproximation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualOfDivisibleGroup.Defs

noncomputable section

namespace PadicSections
namespace G

theorem rationalPlace_residueField_card : RationalPlaceResidueCard := by
  intro F _ _ t₀ w hw
  have hmem : ∀ y : RatFunc F, y ∈ HE.below w ↔ valuationRestrictRatFunc w y ≤ 1 := by
    intro y
    show algebraMap (RatFunc F) (HE.Cl (RatFunc F)) y ∈ w ↔ _
    exact (ValuationSubring.valuation_le_one_iff w _).symm
  let c0 : F →+* HE.below w := (algebraMap F (RatFunc F)).codRestrict (HE.below w)
    (fun a => (hmem _).2 (valuationRestrictRatFunc_const_le_one w a))
  let φ : F →+* IsLocalRing.ResidueField (HE.below w) := (IsLocalRing.residue (HE.below w)).comp c0
  have hmax : ∀ x : HE.below w, valuationRestrictRatFunc w (x : RatFunc F) < 1 →
      x ∈ IsLocalRing.maximalIdeal (HE.below w) := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨u, rfl⟩
    have e : ((u : HE.below w) : RatFunc F) * (((u⁻¹ : (HE.below w)ˣ) : HE.below w) : RatFunc F) = 1 :=
      congrArg (fun z : HE.below w => (z : RatFunc F)) (Units.mul_inv u)
    have h1 : valuationRestrictRatFunc w ((u : HE.below w) : RatFunc F) *
        valuationRestrictRatFunc w (((u⁻¹ : (HE.below w)ˣ) : HE.below w) : RatFunc F) = 1 := by
      rw [← map_mul, e, map_one]
    have h2 := (hmem _).1 ((u⁻¹ : (HE.below w)ˣ) : HE.below w).2
    have h3 := lt_of_le_of_lt (mul_le_of_le_one_right' h2) hx
    rw [h1] at h3
    exact lt_irrefl _ h3
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := exists_constant_approximation_ratFunc t₀ w hw z ((hmem _).1 z.2)
    refine ⟨a, ?_⟩
    show IsLocalRing.residue (HE.below w) (c0 a) = IsLocalRing.residue (HE.below w) z
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply hmax
    have e : ((c0 a - z : HE.below w) : RatFunc F) = -(z - algebraMap F (RatFunc F) a) := by
      show algebraMap F (RatFunc F) a - (z : RatFunc F) = _
      ring
    rw [e, Valuation.map_neg]
    exact ha
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.card_eq_of_bijective φ ⟨φ.injective, hsurj⟩).symm

end G
end PadicSections
