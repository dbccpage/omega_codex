import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityDegree.Descent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussFieldAbelConverse Filter Topology
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]

theorem descentTheorem_of_etaFormProperties_atEveryPrime (hEta : EtaFormProperties) (hN : NaturalityStatement) (hR : RestrictionStatement) (hA : AxFixedFieldsTwistedInvariantsAtEveryPrime) :
    DescentTheoremAtEveryPrime := by
  intro p _ CC _ _ _ _ _ S A res ε D h ρ P hp3 hres hε hD hP
  have hAx := hA p CC S A res hp3 hres
  refine ⟨fun i => hom_geometricComponent hR A hres hP i,
    fun σ i k => eta_geometricComponent_equivariant hEta hN hR A hres hε hD hP σ i k, fun w hw k => ?_,
    fun m w hm hw k => ?_⟩
  · apply hAx.2.1
    intro σ
    have h1 := weightedEtaCoeff_weight_relation hEta hN hR A hres hε hD hP 1 w hw σ k
    rw [zpow_one] at h1
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (zp_unit_mul_zp_inv S _)) h1
  · apply (hAx.2.2 ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ)).1 (m - 1) _
      (sub_ne_zero.mpr hm)
    intro σ _
    have h1 := weightedEtaCoeff_weight_relation hEta hN hR A hres hε hD hP m w hw σ k
    have hu := zp_unit_mul_zp_inv S (inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p))
    rw [zpow_sub_one, Units.val_mul, map_mul]
    linear_combination (S.zp (((inertiaCyclotomicChar p (res σ : padicInertiaSubgroup p))⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * h1 +
      weightedEtaCoeff A ε D P w k * hu

end AbsoluteGrothendieck.GaussFieldAbelConverse.StabilityDegree

end
