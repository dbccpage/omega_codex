import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.FrobeniusRelation
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ResidueFieldCard
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main

noncomputable section

namespace PadicSections
namespace G

theorem tame_relation_at_infinity : TameRelationAtInfinity := by
  intro p hp F _ _ _ w hw hz
  haveI := finite_residueField_below (ratFunc_isFunField F) w hw
  obtain ⟨φ, hφk, hφ⟩ := exists_frobenius_algClosure_pow_card w 1
  have hcard : Nat.card (IsLocalRing.ResidueField (HE.below w)) = Nat.card F := by
    apply card_residueField_eq_card_of_one_lt_valuation_X
    have hX : RatFunc.X ∉ HE.below w := by
      intro hm
      have h1 : HE.ratFuncVariableInClosure (F := F) ∈ w := hm
      exact absurd ((w.valuation_le_one_iff _).2 h1) (not_le.2 hz)
    exact not_le.1 (fun h => hX (((HE.below w).valuation_le_one_iff _).1 h))
  rw [pow_one, hcard] at hφ
  refine ⟨φ, hφk, fun g hg => ⟨(g ^ Nat.card F)⁻¹ * (φ * g * φ⁻¹),
    isWildInertia_pow_inv_mul_frobenius_conj hg.1 hg.2 hφk hφ, (mul_inv_cancel_left _ _).symm⟩⟩

end G
end PadicSections
