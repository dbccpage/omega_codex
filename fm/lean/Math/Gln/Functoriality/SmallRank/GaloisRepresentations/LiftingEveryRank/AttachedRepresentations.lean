import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.HeckeCharacterTwist
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.SelfTwistTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Main

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.E

theorem attachedPropertiesHalfExponent_holds (I : PolarisedDeformation.IsobaricInputs) : At := fun _ _ _ _ _ _ π _ R =>
  ⟨fun e' he => he ▸ HalfExponentBaseChange.att_two_mul_iff π _ e' R, fun hn u h =>
    ⟨fun _ _ π' hK => HalfExponentBaseChange.baseChange_iff_isAttachedHalfExponent hn h π' hK, fun _ _ _ a => HalfExponentBaseChange.att_twist_heckeCharacter I.glob hn h a,
      fun c θ hθ => HalfExponentBaseChange.tw_clause h c θ hθ, fun R' h' => HalfExponentBaseChange.uniq hn h R' h',
      fun _ r i => HalfExponentBaseChange.isAttachedHalfExponent_of_iso h r i, fun _ u' h' => HalfExponentBaseChange.eq_of_attached_of_unitary I.smo hn u u' h h',
      fun _ _ t i => HalfExponentBaseChange.exists_unitary_baseChange_of_tower I.glob I.bc I.desc hn t u h i⟩⟩

end AutomorphyLifting.E
