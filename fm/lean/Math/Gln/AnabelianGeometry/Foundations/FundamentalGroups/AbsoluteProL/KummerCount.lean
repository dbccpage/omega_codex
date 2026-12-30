import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.InertiaStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem kummerCountAllPlaces_holds (hK : TowerKummerTheory) : KummerCountAllPlaces := by
  intro k L A _ _ _ _ _ l hb _ H hH
  letI := layerConstantAlgebra H
  obtain ⟨hk, hLf, hA, hAlg, hl, hl0⟩ := id hb
  haveI := hk
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hk hLf H hH
  have hex := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  have hDown := towerPlace_restricts_to_layer hAlg H
  have hUp := layerPlace_extends_to_tower H
  have h1 := card_characters_eq_card_divisibleDivisorUnits_quot hK hb z hz H hH canonical_inertia_generators hex hDown hUp
  have h2 := card_divisibleDivisorUnits_quot_eq_picTorsion PadicSections.V.CBaseT_base
    (PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed) hFH (pow_pos hl.pos 1)
  have e1 : Nat.card (unramifiedZModCharacters H (l ^ 1)) = Nat.card (unramifiedZModCharacters H l) := by rw [pow_one]
  have e2 : Nat.card (Pic0Tors k (towerLayerField H) (l ^ 1)) = Nat.card (Pic0Tors k (towerLayerField H) l) := by
    rw [pow_one]
  show Nat.card (unramifiedZModCharacters H l) = Nat.card (Pic0Tors k (towerLayerField H) l)
  rw [← e1, ← e2, h1, h2]

end G
end PadicSections

end
