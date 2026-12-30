import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusOnUnits.KummerCharacterValueKey
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.CanonicalGeneratorConjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ResidueSequence.PlacesOfOpenSubgroup
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspAction

noncomputable section

namespace PadicSections
namespace G

open B

theorem kummerCharacter_unramified_iff : KummerUnramifiedIffDivisorDivisible := by
  intro k L A _ _ _ _ _ l S hT z hz r Wc c hWc hWu hcan H hH
  letI := layerConstantAlgebra H
  intro f hf ch hrel D hD
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  have key := secondnorKey_key hT z hz H hH f hf ch hrel D hD
  haveI := hB.1
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hB.1 hB.2.1 H hH
  obtain ⟨-, hUn, -⟩ := PadicSections.V.CBaseT_base k (towerLayerField H) hFH
  constructor
  · intro hU V
    by_cases hV : V ∈ layerPlaces₂ H
    · obtain ⟨W, hW⟩ := layerPlace_extends_to_tower H V
      obtain ⟨V₀, hV₀, hVV⟩ := hV
      have hWL : W.1.comap (algebraMap L (twT k L A l S)) = V₀.1 := by
        have e : W.1.comap (algebraMap L (twT k L A l S)) =
            V.1.comap (algebraMap L (towerLayerField H)) := by
          rw [← hW, ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq]
        exact e.trans hVV
      obtain ⟨i, hi, -⟩ := hWu V₀ hV₀
      obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds k L A l S hB (Wc i) W (by rw [hi, hWL])
      have hc := twCanConj k L A l S hB z hz (Wc i) W g (c i) hg (hcan i)
      have h0 := hU i g
      rw [placeElement_eq_conj_one] at h0
      exact (key W _ hc V hW).1 h0
    · obtain ⟨D', hD', hdiv⟩ := hf
      rw [PadicSections.K.HyperellipticPrincipalDivisors.div_unique hUn hD hD']
      exact hdiv V hV
  · intro hdv i w
    obtain ⟨V, hV⟩ := towerPlace_restricts_to_layer hT.2.2.2.2.1 H (ptCuspA_act w (Wc i))
    have hc := twCanConj k L A l S hB z hz (Wc i) (ptCuspA_act w (Wc i)) w (c i)
      (fun a => ptCuspA_mem_act w (Wc i) a) (hcan i)
    rw [placeElement_eq_conj_one]
    exact (key _ _ hc V hV).2 (hdv V)

end G
end PadicSections

end
