import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCorrespondencePrimePower

noncomputable section

namespace PadicSections
namespace G

open B

theorem primeKummerStepPartner_holds :
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (z : ℕ → k) (z' : ℕ → k'),
    towerPairHypotheses p l k L A k' L' A' al → isCompatiblePrimitiveRoots l z → isCompatiblePrimitiveRoots l z' →
    ∀ H : Subgroup (fullTowerGaloisGroup k L A l), IsOpen (H : Set (fullTowerGaloisGroup k L A l)) →
    ∀ (f : fixedLayer H) (f' : fixedLayer (partnerSubgroup₂ al H)),
      TowerKummerRelation al z z' H 1 (f : maximalProLExtension k L A l) (f' : maximalProLExtension k' L' A' l) →
    ∀ (w : maximalProLExtension k L A l) (w' : maximalProLExtension k' L' A' l), w ^ l = (f : maximalProLExtension k L A l) →
      w' ^ l = (f' : maximalProLExtension k' L' A' l) →
      fixedLayer (partnerSubgroup₂ al (stabilizerIn₂ H w)) = fixedLayer (stabilizerIn₂ (partnerSubgroup₂ al H) w') := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' h hz hz' H _ f f' hK w w' hw hw'
  obtain ⟨-, hl, -⟩ := h
  have e := layerKummerStepPartner_stab al z z' hz hz' H 1 f (f' : maximalProLExtension k' L' A' l) hK w w'
    (by rw [pow_one]; exact hw) (by rw [pow_one]; exact hw') hl
  rw [e]

end G
end PadicSections

end
