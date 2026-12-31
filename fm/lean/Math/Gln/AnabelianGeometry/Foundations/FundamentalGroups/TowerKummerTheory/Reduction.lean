import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.KummerImage
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

def TowerPlacesLieOverLayer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twTowHyp k L A l S → ∀ H : Subgroup (towerGaloisGroup₂ k L A l S),
    IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) →
    letI := layerConstantAlgebra H
    (∀ W : towerPlace k L A l S, ∃ V : HPlace k (towerLayerField H),
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1) ∧
    ∀ V : HPlace k (towerLayerField H), ∃ W : towerPlace k L A l S,
      W.1.comap (algebraMap (towerLayerField H) (twT k L A l S)) = V.1

theorem kummerPicTorsionCount_of_places (hK : TowerKummerTheory) (hC : CanonicalGeneratorExistsUnique) (hD : PadicSections.V.PrincipalDivisorDegreeZero₄.{0})
    (hFun : LayerIsFunctionField) (hPl : TowerPlacesLieOverLayer) : KummerPicTorsionCount := by
  intro k L A _ _ _ _ _ l S hT H hH
  letI := layerConstantAlgebra H
  obtain ⟨hk, -, hLf, hA, hAlg, hl, hl0, -⟩ := id hT
  haveI := hk
  have hb : twBase k L A l := ⟨hk, hLf, hA, hAlg, hl, hl0⟩
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hFH : IsFunField k (towerLayerField H) := (hFun k L A l S hT H hH).1
  have hex := (PadicSections.V.CBaseT_base k (towerLayerField H) hFH).2.1
  obtain ⟨hDown, hUp⟩ := hPl k L A l S hT H hH
  have h1 := card_characters_eq_card_divisibleDivisorUnits_quot hK hb z hz H hH hC hex hDown hUp
  have h2 := card_divisibleDivisorUnits_quot_eq_picTorsion PadicSections.V.CBaseT_base hD hFH (pow_pos hl.pos 1)
  have e1 : Nat.card (unramifiedZModCharacters H (l ^ 1)) = Nat.card (unramifiedZModCharacters H l) := by rw [pow_one]
  have e2 : Nat.card (Pic0Tors k (towerLayerField H) (l ^ 1)) = Nat.card (Pic0Tors k (towerLayerField H) l) := by
    rw [pow_one]
  show Nat.card (unramifiedZModCharacters H l) = Nat.card (Pic0Tors k (towerLayerField H) l)
  rw [← e1, ← e2, h1, h2]

end G
end PadicSections

end
