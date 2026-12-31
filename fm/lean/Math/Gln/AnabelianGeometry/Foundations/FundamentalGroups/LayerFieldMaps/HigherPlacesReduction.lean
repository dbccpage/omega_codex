import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.KummerCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.PlaceBijection

noncomputable section

namespace PadicSections
namespace G

open B

def PlacesConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F],
    Set.range (algebraMap K₁ F) = Set.range (algebraMap K₂ F) →
      ∃ τ : HPlace K₁ F ≃ HPlace K₂ F, ∀ V, (τ V).1 = V.1

def PrincipalDivisorConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F]
    (τ : HPlace K₁ F ≃ HPlace K₂ F), (∀ V, (τ V).1 = V.1) →
      ∀ D : HDiv K₁ F, D ∈ Prin K₁ F ↔ DivisorPushforward τ D ∈ Prin K₂ F

def LayerConstantsSameRange : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (H S : Subgroup (fullTowerGaloisGroup k L A l)) (hSH : S ≤ H),
    letI := layerConstantsAlgebra hSH
    Set.range (algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S)) =
      Set.range (algebraMap (fullTowerLayerConstants (fixedLayer S)) (fixedLayer S))

def LayerPlacesOverPlaces : Prop :=
  ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (be : fullTowerPlace k L A l ≃ fullTowerPlace k' L' A' l),
    towerPairHypotheses p l k L A k' L' A' al →
    ∀ H S : Subgroup (fullTowerGaloisGroup k L A l), ∀ hSH : S ≤ H,
    ∀ bH : layerPlace H ≃ layerPlace (partnerSubgroup₂ al H),
      (∀ W : fullTowerPlace k L A l, ∃ V : layerPlace H, liesOverLayerPlace H W V ∧ liesOverLayerPlace (partnerSubgroup₂ al H) (be W) (bH V)) →
    ∀ bS : layerPlace S ≃ layerPlace (partnerSubgroup₂ al S),
      (∀ W : fullTowerPlace k L A l, ∃ V : layerPlace S, liesOverLayerPlace S W V ∧ liesOverLayerPlace (partnerSubgroup₂ al S) (be W) (bS V)) →
      letI := layerInclusionAlgebra hSH; letI := layerConstantsAlgebra hSH
      letI := layerInclusionAlgebra (partnerSubgroup_mono al hSH); letI := layerConstantsAlgebra (partnerSubgroup_mono al hSH)
      ∀ (τ : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S) ≃ layerPlace S)
        (τ' : HPlace (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al S)) ≃ layerPlace (partnerSubgroup₂ al S)),
        (∀ V, (τ V).1 = V.1) → (∀ V, (τ' V).1 = V.1) →
        ∀ (V : layerPlace H) (V₁ : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer S)),
          PlaceLiesOver₂ V₁ V ↔ PlaceLiesOver₂ (τ'.symm (bS (τ V₁))) (bH V)

theorem upperLayerPlaces_of_constants_change (hT : PlacesConstantsChange) (hPr : PrincipalDivisorConstantsChange) (hR : LayerConstantsSameRange) (hO : LayerPlacesOverPlaces) :
    UpperLayerPlaceBijection := by
  intro hB hP _ p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hH hK hb hA hL H S hOH hOS hSH
    bH hW
  obtain ⟨bS, hWS⟩ := hB p l k L A k' L' A' al z z' be hH hb hA S hOS
  have hPS := hP p l k L A k' L' A' al be hH hL S hOS bS hWS
  letI := layerInclusionAlgebra hSH; letI := layerConstantsAlgebra hSH
  letI := layerInclusionAlgebra (partnerSubgroup_mono al hSH); letI := layerConstantsAlgebra (partnerSubgroup_mono al hSH)
  obtain ⟨τ, hτ⟩ := hT _ _ _ (hR k L A l H S hSH)
  obtain ⟨τ', hτ'⟩ := hT _ _ _ (hR k' L' A' l (partnerSubgroup₂ al H) (partnerSubgroup₂ al S) (partnerSubgroup_mono al hSH))
  refine ⟨τ.trans (bS.trans τ'.symm), fun D => ?_, fun V V₁ => ?_⟩
  · have h1 := hPr _ _ _ τ hτ D
    have h2 := hPS (DivisorPushforward τ D)
    have hτs : ∀ V, (τ'.symm V).1 = V.1 := fun V => by
      rw [← hτ' (τ'.symm V), Equiv.apply_symm_apply]
    have h3 := hPr _ _ _ τ'.symm hτs (DivisorPushforward bS (DivisorPushforward τ D))
    have e : DivisorPushforward (τ.trans (bS.trans τ'.symm)) D = DivisorPushforward τ'.symm (DivisorPushforward bS (DivisorPushforward τ D)) := by
      simp only [DivisorPushforward, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp]
      rfl
    rw [e, h1, h2, h3]
  · exact hO p l k L A k' L' A' al be hH H S hSH bH hW bS hWS τ τ' hτ hτ' V V₁

end G
end PadicSections

end
