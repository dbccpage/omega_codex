import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerBounds.IntermediateField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCriterion.FiniteLayer

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

open B

variable {K F E : Type} [Field K] [Field F] [Algebra K F] [Field E] [Algebra F E] {l : ℕ}
  {S : Set (HPlace K F)}

theorem kummerRoot_order_dvd_fixedField_open (hK : IsAlgClosed K) (hF : IsFunField K F) (hEc : IsAlgClosed E)
    (hA : Algebra.IsAlgebraic F E) (hl : l.Prime) (hlK : (l : K) ≠ 0)
    (H : Subgroup (towerGaloisGroup₂ K F E l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ K F E l S)))
    (y : twT K F E l S) (f : IntermediateField.fixedField H) (hyf : y ^ l = (f : twT K F E l S))
    (hf0 : f ≠ 0) :
    letI : Algebra K (IntermediateField.fixedField H) :=
      ((algebraMap F (IntermediateField.fixedField H)).comp (algebraMap K F)).toAlgebra
    ∀ D : HDiv K (IntermediateField.fixedField H), IsDivOf K _ f D →
      ∀ W : HPlace K (IntermediateField.fixedField H),
        (¬ ∃ V ∈ S, W.1.comap (algebraMap F (IntermediateField.fixedField H)) = V.1) →
          (l : ℤ) ∣ D W := by
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  intro D hD W hW
  haveI := hK
  have hB : twBase K F E l := ⟨hK, hF, hEc, hA, hl, hlK⟩
  have hLay := twLayer K F E l S hB H hH
  have hM : IsFunField K (towerLayerField H) := isFunField_openLayer hK hF H hH
  have hST : IsScalarTower F (towerLayerField H) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hHasAlgebraicEntries : Algebra.IsAlgebraic (towerLayerField H) E :=
    @Algebra.IsAlgebraic.tower_top F (towerLayerField H) E _ _ _ _ _ _ hST hA
  set u : (towerLayerField H)ˣ := Units.mk0 f hf0 with hudef
  have hu : ((y : E)) ^ (l ^ 1) = algebraMap (towerLayerField H) E (u : _) := by
    rw [pow_one]
    show ((y : E)) ^ l = (((f : twT K F E l S)) : E)
    rw [← hyf]
    rfl
  have hU := mem_kummerUnits_of_root_mem_tower towerUnramifiedOutside_holds hK hEc hHasAlgebraicEntries hM (layerPlaces₂ H) hl hlK 1 u (y : E) hu
    ((hLay (y : E)).2 y.2)
  obtain ⟨h, h0, hvh⟩ := (uset_iff hM (layerPlaces₂ H) l u).1 hU W
    (fun ⟨V0, h1, e⟩ => hW ⟨V0, h1, e⟩)
  obtain ⟨-, hunif, hdiv, -⟩ := PadicSections.V.CBaseT_base K (towerLayerField H) hM
  obtain ⟨Dh, hDh⟩ := hdiv h h0
  obtain ⟨t, ht⟩ := hunif W
  have hpos : 0 < W.1.valuation t := zero_lt_iff.2 (Voc_unif_ne_zero W ht)
  have e : W.1.valuation t ^ D W = W.1.valuation t ^ (Dh W * l) := by
    rw [← hD W t ht]
    change W.1.valuation (u : towerLayerField H) = _
    rw [hvh, hDh W t ht, ← zpow_natCast, ← zpow_mul]
  have := (zpow_right_strictAnti₀ hpos ht.1).injective e
  rw [this]
  exact Dvd.intro_left _ rfl

theorem kummerRootOrderDvdIntermediate_holds : KummerRootOrderDvdIntermediate := by
  intro K F E _ _ _ _ _ l S hK hF hEc hA hl hlK hS M hMfd y f hyf hf0
  haveI : IsGalois F (twT K F E l S) := isGalois_proLTower K F E l S
  obtain ⟨H, hH, rfl⟩ : ∃ H : Subgroup (towerGaloisGroup₂ K F E l S), IsOpen (H : Set (towerGaloisGroup₂ K F E l S)) ∧
      IntermediateField.fixedField H = M :=
    ⟨_, IntermediateField.fixingSubgroup_isOpen M, InfiniteGalois.fixedField_fixingSubgroup M⟩
  exact kummerRoot_order_dvd_fixedField_open hK hF hEc hA hl hlK H hH y f hyf hf0

end UltralimitFunctionField
end G
end PadicSections
