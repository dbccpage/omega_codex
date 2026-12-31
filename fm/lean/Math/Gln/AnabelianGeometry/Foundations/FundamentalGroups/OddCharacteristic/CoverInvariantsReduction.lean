import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCoversStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerRelation.TowerDivisible
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

set_option linter.style.haveILetI false

namespace PadicSections
namespace G

open B PadicSections.O

def SameAlgebraMapRange (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F] :
    Prop :=
  ∀ x : F, x ∈ Set.range (algebraMap K₁ F) ↔ x ∈ Set.range (algebraMap K₂ F)

def FunctionFieldConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F],
    SameAlgebraMapRange K₁ K₂ F → IsFunField K₁ F → IsFunField K₂ F

def PicHypConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F],
    SameAlgebraMapRange K₁ K₂ F → PicHyp K₁ F → PicHyp K₂ F

def GenusConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F],
    SameAlgebraMapRange K₁ K₂ F → ∀ g : ℤ, IsGenus K₁ F g → IsGenus K₂ F g

def AlgClosedConstantsChange : Prop :=
  ∀ (K₁ K₂ F : Type) [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F],
    SameAlgebraMapRange K₁ K₂ F → IsAlgClosed K₁ → IsAlgClosed K₂

def ExtensionSameCharacteristic : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [Algebra K F] (p : ℕ), CharP K p ↔ CharP F p

section
variable {K₁ K₂ F : Type} [Field K₁] [Field K₂] [Field F] [Algebra K₁ F] [Algebra K₂ F]

theorem sameAlgebraMapRange_symm (h : SameAlgebraMapRange K₁ K₂ F) : SameAlgebraMapRange K₂ K₁ F :=
  fun x => (h x).symm

def placeEquivOfSameRange (h : SameAlgebraMapRange K₁ K₂ F) : HPlace K₁ F ≃ HPlace K₂ F where
  toFun V := ⟨V.1, fun c => by
    obtain ⟨c₁, hc⟩ := (h _).2 ⟨c, rfl⟩
    rw [← hc]; exact V.2.1 c₁, V.2.2⟩
  invFun V := ⟨V.1, fun c => by
    obtain ⟨c₂, hc⟩ := (h _).1 ⟨c, rfl⟩
    rw [← hc]; exact V.2.1 c₂, V.2.2⟩
  left_inv V := rfl
  right_inv V := rfl

end

theorem mem_range_algebraMap_subfield_iff {F : Type} [Field F] (C : Subfield F) :
    ∀ x : F, x ∈ Set.range (algebraMap C F) ↔ x ∈ C := by
  intro x
  constructor
  · rintro ⟨c, rfl⟩; exact c.2
  · intro h; exact ⟨⟨x, h⟩, rfl⟩

theorem sameAlgebraMapRange_of_isOntoLayerConstants {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {l : ℕ} (H : Subgroup (fullTowerGaloisGroup k L A l)) (k₀ : Type) [Field k₀] [Algebra k₀ (fixedLayer H)]
    (hk : isOntoLayerConstants H k₀) : SameAlgebraMapRange (fullTowerLayerConstants (fixedLayer H)) k₀ (fixedLayer H) :=
  fun x => (mem_range_algebraMap_subfield_iff _ x).trans (hk x).symm

theorem charP_fixedLayer (hC : ExtensionSameCharacteristic) {p l : ℕ} {k L A : Type} [Field k] [Field L]
    [Algebra k L] [Field A] [Algebra L A] (hs : fullTowerHypotheses p l k L A) (H : Subgroup (fullTowerGaloisGroup k L A l)) :
    CharP (fixedLayer H) p := by
  haveI : CharP k p := hs.2.1
  haveI : CharP L p := (hC k L p).1 inferInstance
  exact (hC L (fixedLayer H) p).1 inferInstance

theorem layerFieldHypotheses_of (hF : LayersAreFunFields) (hFun : FunctionFieldConstantsChange) (hPic : PicHypConstantsChange) (hAC : AlgClosedConstantsChange)
    (hC : ExtensionSameCharacteristic) : LayerFieldHypotheses := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH k₀ _ _ hk
  obtain ⟨h1, h2⟩ := hF p l k L A hp hl hlp hs H hH
  have hR := sameAlgebraMapRange_of_isOntoLayerConstants H k₀ hk
  haveI := charP_fixedLayer hC hs H
  exact ⟨hAC _ _ _ hR h1, (hC k₀ (fixedLayer H) p).2 inferInstance,
    hPic _ _ _ hR (hs.2.2.2.2.2 H hH).1, hFun _ _ _ hR h2⟩

theorem layerConstantsSurjective_holds : LayerConstantsSurjective := by
  intro p l k L A _ _ _ _ _ _ H H₁ hle
  letI := upperLayerConstantsAlgebra hle
  intro x
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨a, ha⟩ := c.2
    refine ⟨a, Subtype.ext ?_⟩
    have e := congrArg (fun y : fixedLayer H => (y : maximalProLExtension k L A l)) ha
    exact e
  · rintro ⟨a, rfl⟩
    exact ⟨⟨algebraMap L (fixedLayer H) (algebraMap k L a), ⟨a, rfl⟩⟩, rfl⟩

theorem towerHasPrimePowerRoots_holds : TowerHasPrimePowerRoots := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs f j
  haveI : CharP k p := hs.2.1
  exact towerPrimeDivisible_holds l k L A hs.1 hs.2.2.2.1 hs.2.2.2.2.1 hl (natCast_prime_ne_zero_of_ne_char₂ hp hl hlp) f j

theorem layerPlaceBijectionOverConstants_of : LayerPlaceBijectionOverConstants := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hP _ hA H hH k₀ k₀' _ _ _ _
    hk hk'
  obtain ⟨β, hβ⟩ := exists_layer_place_bijection (p := p) al be hP hA.1 H hH
  let e₁ := placeEquivOfSameRange (sameAlgebraMapRange_of_isOntoLayerConstants H k₀ hk)
  let e₂ := placeEquivOfSameRange (sameAlgebraMapRange_of_isOntoLayerConstants (partnerSubgroup₂ al H) k₀' hk')
  refine ⟨(e₁.symm.trans β).trans e₂, fun W P hW => ?_⟩
  exact hβ W (e₁.symm P) hW

theorem partnerLayerGenusEq_of (hF : LayersAreFunFields) (hFun : FunctionFieldConstantsChange) (hG : GenusConstantsChange) (hAC : AlgClosedConstantsChange) :
    PartnerLayerGenusEq := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be hP _ H hH k₀ k₀' _ _ _ _
    hk hk'
  obtain ⟨hp, hl, hlp, hs1, hs2, -, hRk⟩ := hP
  have hH' := isOpen_partnerSubgroup_of_isOpen al H hH
  obtain ⟨a1, a2⟩ := hF p l k L A hp hl hlp hs1 H hH
  obtain ⟨b1, b2⟩ := hF p l k' L' A' hp hl hlp hs2 (partnerSubgroup₂ al H) hH'
  have hR := sameAlgebraMapRange_of_isOntoLayerConstants H k₀ hk
  have hR' := sameAlgebraMapRange_of_isOntoLayerConstants (partnerSubgroup₂ al H) k₀' hk'
  obtain ⟨g, hg⟩ := (@PadicSections.V.CBaseT_base (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) _ a1 _ _ a2).1
  have hg' : IsGenus (fullTowerLayerConstants (fixedLayer (partnerSubgroup₂ al H))) (fixedLayer (partnerSubgroup₂ al H)) (g : ℤ) :=
    ((hRk H hH).1 g).1 hg
  have := hAC _ _ _ hR a1
  have := hAC _ _ _ hR' b1
  have c1 := hFun _ _ _ hR a2
  have c2 := hFun _ _ _ hR' b2
  obtain ⟨K₁, hK₁⟩ := PadicSections.K.riemannRoch_algClosed k₀ (fixedLayer H) c1 g (hG _ _ _ hR g hg)
  obtain ⟨K₂, hK₂⟩ := PadicSections.K.riemannRoch_algClosed k₀' (fixedLayer (partnerSubgroup₂ al H)) c2 g (hG _ _ _ hR' g hg')
  have d1 := hG _ _ _ hR g hg
  have d2 := hG _ _ _ hR' g hg'
  exact ⟨g, ⟨K₁, fun D => ⟨(d1.1 D).1, hK₁ D⟩⟩, ⟨K₂, fun D => ⟨(d2.1 D).1, hK₂ D⟩⟩⟩

theorem layer_cover_facts_of_fields_and_constants_change (hF : LayersAreFunFields) (hFun : FunctionFieldConstantsChange) (hPic : PicHypConstantsChange)
    (hG : GenusConstantsChange) (hAC : AlgClosedConstantsChange) (hC : ExtensionSameCharacteristic) :
    LayerFieldHypotheses ∧ LayerConstantsSurjective ∧ TowerHasPrimePowerRoots ∧ PartnerLayerGenusEq ∧ LayerPlaceBijectionOverConstants :=
  ⟨layerFieldHypotheses_of hF hFun hPic hAC hC, layerConstantsSurjective_holds, towerHasPrimePowerRoots_holds,
    partnerLayerGenusEq_of hF hFun hG hAC, layerPlaceBijectionOverConstants_of⟩

theorem layer_cover_facts_of_constants_change (hFun : FunctionFieldConstantsChange) (hPic : PicHypConstantsChange) (hG : GenusConstantsChange)
    (hAC : AlgClosedConstantsChange) (hC : ExtensionSameCharacteristic) :
    LayerFieldHypotheses ∧ LayerConstantsSurjective ∧ TowerHasPrimePowerRoots ∧ PartnerLayerGenusEq ∧ LayerPlaceBijectionOverConstants :=
  layer_cover_facts_of_fields_and_constants_change layersAreFunFields_holds hFun hPic hG hAC hC

end G
end PadicSections

end
