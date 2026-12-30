import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.Defs
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.Main
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section ss
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
def SplitSupp : Prop := BaseChangeAndInduction.Cyc fun k k' _ _ _ _ _ _ C => ∀ (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl k'), AutomorphicTensorProduct.und C.le w = v →
  BaseChangeAndInduction.ov C.le v ≠ {w} → ∀ (A : Isob k) (A' : Isob k'), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.WBC C.le A A' →
    (BaseChangeAndInduction.PS (isobaricSupport A v) → BaseChangeAndInduction.IsLocalCharacterBaseChange C.le (isobaricSupport A v) (isobaricSupport A' w)) ∧
    ((∀ a ∈ isobaricSupport A' w, ∃ χ : BaseChangeAndInduction.Chr (ptV k v), Continuous χ ∧ a = BaseChangeAndInduction.ch (BaseChangeAndInduction.cN C.le w χ)) → BaseChangeAndInduction.PS (isobaricSupport A v))
end ss
def ToralParameterOfSplitSupport : Prop := SplitSupp → L3a
end ArtinGalois.Fam
