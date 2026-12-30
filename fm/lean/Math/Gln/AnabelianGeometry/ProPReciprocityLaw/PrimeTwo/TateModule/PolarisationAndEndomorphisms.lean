import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.CrystallineComparison.Statements
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.Tate

theorem tateRespectsStructure : Comparison.TateRespectsStructure := fun _ _ _ h k =>
  ⟨⟨_, Units.isUnit _, multiplier_of_isTateMatrix h h k (Family.Varieties.isTateMatrix_tate 2 h k)⟩,
    fun _ => tate_mul_hom h h k k⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Tate
