import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProductTower.BranchPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProduct.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.BranchPointSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.TwoCuspsToOne.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.Main

namespace AbsoluteGrothendieck.CrossedProductExtension
variable (p : ℕ) [Fact p.Prime]

theorem profinite_section_exists : Sec_Cut := ProfiniteSections.profinite_surjection_section
theorem w94_Art : Art_Cut := ProfiniteSections.artinSurjectivity_holds
theorem inertia_section_exists : Ctx_Cut p := InertiaSection.inertia_section_at_cusp p
theorem towerHasBranchPoint_holds₃ : L1.TowerHasBranchPoint p := CrossedProductBranchPoint.crossedProduct_towerHasBranchPoint p
theorem branchPointStabilizerSplits : BranchPointStabilizerSplits₂ p := BranchPointSection.branchPointStabilizerSplits_holds p
theorem crossedProductCuspSection_one : CrossedProductCuspSection p 1 := TwoCuspsToOne.one_cusp_section_of_two_cusps p (crossedProductCuspSection_two p (CrossedProductTowers.galoisTheoryStatement_holds₄ p) (towerHasBranchPoint_holds₃ p) (branchPointStabilizerSplits p))
theorem markedExtensionCuspSection_holds : MarkedExtensionCuspSection p := CuspidalSection.splitCaseReduction_holds p (crossedProductCuspSection_one p)
theorem cusp_section_gives_split_hypotheses : Hyp_Cut p := CuspidalSection.split_hypotheses_of_cusp_section p
theorem descent_to_whole_extension : Dsc_Cut p := KernelDescent₂.descent_from_open_subgroup p
theorem localTheoremOneCusp_holds₂ : NonsplitLocalTheoremAtLeastOneCusp p := top_of p (markedExtensionCuspSection_holds p) (cusp_section_gives_split_hypotheses p) (descent_to_whole_extension p)
theorem localTheoremTwoCusps_holds : NonsplitLocalTheoremAtLeastTwoCusps p := fun hp Γ E _ _ _ _ _ _ π g n α β x a1 a2 a3 a4 a5 a6 a7 a8 _ =>
  localTheoremOneCusp_holds₂ p hp Γ E π g n α β x a1 a2 a3 a4 a5 a6 a7 a8

end AbsoluteGrothendieck.CrossedProductExtension
