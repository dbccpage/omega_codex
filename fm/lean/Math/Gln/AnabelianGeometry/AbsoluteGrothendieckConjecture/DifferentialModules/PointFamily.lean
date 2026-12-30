import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaces.Transport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthDecomposition.FieldExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.CharacteristicPolynomial.Symmetries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.TateAlgebraPolynomial.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaceSplitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.ActionsAlongEdges.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostConstantPolynomial.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.DiscRefinement.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily

theorem familySplitting_holds : FamilySplitting₂ := loop_main fun CC _ _ _ _ μ0 r =>
  have hG := gr_main CC μ0 r
  have hL := gr_link CC μ0 r
  have hD := dec_main CC μ0 r hG
  have hC := polynomialExistsUnique_of_gradedSenMatrix CC μ0 r hG
  have hS := weightSetSymmetric_of_gradedSenMatrix CC μ0 r hG
  have hE := edgePolynomialExists_of_polynomialExistsUnique CC μ0 r hG hL hD hC
  ⟨hG, gr_act CC μ0 r, hD, hC, hS, spl_main CC μ0 r hG, up_main CC μ0 r hL hC hE (dec_ext CC μ0 r hG hL hD) hS,
    con_main CC μ0 r hC hE (dec_ext CC μ0 r hG hL hD) hS⟩

end AbsoluteGrothendieck.DifferentialModuleFamily
