import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafWeights.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.LinearAlgebra.NilpotentRadical.Main

namespace ProPGrothendieck.VirtuallySolubleAction
theorem leafWeights_of_leafTranslationRingHom (hl : LogarithmsOnPolynomialFunctions) (s2 : S2) : LeafTranslationRingHom → LA → FiniteOrderZerosOnWalls → RanksBoundedByWeights → LF := leafWeights_of_ranksBoundedByWeights (gr_of s2) hl s2
end ProPGrothendieck.VirtuallySolubleAction
