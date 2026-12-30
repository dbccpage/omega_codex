import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.DegreeSupermodular
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.IndexSummable
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.BusemannSupermodular
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.LevelIntervalSplit
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistLipschitz
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistLevelInterval
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistSupermodular

namespace AbcNumberFields.DegreeFree.Laws.TwistA

theorem twistSupermodular : TwistSupermodular :=
  twistSupermodular_of degreeSupLe supDefSummable busemannSupLe

theorem twistWindow : TwistWindow := twistWindow_of windowSplit

end AbcNumberFields.DegreeFree.Laws.TwistA
