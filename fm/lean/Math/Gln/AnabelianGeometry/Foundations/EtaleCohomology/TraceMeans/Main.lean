import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part06
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part03
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part05
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part04
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part02
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.TraceMeans.Part01
noncomputable section
namespace PadicSections.G.TraceMeansMain
open Function PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FrobeniusCount PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements

theorem f4 : Pts → Lin → Mean → PadicSections.G.PurityGeneralLinear.F4 := fun pts lin mean =>
  have hp := PadicSections.G.TraceMeansPart03.main pts
  PadicSections.G.TraceMeansPart06.main pts lin hp (PadicSections.G.TraceMeansPart05.main pts (PadicSections.G.TraceMeansPart04.main pts lin mean hp (PadicSections.G.TraceMeansPart02.main mean)) PadicSections.G.TraceMeansPart01.main)

end PadicSections.G.TraceMeansMain
