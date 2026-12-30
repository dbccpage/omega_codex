import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.Hypotheses
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.CoefficientVanishing
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.TopTerm
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.Conjugates
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.Lemmas
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSums.Recurrence
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSums.NewtonIdentities
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.PowerSums.Gram
import Gln.AnabelianGeometry.Foundations.EtaleCohomology.LocalSystems.Roots
import Gln.AnabelianGeometry.Foundations.Assembly.UnramifiedCorrespondence.Part08
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Monodromy.Landau
namespace PadicSections.G.FunctionFieldLanglands
theorem ke_holds₃ : ExponentialSumFacts :=
  ⟨e1_holds, e3_holds, e4_holds, e5_holds, rec_holds, newtonPowerSumsBoundRoots_holds, gram_holds, localSystem_roots_holds, cls4_holds, LocalSystemEquidistribution.lan_holds⟩
end PadicSections.G.FunctionFieldLanglands
