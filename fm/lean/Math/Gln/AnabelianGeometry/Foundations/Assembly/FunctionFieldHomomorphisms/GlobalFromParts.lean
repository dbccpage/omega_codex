import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.GlobalStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.RationalRelation.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Main

namespace PadicSections
namespace G

theorem of_12 (h1 : PointwiseAutomorphismExists) (h2 : OuterAutomorphismOffClosedSubgroup) : BlockG := uniform_automorphism_of_steps h1 h2 closed_cover_has_open_subgroup uniform_automorphism_by_compactness

end G
end PadicSections
