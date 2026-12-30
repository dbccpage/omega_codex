import Gln.AnabelianGeometry.SectionConjecture.Statement.Composition
import Gln.AnabelianGeometry.SectionConjecture.RiemannRoch.FromHypotheses
import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.LocalToGlobal

set_option autoImplicit false

theorem SectionsAndComplements.sectionConjecture_given (hLib : FunctionField₂.RiemannRochCurve.RiemannRochHypotheses) (hRE : FunctionField₂.RiemannExistenceStatement) (hH : FunctionField₂.MochizukiHomTheorem) (hP : FunctionField₂.P)
    (hL : MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LocalToGlobal) : SectionConjecture :=
  sectionConjecture_of (FunctionField₂.RiemannRochCurve.rr hLib) (FunctionField₂.RiemannRochCurve.canon hLib) hRE hH hP (FunctionField₂.law_of_localToGlobal hL FunctionField₂.completion_decomposition_inertia)
