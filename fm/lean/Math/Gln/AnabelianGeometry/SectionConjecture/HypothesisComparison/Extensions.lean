import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.GeometricGaloisGroup
import Gln.AnabelianGeometry.ReciprocityLaw.FunctionField

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity

@[reducible] def Ext.toLaw {K : Type} [Field K] (X : Ext K) : AnabelianReciprocityLaw.Extension K where
  E := X.E
  proj := X.pr.toMonoidHom
  continuous := X.pr.continuous
  surjective := X.onto
  cuspGroups := X.cusps

end SectionsAndComplements.FunctionField₂
