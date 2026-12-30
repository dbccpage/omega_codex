import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.RationalForms
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.FirstClause
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.ThirdClause
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem formMapCommutesWithCartier_of (hKa : KodairaSpencerStatement) (hAv : LocalEquationExistence₂) (hRs : ResidueStatement) : FormMapCommutesWithCartier :=
  formMapCommutesWithCartier_of_rationalForms (cartierCommutationReduction_of_cartierOperator (cartierOperatorStatement_of_derivation derivationStatementTwo_holds) derivationStatementTwo_holds)
    (cartierCommutesOnRationalForms_of_localTermRelation hKa hAv genericValuesStatement_holds liftKillsFunctions_holds (liftIteratePEqZero_of_ka0 hKa) (localTermCartierRelation_of_ka0_rs hKa hRs))

end PadicSections.G.Mv
