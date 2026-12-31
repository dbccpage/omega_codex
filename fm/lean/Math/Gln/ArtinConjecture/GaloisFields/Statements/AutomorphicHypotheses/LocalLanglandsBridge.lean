import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false

def NormCompositionOfLocalLanglands : Prop := LocalCorrespondence.LLC → HeckeCharNormCompositionExact
def ArtinReciprocityOfLocalLanglands : Prop := LocalCorrespondence.LLC → ArtinReciprocityTotallyComplex
def CentralCharacterOfLocalLanglands : Prop := LocalCorrespondence.LLC → NonzeroMembersCuspidalSameSpace → CentralCharacterRankOneForm
def N_InTw : Prop := LocalCorrespondence.LLC → NonzeroMembersCuspidalSameSpace → InTw
def N_InLev : Prop := LocalCorrespondence.LLC → StrongMultiplicityOneHypothesis → InLev
def N_InTor : Prop := LocalCorrespondence.LLC → InTor
end ArtinGalois.Fam
