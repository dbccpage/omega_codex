import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

def galoisActionStatement6 : Prop := T.CovEx → T.NiceOf → C3
def bumpFunctionStatement : Prop := T.Bump → BumpFunctionExistence
def freenessStatement₂ : Prop := T.FrP → T.FrV → FreeFundamentalGroup

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
