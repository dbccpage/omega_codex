import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsWithUnits
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.AdditivityHomogeneity
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.GramLaw
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Subframes
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Normality
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.RowOperations
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.StandardTeichmullerScaling
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.StandardTeichmullerShear
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.PrincipalUnitScaling
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.UnitLaw
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.StandardShear
import Gln.AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.ShearLaw

namespace AbcNumberFields.DegreeFree
open Continued.Frames

theorem frameLawsOf : FrameLawsOf :=
  frameLawsOf_of' addSmulOf gramOf subOf normalOf rowMoveOf teichUnitBaseOf teichShearBaseOf oneUnitBaseFrom unitOf
    shearBaseOf shearOf

end AbcNumberFields.DegreeFree
