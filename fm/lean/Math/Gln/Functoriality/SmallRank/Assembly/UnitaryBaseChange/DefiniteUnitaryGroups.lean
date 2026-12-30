import Gln.Functoriality.SmallRank.Assembly.UnitaryBaseChange.GlobalUnitaryTrace
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.Main
namespace UnitaryBaseChange
variable (smo : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (gl : BaseChangeAndInduction.Glob) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (h2 : RankinSelbergTheory.H2)
include smo gl ms h2
theorem definiteUnitary_ascent : UnitaryBaseChangeAscent := (final_of smo gl ms h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of smo gl) abstract_descent).1
theorem definiteUnitary_descent : UnitaryBaseChangeDescent := (final_of smo gl ms h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of smo gl) abstract_descent).2.1
theorem mult1U : Mult1U := (final_of smo gl ms h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of smo gl) abstract_descent).2.2
theorem clozel : ClozelU := clozelU_of smo gl ms h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of smo gl) abstract_descent
theorem ulift_of (h : UnitaryLatticeDatum₂) : ULiftK := uliftK_of smo gl ms h2 (SimpleTraceFormula.globalJacquetLanglandsTransfer_of smo gl) (gu' h)
end UnitaryBaseChange
