import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelSets
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.UnimodularityFromLattice
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.RapidDecay
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConditionalContinuation
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.HeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.MaximalCompactSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ConjugateDualRepresentation
namespace UnitaryWhittaker
theorem tMeas' : UnitaryMeasureAll := tMeas tSieg
theorem unitaryAuxiliaryBoundAll_holds : UnitaryAuxiliaryBoundAll := tD4 iwasawaDecompositionAll_holds tSieg tHt tMeas'
theorem tDec' : TDec := tDec iwasawaDecompositionAll_holds tSieg tHt tMeas' unitaryAuxiliaryBoundAll_holds
theorem base : Base := ⟨iwasawaDecompositionAll_holds, tSieg, tHt, tMeas', unitaryAuxiliaryBoundAll_holds, tDec'⟩
end UnitaryWhittaker
