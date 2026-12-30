import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.HodgeBound
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.PeriodData
noncomputable section
namespace UniformisedCompactification
theorem phiHb_of (wd : MiddleDegreeVanishing.PullbackValueWellDefined) : MiddleDegreeVanishing.PhiHodgeBound := phiHb phiData wd
end UniformisedCompactification
