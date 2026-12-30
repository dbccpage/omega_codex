import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.CurveExistence
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreFinite
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.HeightAsSum
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ZeroObjectDegree
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.TelescopeStep
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.TaylorImage
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.GraphDegree
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.PreimageDegree
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.DirectSumDegree
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.SectionModuleLowerBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreHeight
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReducedData
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReducedSectionLength
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReducedFibreDistance
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.StrongFibre
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.GoodReduction
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.VolumeBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.SectionDegree
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.SublatticeSaturation
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionComposite
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionScalar
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionSplitInjection
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TorsionCongruence
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.TrivialDegrees
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeComposite
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeLeftInverse
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeProjection
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeScaledInclusion
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Volume.VolumeCongruence

namespace AbcNumberFields.DegreeFree.Laws.CurveA

theorem volumeBoundLaw : VolumeBound :=
  volumeBound (Volume.volMul (Volume.tauAtMul Volume.barBasics)) (Volume.volImg Volume.degBotTop)
    (Volume.volProj Volume.degBotTop)
    (Volume.volSmulIncl (Volume.tauAtSmul Volume.barBasics) (Volume.tauAtSplit Volume.barBasics) Volume.degBotTop)
    (Volume.volCongr (Volume.tauAtCongr Volume.barBasics))

theorem gamLowerLaw : GamLower := gamLower (degComap volumeBoundLaw degGraph) degLam

theorem sectionDegreeLaw : CurveB.SectionDegree := CurveB.sectionDegree gamLowerLaw

theorem curveExistsLaw : CurveExists := curveExists

theorem curveHeightLaw : CurveHeight :=
  curveHeight fiberObject heightEqSum degFinZero telescopeStep taylorImage gamLowerLaw

theorem curveReductionLaw : CurveReduction :=
  curveReduction redDataExists redGamLength redFiberDist strongFiberEq gamLowerLaw

end AbcNumberFields.DegreeFree.Laws.CurveA
