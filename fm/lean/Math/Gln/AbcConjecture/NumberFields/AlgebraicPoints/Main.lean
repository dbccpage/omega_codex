import Gln.AbcConjecture.NumberFields.AlgebraicPoints.Assembly
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.Main
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.SheetAtPoint
import Gln.AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Main
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.LocusDimensionDrop
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.IsolatedPointHeight
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.InitialLocus
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.DescentStep
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.SubvarietyDescent
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.FrameDeterminantBound
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.IntoTorus
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.FrameInequality
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.QuotientFrameInequality
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.GradientHeight
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.Hypersurfaces
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.FunctionFieldFrames
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.VojtaDualInequality
import Gln.AbcConjecture.NumberFields.AlgebraicPoints.ManyTermInequality

namespace AbcNumberFields.Points

theorem framesTower : FramesTower :=
  framesTower_of
    ⟨traceWitnessOf, sheetAtPointOf, normalFieldsOf, nextLocusOf, isolatedHeightOf, initialLocus, descentStepOf,
      torusViolatorOf, gainOfFramesOf, intoTorus, framesOf⟩

theorem allPointsTower : AllPointsTower :=
  allPointsTower_of
    ⟨quotFramesOf, gradientBoundOf, hypersurfaceOf, fieldFramesOf, vojtaDualOf, termsOf⟩ framesTower

end AbcNumberFields.Points
