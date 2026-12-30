import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.Main
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.Main

namespace TranscendenceDegreeOne.E
theorem bar_all (a : WholeJetsIsometricOnLow) (b : BranchesFirstProperty) (f : WholeJetsAreImages) : ValueAlongCurveStatement := bar_of a b (degreeOnePoint_of_wholeJets a b (branches_of_whole_jets_isometric a b) f)
end TranscendenceDegreeOne.E
