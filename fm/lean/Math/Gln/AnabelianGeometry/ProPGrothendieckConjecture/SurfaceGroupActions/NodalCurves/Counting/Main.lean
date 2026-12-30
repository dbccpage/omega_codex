import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.TwoElementFibres
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.FibrePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.DegreeFormula
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.FibreDivisor
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.FibreCount

namespace ProPGrothendieck.NodalCurveReduction
theorem cnt_of_nrm_ga1_ga2_lat_reg_chr : FunctionAndNormValues₂ → GaussValueGroupApproximation → GaussValuationsDefectless → LatticesReduceFullDimension → RegionValuesAndResidues → CharacterMultisetStatement → ReductionCountFormula := fun n g1 g2 l r c =>
  cnt_of n g1 r c (cna_of_nrm n) (cnc_of_lat_reg_chr_cnb n g1 g2 l r c (cnb_of_nrm n)) (cne_of_nrm_ga2_reg_cna n g2 r (cna_of_nrm n))
end ProPGrothendieck.NodalCurveReduction
