import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WeightLaws
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.CharpolyWeights
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.RankBound
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.SmallRepresentative
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.RepresentativeDerivation
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.DerivationEquationInsoluble
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.NonvanishingRepresentative
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.BoundedWeightRepresentative
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.WittCarry
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.AffineData
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.Projector
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ProjectorWeight
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.HomogeneousCofactors
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.CoprimeForms
import Gln.AbcConjecture.NumberFields.CurveHeightBound.Lemmas.OneConjugateAssembly

namespace AbcNumberFields.D

theorem algOne_of_homogeneousRep (h9 : HomogeneousRep) : AlgOne :=
  algOne_of weight_laws charpoly_coeff_weight rank_bound (small_rep rank_bound) rep_d0 not_dvd_d0
    (point_rep weight_laws (small_rep rank_bound) rep_d0 not_dvd_d0) (rep_weights weight_laws) witt_carry
    (affine_data_of weight_laws charpoly_coeff_weight) h9 projector projector_weight homogeneous_cofactors
    mem_span_pow_of_homogeneous jetAlgebraOfLaws_holds

end AbcNumberFields.D
