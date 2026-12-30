module
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.Assembly
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.CalculusInBasis
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.TowerChangeFrobenius
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.TowerChangeDegree
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.TowerChangeEvaluation
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.WeightShift
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.WittLinearRelations
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.CoordinateBound
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.WittHensel
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.MinimalPolynomial
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.NormForm
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.NormFormSplitting
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.NullSpaceMap
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.SmallPrimitiveElement
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.ConjugateRelations
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.PrimitiveElementData
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.ConjugateTransport
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.Denominator
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.BasisRelations
public import Gln.AbcConjecture.NumberFields.IntegralCoordinates.WittEmbeddings

@[expose] public section

noncomputable section
namespace AbcNumberFields

theorem calcOOf_integralCoordDegreeBound :
    CalcOOf integralCoordDegreeBound :=
  calcOOf_of_leaves (theta_data_of_parts) (exists_small_primitive) (minpoly_data) (exists_denominator) (coord_bound) (exists_norm_form) (exists_basis_relations) (embeddings_of_hensel) (hensel_witt) (calc_applies_in_basis) (transport_of_parts) (change_towers_isobaric) (change_towers_eval) (change_towers_bar) (null_map_of_alg_hom) (dLe_weight_shift) (null_zero_of_witt_linear change_towers_isobaric change_towers_eval) (conjugate_relations_witt_linear) (norm_form_splits)

end AbcNumberFields
