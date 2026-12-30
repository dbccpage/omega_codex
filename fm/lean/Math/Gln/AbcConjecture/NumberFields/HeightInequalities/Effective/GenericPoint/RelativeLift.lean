module
public import Gln.AbcConjecture.NumberFields.Vojta.EffectiveSharp.RationalAdjunction
public import Gln.AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.EtaleJacobianDeterminant
public import Gln.AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.GoingDownPrime
public import Gln.AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.LiftOfPrime
public import Gln.AbcConjecture.NumberFields.HeightInequalities.Effective.GenericPoint.RelativeLiftAssembly

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.EffSharp.Adjunction
open AbcNumberFields.Extra.Effective.SharpAdjoin

theorem relativeLift : RelativeLift :=
  relativeLiftOfParts etaleDetNeZero goingDownPrime liftOfPrime

end AbcNumberFields.V.EffSharp.Adjunction
