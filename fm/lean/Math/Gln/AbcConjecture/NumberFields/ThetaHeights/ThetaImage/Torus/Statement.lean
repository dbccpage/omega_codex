module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Charts
public import Gln.AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

def ThetaImmersionOf : Prop :=
  ThetaMapImmersion → ThetaImmersion

def ThetaImageClosedOf : Prop :=
  ThetaImageCutOut → ThetaImageClosed

def ThetaImmersionOfEven : Prop :=
  ThetaMapImmersionEven → ThetaImmersion

end AbcNumberFields.ThetaHeights
