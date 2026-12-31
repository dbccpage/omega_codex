import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Statements

namespace ProPGrothendieck.IR.SingleIrreducibleLayer
theorem finiteGeometric_and_singleLayer_of (o : SingleLayerImplications) (e0 : E0) (di : InnerDerivationScalarDeformation) (dt : LargeEigenvaluesLargeMultiplier) (sc : LineHasNoCover) (fg : CurveCaseImageFinitelyGenerated) (cq : SpecializationOfConstantField) (du : DiscHasNoDegreePCover) (rd : FreeFieldsLinearlyDisjoint) (pf : FiniteOverTranscendentalClosure) (wk : MarkedExtensions₂.WK) : FiniteGeometricInfiniteFrobenius ∧ (J2.InfiniteInertiaCriterion → ComplexBaseSingleLayerCriterion ∧ SingleIrreducibleLayerTheorem) :=
  have ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n, q⟩ := o
  have rc := f fg cq du (e wk)
  have ia := i dt (c (a e0).1 (b e0 (a e0).2 di) dt) (h (d sc) rc (g (e wk)))
  ⟨ia, fun tj => have bp := m tj pf dt ia (l (k (j rc) rd)); ⟨q dt ia (n pf bp), bp⟩⟩
end ProPGrothendieck.IR.SingleIrreducibleLayer
