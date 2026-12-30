import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerBaseChange
namespace SolubleTowers
theorem nonunitary_sums_cyclic_lifts (I : AutomorphicTensorProduct.In) (ha : WXa) (hb : WXb) : NonUnitaryIsobaricCyclicTransfer := NonUnitaryCyclicLifts.nonunitary_cyclic_lifts I ha hb
theorem bCt (I : AutomorphicTensorProduct.In) (hN : NonUnitaryIsobaricCyclicTransfer) (h : CyclicInductionAndBaseChange) (hI : CyclicTransferInfinitesimalCharacters) (hT : TwF) : BCt := NonUnitaryCyclicLifts.bCt I hN h hI hT
theorem tPu (I : AutomorphicTensorProduct.In) (hc : TPc) (ht : TensorProductsOverTowers) : TPu := NonUnitaryCyclicLifts.tPu I hc ht
end SolubleTowers
