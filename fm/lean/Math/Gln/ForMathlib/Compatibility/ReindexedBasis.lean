module

public import Mathlib
public import Gln.ForMathlib.Compatibility.MemLp

public section

attribute [simp 1200] Module.Basis.repr_reindex
attribute [simp ↓] Finsupp.mapDomain_equiv_apply

attribute [instance 10]
  IsTopologicalAddTorsor.regularSpace
  IsTopologicalAddTorsor.t0Space
  IsTopologicalTorsor.regularSpace
  IsTopologicalTorsor.t0Space
  PolynormableSpace.continuousSMul
  instNontrivialTopologyOfT0SpaceOfNontrivial
  Ring.HasFiniteQuotients.instFiniteQuotientIdealOfNeZero
  IsLocalRing.instFiniteQuotientIdealHPowNatMaximalIdealOfIsNoetherianRingOfResidueField
  instIsMulCommutativeSubtypeMemMinOfIsConcreteLE
  instIsMulCommutativeSubtypeMemMinOfIsConcreteLE_1
  instInfiniteSubtypeMemSubgroupOfIsCyclicOfNontrivial
  instInfiniteSubtypeMemAddSubgroupOfIsAddCyclicOfNontrivial
  Matrix.instBorelSpaceOfCountableOfSecondCountableTopology
  Pi.instCharZero
  Pi.instExpChar
  Matrix.instCharZero
  Matrix.instExpChar
  Algebra.HasSeparableResidueFieldsAt.isSeparable
  Algebra.HasSeparableResidueFieldsAt.isSeparable_quotient
  UniqueFactorizationMonoid.instWfDvdMonoidOfSubsingleton
  Sigma.isEmpty_fibers
  CategoryTheory.instIsDiscreteOfSubsingletonOfIsThin
  CategoryTheory.instLocallySmallOfIsAccessibleCategory

end
