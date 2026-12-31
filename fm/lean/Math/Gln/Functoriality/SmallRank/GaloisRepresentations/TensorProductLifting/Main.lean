import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.ConjugationInvariance
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.BaseChangeSupport
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness

namespace PolarisedDeformation
theorem IsobaricInputs.auxiliaryTerm₂₃ (I : IsobaricInputs) (g : GaloisRepresentationAtSplitPlace) : hu.UMt :=
  hu.uMt I.sp I.locBC2 I.desc g I.baseChangeExists_holds (I.attachedRepresentation_of_galois g) I.up I.lo
theorem inR' (a : MinimalTaylorWilesSystem) (b : IharaAvoidanceSystems) (c : G4) (d : IwahoriTamePrincipalCongruence) (e : W2) (f : PrimeRankTameTypeExistence) : InR :=
  inR a b c d e f TameTaylorWilesSystems.L.rw TameTaylorWilesSystems.L.fLirr
theorem chainHypotheses_of_inputs (S : IsobaricInputs) (R : InR) (g : UnitarySimilitudeShimura.GaloisRepOfCuspidalGL) (c : UnitaryBaseChange.ClozelU) (a : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (b : AutomorphicTensorProduct.SupportCharsFromGamma)
    (d : BaseChangeAndInduction.DivLoc) : ChainHypotheses := chainHypotheses_of_clozelAlgebraicConjugates S R (gAL g) (cLZ c) a b d (S.auxiliaryTerm₂₃ (gAL g))
theorem l1Main (h : MinimalTaylorWilesSystem) : L1 := l1_main h TameTaylorWilesSystems.L.rw
theorem l2Main (h : IharaAvoidanceSystems) : L2 := l2_main h TameTaylorWilesSystems.L.rw TameTaylorWilesSystems.L.fLirr TameTaylorWilesSystems.L.iA
theorem tensorLifting_main (X : ChainHypotheses) : M.Kw := X.kw
theorem linkMain (X : ChainHypotheses) : M.Link := X.link
theorem coreMain (X : ChainHypotheses) : M.Core := X.core
theorem seedMain (X : ChainHypotheses) : Seed := X.S.seed X.g
theorem ttMain (S : IsobaricInputs) (R : InR) (g : UnitarySimilitudeShimura.GaloisRepOfCuspidalGL) (c : UnitaryBaseChange.ClozelU) (a : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (a' : AutomorphicTensorProduct.WeakProductFinitePlacesNonunitary)
    (b : AutomorphicTensorProduct.SupportCharsFromGamma) (d : BaseChangeAndInduction.DivLoc) (p : BaseChangeAndInduction.PatchI) : AutomorphicTensorProduct.TT := (chainHypotheses_of_inputs S R g c a b d).tt' a' b p
theorem ChainHypotheses.bOut (X : ChainHypotheses) (c : UnitaryBaseChange.ClozelU) (h : AutomorphicTensorProduct.HilbertNinetyBaseFields) (p : BaseChangeAndInduction.PatchI) : B.Out :=
  B.out (X.S.bSeed X.g) (X.bMain c) X.bDe B.dn B.tw X.bTy h AutomorphicTensorProduct.fl.quad X.S.up X.S.lo X.attachedProperties_of_chain X.S.baseChangeSupercuspidalSplit_holds X.galoisCompatibilityAwayFromEll₂ p
    X.S.desc X.S.bc X.S.locS X.S.wops X.S.smo X.S.glob AutomorphicTensorProduct.fl.places
theorem baseChangeForTwistsUniform_of (S : IsobaricInputs) (R : InR) (g : UnitarySimilitudeShimura.GaloisRepOfCuspidalGL) (c : UnitaryBaseChange.ClozelU) (a : AutomorphicTensorProduct.GammaComparisonOfEqualSatake) (b : AutomorphicTensorProduct.SupportCharsFromGamma)
    (d : BaseChangeAndInduction.DivLoc) (h : AutomorphicTensorProduct.HilbertNinetyBaseFields) (p : BaseChangeAndInduction.PatchI) : CMBaseChange.BaseChangeForTwistsUniform :=
  baseChangeForTwistsUniform_of_out ((chainHypotheses_of_inputs S R g c a b d).bOut c h p)
end PolarisedDeformation
