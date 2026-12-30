import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.Flag
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Assembly.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.PadicPowers

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P
theorem u_no (cg : CompactAutomorphismGroups) (ph : WeightSignsExist) (ju : NoPlaneInnerError) (pl : P.PlanesFromVectors) (jh : NoPlaneConstantMoments) (r3 : R3) (hh : ConstantMomentsOrInnerKernel) (bl : BilinearFormBlocks) (nu : UnipotentLogsNilpotent) (rh : RootsAreHomomorphisms) (hu : InnerOrConstantMoments) (an : InnerLayerFiniteOrderMultiplier) (cq : OneRootConstantMoments) (gj : MovingWeightPlaneStatement) (rw : RootWeightsAmongGenerators) (vu : LongWordsVanishAndFlags) (gn : LayerMatrixRepresentations) (rc : MaximalWordsNonvanishingOnRoots) : NoSolubleNormalData :=
  have bq := lastStepWeightOnRay_holds cg ph ju pl jh r3 hh
  have k1 := k1_of cg ph ju pl jh r3 hh bl nu
  no_of vu gn (kf_of bq) rc (re_of rw) (maximal_words_vanish_of hu an bq (re_of rw) mv_holds cq k1 (pl_of k1 rh padic_power_statement_holds) gj)
end ProPGrothendieck.SO.A.U
