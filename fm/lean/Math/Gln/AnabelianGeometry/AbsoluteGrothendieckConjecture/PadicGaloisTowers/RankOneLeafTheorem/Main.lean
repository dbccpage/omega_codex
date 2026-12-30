import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.FromLatticeBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLatticeBound.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.AxLemma
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTowerBound.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms

namespace AbsoluteGrothendieck.PadicGaloisTowers.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable abbrev rankOneTateTwistBase (p : ℕ) [Fact p.Prime] : W4Base p ℂ_[p] (padicInertiaSubgroup p) :=
  rankOneBase (galoisDataOfUnramifiedDiscrete (unramifiedDiscreteProps_holds p))

theorem latticeTateCondition_rankOneTateTwistBase (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance.latticeTateCondition (rankOneTateTwistBase p) :=
  AbsoluteGrothendieck.PadicGaloisTowers.TateBoundOpenSubgroup.latticeTateCondition_rankOneBase (unramifiedDiscreteProps_holds p) hp3

theorem leafBundleDecomposes_rankOneTateTwistBase (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (L : LeafData (rankOneTateTwistBase p))
    (Y : leafFunctionData (rankOneTateTwistBase p) L) (N : leafBundle (rankOneTateTwistBase p) L Y) : leafBundleDecomposes N :=
  leafBundleDecomposes_of_lattice_bound (unramifiedDiscreteProps_holds p) hp3 (latticeTateCondition_rankOneTateTwistBase p hp3) L Y N

theorem exists_rank_two_leafBundleDecomposes₂ (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L)
      (N : leafBundle S L Y), N.B.m = 2 ∧ leafBundleDecomposes N :=
  exists_rank_two_leafBundleDecomposes_of_bound (unramifiedDiscreteProps_holds p) hp3 (latticeTateCondition_rankOneTateTwistBase p hp3)

end AbsoluteGrothendieck.PadicGaloisTowers.Top
