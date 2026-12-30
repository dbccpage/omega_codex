import Gln.ArtinConjecture.GaloisFields.Families.TowerBaseChange.SplitPlaceSupport
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.NumberTheoreticLemmas
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.LocalDivisionAlgebra
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
section st
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
def SuppTor : Prop := ∀ (k : Fld) [NumberField k] (n : ℕ) (φ : RamanujanSelberg.G k n → ℂ) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)), 0 < n → π.Unitary →
  RamanujanSelberg.Link φ π → ∀ (v : RamanujanSelberg.Pl k) (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  (∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → ∀ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, LocalCorrespondence.WD.IsSum U 0 V →
    ∃ μ : Fin n → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k v), (∀ i, Continuous (μ i)) ∧ (∀ i g, (U i).ρ g 0 0 = μ i (a _ g)) ∧
      LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v) = Finset.univ.val.map fun i => BaseChangeAndInduction.ch (μ i)) ∧
  ∀ μ : Fin n → BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV k v), (∀ i, Continuous (μ i)) →
    (∀ i, ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ z, ‖(μ i z : ℂ)‖ = ‖(z : (WeilDeligneTheory.ptV k v).K)‖ ^ t) →
    LocalHarmonicAnalysis.LinkedSegments.supp (AutomorphicTensorProduct.localComponentClass π v) = (Finset.univ.val.map fun i => BaseChangeAndInduction.ch (μ i)) →
    ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r v φ V → ∃ U : Fin n → LocalCorrespondence.WD (LocalCorrespondence.lf v) 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ i g, (U i).ρ g 0 0 = μ i (a _ g)
end st
def ToralParameterOfSupportToral : Prop := SplitSupp → SuppTor → L3a
end ArtinGalois.Fam
