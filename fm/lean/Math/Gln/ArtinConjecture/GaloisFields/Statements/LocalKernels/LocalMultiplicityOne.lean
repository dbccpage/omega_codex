import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpecialVector
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.EllipticWhittakerLocal

def IsXPar : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (rr : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε rr →
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (S St : RamanujanSelberg.RealIsobaricSum k) (x : ArtinGalois.Pair.Dat k), IsDatumOfIsobaricSum Sg r S x → IsDatumOfIsobaricSum Sg r St x →
  ∀ (w : RamanujanSelberg.Pl k) (m : ℕ) (V : LocalCorrespondence.WD (LocalCorrespondence.lf w) m), IsobaricHasFiniteParameter rr w St V → IsobaricHasFiniteParameter rr w S V

def SplitDensityOfMultiplicityOne : Prop := IsXPar → ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.SpecialVectorExistsMirabolic → ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.SplitDensityOfPieces
def InertDensityOfMultiplicityOne : Prop := IsXPar → ArtinGalois.AutomorphicHeckeAnalysis.SpecialVectorForMirabolic.SpecialVectorExistsMirabolic → ArtinGalois.AutomorphicHeckeAnalysis.LocalDensitySplitInert.InertDensityOfPieces
end ArtinGalois.AutomorphicHeckeAnalysis.DensityLocalMultiplicityOne
