import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def GammaShift : Prop := ∀ (K : Type) [Field K] [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (r : ℝ) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K),
  ∀ᶠ s in ArtinAllFieldsProofs.Z.far, ArtinAllFieldsProofs.Z.gamma w (ArtinAllFieldsProofs.Z.X.quasiCharacterFun ((η.mul (AutomorphicRepresentationsGL.Hecke.abs K (-(r : ℂ)))).loc w)) (s + r) = ArtinAllFieldsProofs.Z.gamma w (ArtinAllFieldsProofs.Z.X.quasiCharacterFun (η.loc w)) s

end ArtinAllFieldsProofs.Z.G
