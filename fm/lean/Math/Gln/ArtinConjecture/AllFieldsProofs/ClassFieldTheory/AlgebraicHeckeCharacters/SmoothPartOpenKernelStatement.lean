import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Polynomial Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.G
open ArtinSoluble ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def SmoothPartOpenKernel : Prop := ∀ (ι : ℂ →+* ℂ_[p]) (K : Type) [Field K] [NumberField K] (S : Set (ArtinAllFieldsProofs.Z.FinitePlaceType K)), S.Finite →
  (∀ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ S) → ∀ (χ : ArtinAllFieldsProofs.Z.Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ),
    ArtinAllFieldsProofs.Z.Cont (G := ArtinAllFieldsProofs.Z.Gal K S) χ → ArtinAllFieldsProofs.Z.IsAlg ι χ k →
    ∃ U : Subgroup (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ, IsOpen (U : Set (ArtinAllFieldsProofs.Z.FiniteAdeles₆ K)ˣ) ∧ ∀ y ∈ U, ArtinAllFieldsProofs.Z.sm ι χ k y = 1

end ArtinAllFieldsProofs.Z.G
