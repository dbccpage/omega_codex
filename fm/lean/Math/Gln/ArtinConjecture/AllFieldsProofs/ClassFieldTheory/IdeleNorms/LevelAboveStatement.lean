import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def HeadAboveLevel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)
    (K : Type) [Field K] [NumberField K] [Algebra E K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁] [Algebra E K₁] [IsScalarTower E K K₁] (S : Set (FinitePlaceType K)),
    IsLevel ι E ιE K S → IsLevel ι E ιE K₁ (above K K₁ S)

end ArtinAllFieldsProofs.Z.B
