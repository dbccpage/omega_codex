import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.LValueStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzArtinFormalism.TwistProductStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.B

def locNormGroup (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁]
    (Q : FinitePlaceType K₁) (w : FinitePlaceType K) : Subgroup (w.adicCompletion K)ˣ :=
  Subgroup.closure {u | ∃ x : Q.adicCompletion K₁, x ≠ 0 ∧ locNorm K K₁ Q w x = (u : w.adicCompletion K)}

def InputLocIndex : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (K₁ : Type) [Field K₁] [NumberField K₁] [Algebra K K₁], IsAbelianGalois K K₁ →
    ∀ (Q : FinitePlaceType K₁) (w : FinitePlaceType K), Over K K₁ Q w →
      (locNormGroup K K₁ Q w).index = Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K)

end ArtinAllFieldsProofs.Z.B
