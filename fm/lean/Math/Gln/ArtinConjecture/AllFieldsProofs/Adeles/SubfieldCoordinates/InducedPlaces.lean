import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates

set_option autoImplicit false

noncomputable section
open NumberField IsDedekindDomain

namespace ArtinAllFieldsLemmas.SubfieldInducedPlaces

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_under_iff (w : HeightOneSpectrum (𝓞 K)) (x : 𝓞 k) :
    x ∈ (w.under (𝓞 k)).asIdeal ↔ algebraMap (𝓞 k) (𝓞 K) x ∈ w.asIdeal :=
  Iff.rfl

end ArtinAllFieldsLemmas.SubfieldInducedPlaces

theorem ArtinAllFieldsProofs.Z.X.headInduces_holds : ArtinAllFieldsProofs.Z.X.HeadInduces := by
  unfold ArtinAllFieldsProofs.Z.X.HeadInduces
  intro k K _ _ _ _ _ p _ ι σ w h x
  exact (ArtinAllFieldsLemmas.SubfieldInducedPlaces.mem_under_iff w x).trans (h (algebraMap (𝓞 k) (𝓞 K) x))
