import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finHom_of_finite {R G : Type} [CommRing R] [IsNoetherianRing R] [Group G] [Finite G] : FinHom R G := by
  intro A hA n
  have hX : Module.Finite R ((groupHomology.inhomogeneousChains A).X n) := by
    change Module.Finite R ((Fin n → G) →₀ A)
    infer_instance
  have hc : Module.Finite R ((groupHomology.inhomogeneousChains A).cycles n) :=
    Module.Finite.of_injective ((groupHomology.inhomogeneousChains A).iCycles n).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective ((groupHomology.inhomogeneousChains A).homologyπ n).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

end ArtinAllFieldsProofs.NeatLevelResolution
