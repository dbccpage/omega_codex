import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.SecondPageFiniteness
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.HochschildSerre.DoubleComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finHom_of_ext {R G Q : Type} [CommRing R] [IsNoetherianRing R] [Group G] [Group Q] (f : G →* Q)
    (su : Function.Surjective f) (hk : FinHom R f.ker) (hq : FinHom R Q) : FinHom R G := by
  intro A fa n
  obtain ⟨D, hD, hiso⟩ := exists_hs_double f su hk hq A fa
  have h1 := finite_total_of_E2 D hD n
  obtain ⟨e⟩ := hiso n
  exact Module.Finite.equiv e.toLinearEquiv

end ArtinAllFieldsProofs.NeatLevelResolution
