import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.TotallyComplexArithmeticGroups
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

include X in
theorem finHom_gl {R : Type} [CommRing R] [IsNoetherianRing R] {n : ℕ} {L : Subgroup (GA K n)}
    (op : IsOpen (L : Set (GA K n))) (cpt : IsCompact (L : Set (GA K n)))
    (neat : ∀ (a : GA K n) (γ : GeneralLinearOver K n), a⁻¹ * rat γ * a ∈ L → IsOfFinOrder γ → γ = 1) :
    FinHom R (L.comap (rat : GeneralLinearOver K n →* GA K n)) := by
  have := Side.totallyComplex X
  exact GeneralLinearFiniteHomology.finite_homology_GL_totallyComplex (K := K) (n := n) L op cpt neat

end ArtinAllFieldsProofs.NeatLevelResolution
