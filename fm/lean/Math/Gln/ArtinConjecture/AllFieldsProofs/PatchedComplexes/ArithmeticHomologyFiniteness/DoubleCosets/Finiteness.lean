import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.FinitenessProof
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_cosets {S : Set (Pl K)} (lev : IsLev p S) {J : Subgroup (GA K N)} (h : IsCompactOpenSubgroupAt S J)
    {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) :
    ∃ T : Finset (GA K N), ∀ a : GA K N, ∃ g ∈ T, ∃ γ ∈ flagStabilizer σ, ∃ j ∈ J, ∃ u ∈ cong p K N,
      a = X.emb γ * g * j * part Sᶜ u :=
  finite_doubleCosets_flagStabilizer_level X h ch

end ArtinAllFieldsProofs.NeatLevelResolution
