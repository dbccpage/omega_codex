import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.DoubleCosets.FlagStabilizer
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem finite_par_cosets {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ) {L : Subgroup (GA K N)}
    (op : IsOpen (L : Set (GA K N))) :
    ∃ T : Finset (GA K N), (T : Set (GA K N)) ⊆ adelicFlagStabilizer σ ∧
      ∀ q ∈ adelicFlagStabilizer σ, ∃ t ∈ T, ∃ γ ∈ flagStabilizer σ, ∃ l ∈ L, q = rat γ * t * l :=
  ParabolicClassNumber.final ch op

end ArtinAllFieldsProofs.NeatLevelResolution
