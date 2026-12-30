import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.ColumnFiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem col_of_group {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (S : Set (Pl K))
    (π : Submodule R (GA K N → W)) {σ : Set (CoordSubspace K N)} (ch : IsChain (· ≤ ·) σ)
    (fin : ∀ n : ℕ, Module.Finite R (groupHomology (coefRep X S π (flagStabilizer σ)) n)) (i : ℤ) :
    Module.Finite R ((valid_col X S π σ).isDifferentialGraded₂.cx.homology i) :=
  finite_column_homology_of_groupHomology X S π ch fin i

end ArtinAllFieldsProofs.NeatLevelResolution
