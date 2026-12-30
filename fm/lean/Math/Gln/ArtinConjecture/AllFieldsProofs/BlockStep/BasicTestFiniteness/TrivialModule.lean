import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.BasicTestFiniteness
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

abbrev triv (S : Set (Pl K)) {B : Blk n M K} (𝔫 : NeatLevel p B) (R : Type) [CommRing R] (F : Type) [AddCommGroup F] [Module R F] :
    Rep.{0} R (GroupTimesTorus n M K) :=
  (ind {b : GroupTimesTorus n M K × Unit × R | (cut S B b.1).1 ∈ 𝔫.𝕂 ∧ b.2.2 = 1}).obj (.trivial R Unit F)

end ArtinAllFieldsProofs.BasicTestFiniteness
