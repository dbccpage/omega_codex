import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.BasicTestDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂

variable {p n M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

abbrev piZero (X : Side p K) {B : Blk n M K} (𝔫 : NeatLevel p B) (S : Set (Pl K)) (R F : Type) [CommRing R] [Algebra ℤ_[p] R]
    [AddCommGroup F] [Module R F] (w : GA K n → Rˣ) : Submodule R (GA K n → F) :=
  indSub {b : _ × Unit × R | b.1 ∈ 𝔫.fine X S ∧ b.2.2 = w b.1} (.trivial R Unit F)

variable (p) in
def pi {R F : Type} [CommRing R] [AddCommGroup F] [Module R F] (S T : Set (Pl K)) (π₀ : Submodule R (GA K n → F)) :
    Submodule R (GA K n → F) :=
  (coef S (cong p K n) π₀).map (LinearMap.funLeft R F (part T))

end ArtinAllFieldsProofs.FineGroupModule
