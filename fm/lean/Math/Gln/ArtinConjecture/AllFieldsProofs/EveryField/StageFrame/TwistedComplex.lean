import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.FrameConstruction.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StepFrameModP
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.Zeta ArtinAllFields.Zeta.FrameConstruction

variable {p n : ℕ} [Fact p.Prime] {K R R₂ : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
  [CommRing R₂] [Algebra ℤ_[p] R₂] {X : Side p K} {T : Set (Pl K)}

theorem exists_twisted_high_complex {H : Hyp n R X T} {H₂ : Hyp n R₂ X T} {φ₂ : R →+* R₂} {w₂ : H.W →ₛₗ[φ₂] H₂.W} (q : Quo H H₂ 1 1 w₂)
    (κ : X.KroneckerData R) {χ : (Af K)ˣ →* Rˣ} (cl : IsClassFn T χ) (b : Bool) :
    ∃ (Y : CyclicPatchedModules.Cx R) (oY : Ops K Y) (a : Red (H.high 1 {b}).Ch ⊥ (.id R) Y), Twisted T κ χ oY a :=
  exists_twisted (ord_high q.src {b}) (q.goodHigh {b}).good.1 κ cl

end ArtinAllFieldsProofs.StepFrameModP
