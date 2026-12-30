import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwoMaps
import Gln.ArtinConjecture.AllFieldsProofs.Operators.LocallyConstantTwist.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


theorem far_shift (θ : Chars G ℂ_[p]) (hlc : IsLocallyConstant θ) (hθ1 : ∀ g, ‖(θ g : ℂ_[p]) - 1‖ < 1) :
    Tendsto (fun y : Pt K × Chars G ℂ_[p] => ((⟨y.1.n, y.1.η, y.1.χ * θ.comp S.π⟩ : Pt K), θ * y.2)) (S.far 𝔈 ℂ_[p]) (S.far 𝔈 ℂ_[p]) ∧
      ∀ χ : Kˣ →ₜ* ℂ_[p]ˣ, F.PosOn s (triv N) (χ * θ.comp S.π) ↔ F.PosOn s (triv N) χ :=
  ArtinAllFieldsProofs.LocallyConstantFarShift.far_shift' F s _ S θ hlc hθ1

end ArtinAllFieldsProofs.CentralActionTwist
