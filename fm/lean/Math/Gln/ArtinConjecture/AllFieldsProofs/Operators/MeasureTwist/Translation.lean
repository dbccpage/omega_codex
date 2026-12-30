import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFieldsProofs.Operators.UnitDeterminantTranslation.Main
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

variable (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (N) in
theorem of_unit_det (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (v : Set (Z2 p)ˣ → E.𝔸 Λ) (hv : IsUnitDist v)
    (h : ∀ U : Set (GL (Fin N) K), IsTest .univ U → (∀ g ∈ U, ‖(g.det : K)‖ = 1) → ∀ α,
      E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α) =
        adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α) :
    ∀ U : Set (GL (Fin N) K), IsTest .univ U → ∀ α,
      E.twist η hη (mu F s S Λ (fun y => if y ∈ U then (1 : E.𝔸 Λ) else 0) α) =
        adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val •
          E.twist η hη (if cen N F z * g ∈ U then (1 : E.𝔸 Λ) else 0)) α :=
  ArtinAllFieldsProofs.UnitDeterminantTranslate.of_unit_det F s N S Λ η hη v hv h

end ArtinAllFieldsProofs.CentralActionTwist
