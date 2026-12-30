import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.TwistTheorem
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ} (a b : ℕ)
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

variable (N) in
theorem exists_twist (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) : ∃ v : Set (Z2 p)ˣ → E.𝔸 Λ, IsUnitDist v ∧
    ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → ∀ α, E.twist η hη (mu F s S Λ f α) =
      adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val • E.twist η hη (f (cen N F z * g))) α := 
  ArtinAllFieldsProofs.CentralActionTwist.exists_twist F s N S Λ η hη

end ArtinAllFields.EF.Op
