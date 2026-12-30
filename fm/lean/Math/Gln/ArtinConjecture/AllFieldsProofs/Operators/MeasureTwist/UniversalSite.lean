import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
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


theorem exists_univ_site : ∃ (Gu : Type) (_ : CommGroup Gu) (_ : TopologicalSpace Gu) (_ : IsFiniteZpModule p Gu) (Eu : Edge p Gu)
    (Su : Site K Eu), Su.IsUniv ∧ ∃ φ : Gu →ₜ* G, Eu.IsHom E φ ∧ ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (Su.π z) = S.π z := by
  obtain ⟨Gu, _, _, _, Eu, Su, hu⟩ := exists_isUniv K
  obtain ⟨φ, hφ, e⟩ := hu.exists_hom S
  exact ⟨Gu, _, _, ‹IsFiniteZpModule p Gu›, Eu, Su, hu, φ, hφ, e⟩

end ArtinAllFieldsProofs.CentralActionTwist
