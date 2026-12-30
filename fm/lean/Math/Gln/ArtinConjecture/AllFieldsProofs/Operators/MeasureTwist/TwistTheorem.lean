import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.ReductionToIndicators
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.Translation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.Specialisation
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.Main
import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.UniversalSite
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
theorem exists_twist (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) : ∃ v : Set (Z2 p)ˣ → E.𝔸 Λ, IsUnitDist v ∧
    ∀ f : GL (Fin N) K → E.𝔸 Λ, IsCont (E.𝕀 Λ) f → ∀ α, E.twist η hη (mu F s S Λ f α) =
    adic (E.𝕀 Λ) v fun z => mu F s S Λ (fun g => (η (S.π (cen N F z * g).det))⁻¹.val • E.twist η hη (f (cen N F z * g))) α := by
  obtain ⟨Gu, _, _, _, Eu, Su, hSu, φ, hφ, hS⟩ := exists_univ_site S
  have := univ_local (p := p) (G := Gu)
  have := univ_noeth (p := p) (G := Gu)
  have := univ_complete (p := p) (G := Gu)
  have := universalRing_pComplete (p := p) (G := Gu)
  obtain ⟨v, hv, h⟩ := univ_case F s N Su hSu (fun g => univ_mem (p := p) g)
  obtain ⟨j, hjl, hj, e⟩ := exists_lift Λ (η.comp φ.toMonoidHom) (fun g => hη (φ g))
  obtain ⟨hv', h'⟩ := of_spec F s N S Λ Su (UnivRing p Gu) hφ hS j hj (ArtinSoluble.Iwasawa.univChar (Z2 p) Gu)
    (fun g => univ_mem (p := p) g) η hη e v hv (fun U t _ α => h U t α)
  exact ⟨_, hv', of_ite F s N S Λ η hη _ hv' (fun U t α => of_unit_det F s N S Λ η hη _ hv' h' U t α)⟩

end ArtinAllFieldsProofs.CentralActionTwist
