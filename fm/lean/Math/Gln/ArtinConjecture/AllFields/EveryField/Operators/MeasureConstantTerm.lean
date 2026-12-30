import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalConstantTermIntegral
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MeasureTwist
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.Naturality
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.GeneralSite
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
  [Algebra (Witt p) Λ] [Agree p Λ] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈) (root : ∃ ζ : K, IsPrimitiveRoot ζ p)
include Q root

theorem isKappa : IsKappa F s a b S Λ (kappa F s a b S Λ) := Classical.epsilon_spec (ConstantTermRatio.exists_kappa F s a b S Λ Q)

variable {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} (S' : Site K E') [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
  [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {φ : G →ₜ* G'} (hφ : E.IsHom E' φ) (j : Λ →+* Λ') [IsLocalHom j]

theorem kappa_map [Algebra (Witt p) Λ'] [Agree p Λ'] (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Witt p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) (U) :
    Edge.map hφ j (kappa F s a b S Λ U) = kappa F s a b S' Λ' U :=
  congrFun (KappaUniqueness.map_main F s a b S Λ S' hφ j Q hS hj (isKappa F s a b S Λ Q root) (isKappa F s a b S' Λ' Q root)) U

end ArtinAllFields.EF.Op
