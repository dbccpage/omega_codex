import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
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
def mT (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (f : GL (Fin N) K → E.𝔸 Λ) (α : Pole p (F.Idx N)) : E.𝔸 Λ :=
  E.twist η hη (mu F s S Λ f α)

variable (N) in
def mE (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (f : GL (Fin N) K → E.𝔸 Λ) (α : Pole p (F.Idx N)) : E.𝔸 Λ :=
  mu F s S Λ (fun g => (η (S.π g.det))⁻¹.val • E.twist η hη (f g)) α

variable {Λ} in
def specLin {O : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [PComplete p O] [Algebra (Z2 p) O]
    (j : Λ →+* O) [IsLocalHom j] (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ O z) : E.𝔸 Λ →ₗ[Z2 p] E.𝔸 O where
  toFun := E.spec j
  map_add' := map_add _
  map_smul' z x := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.id_apply]
    congr 1
    rw [IsScalarTower.algebraMap_apply (Z2 p) (ArtinSoluble.Iwasawa Λ G) (E.𝔸 Λ), IsScalarTower.algebraMap_apply (Z2 p) (ArtinSoluble.Iwasawa O G) (E.𝔸 O),
      Edge.map_algebraMap]
    congr 1
    rw [IsScalarTower.algebraMap_apply (Z2 p) Λ (ArtinSoluble.Iwasawa Λ G), IsScalarTower.algebraMap_apply (Z2 p) O (ArtinSoluble.Iwasawa O G), ← hj]
    simp

end ArtinAllFieldsProofs.CentralActionTwist
