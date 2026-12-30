import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.ConstantTermRow
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.WildPlaceContraction
open ArtinAllFields.EF.Op
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model Z2)

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {P : Type} [Fintype P] {𝒦 : P → ArtinSoluble.L.PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] (F : ∀ v, Model 𝔈 (𝒦 v)) (s : Bool) (a b : ℕ) [NeZero a] [NeZero b]

def KillsAll (E : Pole p (ArtinSoluble.L.Op.Idx F (a + b)) → Witt p) : Prop :=
  ∀ (t : ∀ v, Pole p ((F v).Idx (a + b)) → ℂ_[p]) (t' : ∀ v, Pole p ((F v).Idx a) × Pole p ((F v).Idx b) → ℂ_[p]),
    (∀ v, IsTerm (F v) s (t v) (t' v)) → ∑' α, (E α : ℂ_[p]) * ∏ v, t v (poleAt v α) = 0

variable (Λ : Type) {A : Type} [CommRing Λ] [IsLocalRing Λ] [Algebra (Witt p) Λ] [CommRing A] [Algebra Λ A]

def Contracts (𝔟 : ∀ v, Bd Λ A (𝒦 v)) (χ : ∀ v, (𝒦 v)ˣ →* Aˣ) : Prop :=
  ∀ E, KillsAll F s a b E → ∀ f : ∀ v, GL (Fin (a + b)) (𝒦 v) → A, (∀ v, ArtinSoluble.L.Loc.IsCc (f v)) → (∀ v, RadInv (f v)) →
    FSum Λ (fun α => algebraMap (Witt p) Λ (E α) • ∏ v, (𝔟 v).mu (F v) s (χ v) (f v) (poleAt v α)) 0

end ArtinAllFieldsProofs.WildPlaceContraction
