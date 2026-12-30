import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.GlobalTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Sides
noncomputable section
namespace ArtinSoluble.L.Fam
open IsLocalRing Filter Ultra Topology
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L L₁ : LimitField p}
  [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] {S T : Set (Place p)} [Fact (IsLevel L.toSubgroup S)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν : Ch L}
  {X : Forms B W L A} {X₁ : Forms B W L₁ A₁} (j : A₁ →+* A) [IsLocalHom j]

namespace FamilyComparison
open scoped Pointwise
variable {π π₁ : ℕ → Form} {S₀ S₁ : Set (Place p)} {C C₁ : Coef p} {t : Bool} {per : ℤ → ℂ_[p]} {v v' : Ultra ℂ_[p]}

theorem same {x c d R R'} {P Q : Bool → (edge B L S).𝔸 A} (a : Side V S x P c R) (b : Side V S x Q d R')
    (e : ∀ per t χ v v', IsCrit B W t χ → R per χ v → R' per χ v' → v = v') : Same V S x P Q c d := ⟨R, R', a, b, e⟩

end FamilyComparison

variable [Fact (IsLevel L.toSubgroup T)] (hST : S ⊆ T)
include hST

variable (B) in
abbrev induce [k : Fact (IsLevel L₁.toSubgroup S)] (le : L₁ ≤ L) (ψ : Cl L₁.toSubgroup (pPlaces p) →* Aˣ)
    (hψ : ∀ g, (ψ g : A) - 1 ∈ maximalIdeal A) : (edge B L₁ S).𝔸 A₁ →+* (edge B L S).𝔸 A :=
  (down B le (subset_refl S) (.id A)).comp <|
    ((edge B L₁ S).twist (ψ.comp (Cl.map le_rfl k.1.pPlaces_subset).toMonoidHom) fun _ => hψ _).comp ((edge B L₁ S).spec j)

end ArtinSoluble.L.Fam
