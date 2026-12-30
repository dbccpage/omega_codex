import Gln.ArtinConjecture.AllFields.Monodromy.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} (v : F.Prime) (S : F.Lev)

def Wild : Prop := v.place ∈ pPlaces p
instance : Decidable (Wild v) := Classical.dec _
def Deep : Prop := v.place.IsDeep F.G
open Classical in
def up : Bool := decide (v.place ∈ E.P)
def Dec : Subgroup F.G := v.place.D.subgroupOf F.G
def Tors : Set F.G := {g | g ∈ Dec v ∧ IsOfFinOrder (cl v.D Set.univ g)}
def frob : F.G := Classical.epsilon fun g : F.G => v.place.IsFrob F.G g
def tau : F.G := Classical.epsilon fun g : F.G => v.place.IsTau F.G g ∧ (v.place.I ≤ F.G → v.place.tame g = 1)

variable (F) in
def wildLev : F.Lev := ⟨pPlaces p, isLevel_pPlaces _⟩
def tamePrimeCount (J : Finset F.Prime) : ℕ := (J.filter fun v => ¬ Wild v).card

structure Fresh : Prop where
  notMem : v ∉ S.primes
  deep : Deep v
  split : v.place.D ≤ F.G

structure IsTest (U : Set F.G) : Prop where
  isOpen : IsOpen U
  conj : ∀ g ∈ U, ∀ h : F.G, h * g * h⁻¹ ∈ U
  level : ∀ g ∈ U, ∀ h ∈ inertiaOff F.G S.set, g * h ∈ U
  meets : ∃ g ∈ U, F.ε g = 1

def IsFrobeniusDense (𝒮 : Set F.Prime) : Prop := ∀ S U, IsTest S U → ∃ w ∈ 𝒮, Fresh w S ∧ frob w ∈ U

variable (F) in
def big : Filter F.Lev where
  sets := {s | ∀ 𝒮, IsFrobeniusDense 𝒮 → ∃ Q : Finset F.Prime, (∀ w ∈ Q, w ∈ 𝒮 ∧ Deep w) ∧ ∀ T : F.Lev, T.IsDeep → Q ⊆ T.primes → T ∈ s}
  univ_sets _ _ := ⟨∅, by simp⟩
  sets_of_superset a h 𝒮 r := let ⟨Q, q, H⟩ := a 𝒮 r; ⟨Q, q, fun T d l => h (H T d l)⟩
  inter_sets a b 𝒮 r := let ⟨Q, q, H⟩ := a 𝒮 r; let ⟨Q', q', H'⟩ := b 𝒮 r
    ⟨Q ∪ Q', Finset.forall_mem_union.2 ⟨q, q'⟩, fun T d l =>
      ⟨H T d (Finset.union_subset_left l), H' T d (Finset.union_subset_right l)⟩⟩

end ArtinAllFields.Gal
