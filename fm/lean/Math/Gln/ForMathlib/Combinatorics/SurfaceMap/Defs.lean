import Gln.ForMathlib.Compatibility02.Lemmas

open Finset
open Fintype (card)

namespace PlaneNet

variable {E V : Type}

abbrev Dart (E : Type) := E × Bool

def Dart.flip (d : Dart E) : Dart E := (d.1, !d.2)

def legDarts (A : Type) (q : ℕ) : List (Dart (Fin q ⊕ A)) := .ofFn fun i => (.inl i, false)

abbrev renameEdges {Λ A A' : Type} (f : A → A') :
    Dart (Λ ⊕ A) → Dart (Λ ⊕ A') := Prod.map (.map id f) id

abbrev dartsOf [Fintype V] (M : V → List (Dart E)) : Multiset (Dart E) := ∑ v, .ofList (M v)

structure IsCombinatorialMap [Fintype V] (M : V → List (Dart E)) (out : List (Dart E)) : Prop where
  nodup_darts : (dartsOf M).Nodup
  nodup : out.Nodup
  mem_out (d) : d ∈ out ↔ (∃ v, d ∈ M v) ∧ ¬∃ v, d.flip ∈ M v

def IsConnected (M : V → List (Dart E)) : Prop :=
  ∀ Q : V → Prop, (∀ u v, ∀ d ∈ M u, d.flip ∈ M v → Q v → Q u) → ∀ u v, Q v → Q u

def IsRooted {A : Type} {e : ℕ} (M : V → List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  ∀ S : Set V, S.Nonempty →
    ∃ v ∈ S, ∃ d ∈ M v, (∀ i, d.1 = .inl i → i = 0) ∧ ∀ u ∈ S, d.flip ∉ M u

section Group
open Pointwise
variable {G : Type} [Group G]

variable (G) in
abbrev CentralSet : Type := Submonoid.center (Set G)

instance : CommMonoid (CentralSet G) := inferInstance

instance : IsOrderedMonoid (CentralSet G) where
  mul_le_mul_left _ _ h _ := Set.mul_subset_mul_right h

def CentralSet.ofConj (S : Set G) (conj : ∀ a, ∀ g ∈ S, a * g * a⁻¹ ∈ S) : CentralSet G :=
  ⟨S, Submonoid.mem_center_iff.2 fun _ => Set.Subset.antisymm
    (Set.mul_subset_iff.2 fun t ht g hg => ⟨_, conj t g hg, t, ht, by simp⟩)
    (Set.mul_subset_iff.2 fun g hg t ht => ⟨t, ht, _, conj t⁻¹ g hg, by simp [mul_assoc]⟩)⟩

def conjClass (g : G) : CentralSet G :=
  .ofConj (conjugatesOf g) fun a _ hh => hh.trans (isConj_iff.2 ⟨a, rfl⟩)

variable (G) in
def commutators : CentralSet G := .ofConj (commutatorSet G) <| by
  rintro a _ ⟨x, y, rfl⟩
  exact ⟨_, _, (conjugate_commutatorElement ..).symm⟩

def wordValue (θ : E → G) (l : List (Dart E)) : G := FreeGroup.lift θ (.mk l)

end Group

variable [Fintype V]

def IsPlanar (M : V → List (Dart E)) (out : List (Dart E)) : Prop :=
  ∀ ⦃G : Type⦄ [Group G] (θ : E → G),
    conjClass (wordValue θ out) ≤ ∏ v, conjClass (wordValue θ (M v))

def GenusLE (M : V → List (Dart E)) (γ : ℕ) : Prop :=
  ∀ ⦃G : Type⦄ [Group G] (θ : E → G), (∀ d, (∀ v, d ∉ M v) → θ d.1 = 1) →
    1 ≤ (∏ v, conjClass (wordValue θ (M v))) * commutators G ^ γ

structure IsDisc (M : V → List (Dart E)) (out : List (Dart E)) :
    Prop extends IsCombinatorialMap M out where
  planar : IsPlanar M out

end PlaneNet
