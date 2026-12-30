import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.PermutationLemmas
import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.SeparationByFunctionals
import Mathlib

namespace PadicSections.G.FreeT2Main

open scoped BigOperators

def Good (r n : ℕ) (P : Type) [Group P] [Fintype P] (A : Type) [AddCommGroup A]
    [Module (ZMod r) A] : Prop :=
  ∀ O : P → Multiset A, (∀ y, Multiset.card (O y) = n) →
    (∀ be : A →ₗ[ZMod r] ZMod r, ∃ la : Fin n → (P →* Multiplicative (ZMod r)),
      ∀ y, (O y).map be = (Finset.univ.val.map fun i => Multiplicative.toAdd (la i y))) →
    ∃ ka : Fin n → (P →* Multiplicative A),
      ∀ y, O y = (Finset.univ.val.map fun i => Multiplicative.toAdd (ka i y))

def mapH {r : ℕ} {P : Type} [Group P] {A B : Type} [AddCommGroup A] [Module (ZMod r) A]
    [AddCommGroup B] [Module (ZMod r) B] (L : A →ₗ[ZMod r] B) (k : P →* Multiplicative A) :
    P →* Multiplicative B :=
  (AddMonoidHom.toMultiplicative L.toAddMonoidHom).comp k

def pairMonoidHom {r : ℕ} {P : Type} [Group P] {A : Type} [AddCommGroup A]
    (la : P →* Multiplicative (ZMod r)) (k : P →* Multiplicative A) :
    P →* Multiplicative (ZMod r × A) :=
  MonoidHom.mk' (fun y => Multiplicative.ofAdd (Multiplicative.toAdd (la y), Multiplicative.toAdd (k y)))
    (by intro a b; simp only [map_mul, toAdd_mul]; rfl)

theorem transport {r n : ℕ} {P : Type} [Group P] [Fintype P] {A B : Type} [AddCommGroup A]
    [Module (ZMod r) A] [AddCommGroup B] [Module (ZMod r) B] (e : A ≃ₗ[ZMod r] B)
    (hA : Good r n P A) : Good r n P B := by
  intro O hc hyp
  obtain ⟨ka, hka⟩ := hA (fun y => (O y).map e.symm) (fun y => by rw [Multiset.card_map, hc])
    (fun be => by
      obtain ⟨la, hla⟩ := hyp (be.comp e.symm.toLinearMap)
      exact ⟨la, fun y => by rw [Multiset.map_map, ← hla y]; rfl⟩)
  refine ⟨fun i => mapH e.toLinearMap (ka i), fun y => ?_⟩
  have h1 : O y = ((O y).map e.symm).map e := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (O y)]
    congr 1
    funext x
    simp
  rw [h1, show (O y).map e.symm = _ from hka y, Multiset.map_map]
  rfl

theorem base {r n : ℕ} {P : Type} [Group P] [Fintype P] {A : Type} [AddCommGroup A]
    [Module (ZMod r) A] [Subsingleton A] : Good r n P A := by
  intro O hc _
  refine ⟨fun _ => 1, fun y => ?_⟩
  rw [Multiset.eq_replicate.2 ⟨hc y, fun b _ => Subsingleton.elim b 0⟩]
  symm
  apply Multiset.eq_replicate.2
  constructor
  · simp
  · intro b _
    exact Subsingleton.elim b 0

end PadicSections.G.FreeT2Main
