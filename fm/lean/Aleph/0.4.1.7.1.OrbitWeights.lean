import Aleph.«0.4.1.3.0.CoordinateWiseGauge»

/-!
# Edge-orbit weights from graph automorphisms

Terms: an undirected edge list with chosen endpoint orders, automorphisms
preserving unordered incidence, a calibrated probe on each fiber and
transport preserving the local and weighted gauges.

AuthorityEffect: None.
-/

set_option autoImplicit false

namespace Aleph.OrbitWeights

universe u v w

open Aleph.CoordinateWiseGauge

structure EdgeAutomorphism {V : Type u} {E : Type v} (src tgt : E → V) where
  vertices : V → V
  edges : E → E
  verticesInjective : ∀ v₁ v₂, vertices v₁ = vertices v₂ → v₁ = v₂
  verticesSurjective : ∀ v, ∃ v', vertices v' = v
  edgesInjective : ∀ e₁ e₂, edges e₁ = edges e₂ → e₁ = e₂
  edgesSurjective : ∀ e, ∃ e', edges e' = e
  incidence : ∀ e,
    (src (edges e) = vertices (src e) ∧ tgt (edges e) = vertices (tgt e)) ∨
    (src (edges e) = vertices (tgt e) ∧ tgt (edges e) = vertices (src e))

def edgeRelated {V : Type u} {E : Type v} (src tgt : E → V) (e f : E) : Prop :=
  ∃ a : EdgeAutomorphism src tgt, a.edges e = f

variable {V : Type u} {E : Type v} {F : E → Type w} {src tgt : E → V}

theorem graph_invariance_eq_weights
    (localGauge : ∀ e : E, F e → Nat) (weight : E → Nat)
    (probe : ∀ e : E, F e) (calibrated : ∀ e, localGauge e (probe e) = 1)
    (transport : ∀ (a : EdgeAutomorphism src tgt) (e : E), F e → F (a.edges e))
    (isometric : ∀ a e x, localGauge (a.edges e) (transport a e x) = localGauge e x)
    (invariant : ∀ a e x, weight (a.edges e) * localGauge (a.edges e) (transport a e x) =
      weight e * localGauge e x)
    {e f : E} (related : edgeRelated src tgt e f) :
    weight e = weight f := by
  obtain ⟨a, rfl⟩ := related
  have h := invariant a e (probe e)
  rw [isometric a e, calibrated e, Nat.mul_one, Nat.mul_one] at h
  exact h.symm

def orbitWeight (weight : E → Nat)
    (invariant : ∀ e f, edgeRelated src tgt e f → weight e = weight f) :
    Quot (edgeRelated src tgt) → Nat :=
  Quot.lift weight invariant

theorem orbit_weighted_total (edges : List E) (mass weight : E → Nat)
    (invariant : ∀ e f, edgeRelated src tgt e f → weight e = weight f) :
    sumList (edges.map (fun e => weight e * mass e)) =
      sumList (edges.map (fun e => orbitWeight weight invariant (Quot.mk _ e) * mass e)) := rfl

theorem transitivity_forces_uniform_total (edges : List E) (mass weight : E → Nat)
    (invariant : ∀ e f, edgeRelated src tgt e f → weight e = weight f)
    (base : E) (transitive : ∀ e, edgeRelated src tgt base e) :
    sumList (edges.map (fun e => weight e * mass e)) =
      weight base * sumList (edges.map mass) := by
  have hw (e : E) : weight e = weight base := (invariant base e (transitive e)).symm
  calc
    _ = sumList (edges.map (fun e => weight base * mass e)) := by simp only [hw]
    _ = _ := by
      rw [← sumList_map_mul, List.map_map]
      rfl

end Aleph.OrbitWeights
