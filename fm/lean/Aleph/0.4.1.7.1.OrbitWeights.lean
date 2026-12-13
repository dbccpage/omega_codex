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

def EdgeAutomorphism.id {V : Type u} {E : Type v} (src tgt : E → V) :
    EdgeAutomorphism src tgt where
  vertices := fun v => v
  edges := fun e => e
  verticesInjective := fun _ _ h => h
  verticesSurjective := fun v => ⟨v, rfl⟩
  edgesInjective := fun _ _ h => h
  edgesSurjective := fun e => ⟨e, rfl⟩
  incidence := fun _ => Or.inl ⟨rfl, rfl⟩

def EdgeAutomorphism.comp {V : Type u} {E : Type v} {src tgt : E → V}
    (a b : EdgeAutomorphism src tgt) : EdgeAutomorphism src tgt where
  vertices := fun v => b.vertices (a.vertices v)
  edges := fun e => b.edges (a.edges e)
  verticesInjective := fun _ _ h => a.verticesInjective _ _ (b.verticesInjective _ _ h)
  verticesSurjective := fun v => by
    obtain ⟨v', hv'⟩ := b.verticesSurjective v
    obtain ⟨v'', hv''⟩ := a.verticesSurjective v'
    exact ⟨v'', by rw [hv'', hv']⟩
  edgesInjective := fun _ _ h => a.edgesInjective _ _ (b.edgesInjective _ _ h)
  edgesSurjective := fun e => by
    obtain ⟨e', he'⟩ := b.edgesSurjective e
    obtain ⟨e'', he''⟩ := a.edgesSurjective e'
    exact ⟨e'', by rw [he'', he']⟩
  incidence := fun e => by
    rcases b.incidence (a.edges e) with ⟨hbs, hbt⟩ | ⟨hbs, hbt⟩ <;>
      rcases a.incidence e with ⟨has, hat⟩ | ⟨has, hat⟩
    · exact Or.inl ⟨by rw [hbs, has], by rw [hbt, hat]⟩
    · exact Or.inr ⟨by rw [hbs, has], by rw [hbt, hat]⟩
    · exact Or.inr ⟨by rw [hbs, hat], by rw [hbt, has]⟩
    · exact Or.inl ⟨by rw [hbs, hat], by rw [hbt, has]⟩

theorem edgeRelated_refl {V : Type u} {E : Type v} (src tgt : E → V) (e : E) :
    edgeRelated src tgt e e :=
  ⟨EdgeAutomorphism.id src tgt, rfl⟩

theorem edgeRelated_trans {V : Type u} {E : Type v} {src tgt : E → V} {e f g : E}
    (h1 : edgeRelated src tgt e f) (h2 : edgeRelated src tgt f g) :
    edgeRelated src tgt e g := by
  obtain ⟨a, rfl⟩ := h1
  obtain ⟨b, rfl⟩ := h2
  exact ⟨EdgeAutomorphism.comp a b, rfl⟩

structure InvertibleEdgeAutomorphism {V : Type u} {E : Type v} (src tgt : E → V)
    extends EdgeAutomorphism src tgt where
  verticesInv : V → V
  edgesInv : E → E
  verticesLeftInv : ∀ v, verticesInv (vertices v) = v
  verticesRightInv : ∀ v, vertices (verticesInv v) = v
  edgesLeftInv : ∀ e, edgesInv (edges e) = e
  edgesRightInv : ∀ e, edges (edgesInv e) = e

def InvertibleEdgeAutomorphism.id {V : Type u} {E : Type v} (src tgt : E → V) :
    InvertibleEdgeAutomorphism src tgt where
  toEdgeAutomorphism := EdgeAutomorphism.id src tgt
  verticesInv := fun v => v
  edgesInv := fun e => e
  verticesLeftInv := fun _ => rfl
  verticesRightInv := fun _ => rfl
  edgesLeftInv := fun _ => rfl
  edgesRightInv := fun _ => rfl

def InvertibleEdgeAutomorphism.comp {V : Type u} {E : Type v} {src tgt : E → V}
    (a b : InvertibleEdgeAutomorphism src tgt) : InvertibleEdgeAutomorphism src tgt where
  toEdgeAutomorphism := EdgeAutomorphism.comp a.toEdgeAutomorphism b.toEdgeAutomorphism
  verticesInv := fun v => a.verticesInv (b.verticesInv v)
  edgesInv := fun e => a.edgesInv (b.edgesInv e)
  verticesLeftInv := fun v => by
    show a.verticesInv (b.verticesInv (b.vertices (a.vertices v))) = v
    rw [b.verticesLeftInv, a.verticesLeftInv]
  verticesRightInv := fun v => by
    show b.vertices (a.vertices (a.verticesInv (b.verticesInv v))) = v
    rw [a.verticesRightInv, b.verticesRightInv]
  edgesLeftInv := fun e => by
    show a.edgesInv (b.edgesInv (b.edges (a.edges e))) = e
    rw [b.edgesLeftInv, a.edgesLeftInv]
  edgesRightInv := fun e => by
    show b.edges (a.edges (a.edgesInv (b.edgesInv e))) = e
    rw [a.edgesRightInv, b.edgesRightInv]

def InvertibleEdgeAutomorphism.inv {V : Type u} {E : Type v} {src tgt : E → V}
    (a : InvertibleEdgeAutomorphism src tgt) : InvertibleEdgeAutomorphism src tgt where
  vertices := a.verticesInv
  edges := a.edgesInv
  verticesInjective := fun _ _ h => by
    have h' := congrArg a.vertices h
    rw [a.verticesRightInv, a.verticesRightInv] at h'
    exact h'
  verticesSurjective := fun v => ⟨a.vertices v, a.verticesLeftInv v⟩
  edgesInjective := fun _ _ h => by
    have h' := congrArg a.edges h
    rw [a.edgesRightInv, a.edgesRightInv] at h'
    exact h'
  edgesSurjective := fun e => ⟨a.edges e, a.edgesLeftInv e⟩
  incidence := fun e => by
    rcases a.incidence (a.edgesInv e) with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · rw [a.edgesRightInv e] at hs ht
      have hs' := congrArg a.verticesInv hs
      have ht' := congrArg a.verticesInv ht
      rw [a.verticesLeftInv] at hs' ht'
      exact Or.inl ⟨hs'.symm, ht'.symm⟩
    · rw [a.edgesRightInv e] at hs ht
      have hs' := congrArg a.verticesInv hs
      have ht' := congrArg a.verticesInv ht
      rw [a.verticesLeftInv] at hs' ht'
      exact Or.inr ⟨ht'.symm, hs'.symm⟩
  verticesInv := a.vertices
  edgesInv := a.edges
  verticesLeftInv := a.verticesRightInv
  verticesRightInv := a.verticesLeftInv
  edgesLeftInv := a.edgesRightInv
  edgesRightInv := a.edgesLeftInv

def invertibleEdgeRelated {V : Type u} {E : Type v} (src tgt : E → V) (e f : E) : Prop :=
  ∃ a : InvertibleEdgeAutomorphism src tgt, a.edges e = f

theorem invertibleEdgeRelated_implies_edgeRelated {V : Type u} {E : Type v}
    {src tgt : E → V} {e f : E} (h : invertibleEdgeRelated src tgt e f) :
    edgeRelated src tgt e f := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a.toEdgeAutomorphism, ha⟩

theorem invertibleEdgeRelated_equivalence {V : Type u} {E : Type v} (src tgt : E → V) :
    Equivalence (invertibleEdgeRelated src tgt) where
  refl := fun _ => ⟨InvertibleEdgeAutomorphism.id src tgt, rfl⟩
  symm := by
    rintro e f ⟨a, rfl⟩
    exact ⟨a.inv, a.edgesLeftInv e⟩
  trans := by
    rintro e f g ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨InvertibleEdgeAutomorphism.comp a b, rfl⟩

#print axioms edgeRelated_refl
#print axioms edgeRelated_trans
#print axioms invertibleEdgeRelated_equivalence

end Aleph.OrbitWeights
