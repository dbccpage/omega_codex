/-!
# Aleph.Discovery.TransformationDescent

AuthorityEffect: None.

Common transformation-descent interface unifying observational adequacy
(Campaign 1) and partition-word append congruences (Campaign 2).

Given a presentation `p : X → R` and a transformation family `Tfam : (X → X) → Prop`:
- `Descends p t` means `∃ tbar : R → R, ∀ x, tbar (p x) = p (t x)`.
- `Adequate p t` means `∀ x y, p x = p y → p (t x) = p (t y)`.
- `BehavioralEquiv p Tfam a b` means `∀ t, Tfam t → p (t a) = p (t b)`.

Terms: carrier `X`, presentation `p : X → R`, and transformation family `Tfam` are supplied.
-/

namespace Aleph.Discovery.TransformationDescent

def O {X R Q : Type} (p : X → R) (need : X → Q) (a b : X) : Prop :=
  p a = p b ∧ need a ≠ need b

def Descends {X R : Type} (p : X → R) (t : X → X) : Prop :=
  ∃ tbar : R → R, ∀ x, tbar (p x) = p (t x)

def Adequate {X R : Type} (p : X → R) (t : X → X) : Prop :=
  ∀ x y, p x = p y → p (t x) = p (t y)

def FamilyAdequate {X R : Type} (p : X → R) (Tfam : (X → X) → Prop) : Prop :=
  ∀ t, Tfam t → Adequate p t

def BehavioralEquiv {X R : Type} (p : X → R) (Tfam : (X → X) → Prop) (a b : X) : Prop :=
  ∀ t, Tfam t → p (t a) = p (t b)

theorem obstruction_blocks_descent {X R : Type} (p : X → R) (t : X → X) {a b : X}
    (h : O p (fun x => p (t x)) a b) : ¬ Descends p t := by
  rintro ⟨tbar, ht⟩
  apply h.2
  dsimp only
  rw [← ht a, ← ht b, h.1]

theorem descends_implies_adequate {X R : Type} (p : X → R) (t : X → X)
    (h : Descends p t) : Adequate p t := by
  rcases h with ⟨tbar, ht⟩
  intro x y hxy
  rw [← ht x, ← ht y, hxy]

theorem behavioralEquiv_refines_base {X R : Type} (p : X → R) (Tfam : (X → X) → Prop)
    (hid : Tfam id) {a b : X} (h : BehavioralEquiv p Tfam a b) : p a = p b :=
  h id hid

/-- When `Tfam` is closed under composition, `BehavioralEquiv p Tfam` is `Tfam`-adequate. -/
theorem behavioralEquiv_adequate {X R : Type} (p : X → R) (Tfam : (X → X) → Prop)
    (hcomp : ∀ t1 t2, Tfam t1 → Tfam t2 → Tfam (fun x => t1 (t2 x))) :
    ∀ t, Tfam t → ∀ a b, BehavioralEquiv p Tfam a b →
      BehavioralEquiv p Tfam (t a) (t b) := by
  intro t ht a b hab u hu
  exact hab (fun x => u (t x)) (hcomp u t hu ht)

/-- Universal property: any `Tfam`-adequate refinement `rho` of `p` refines `BehavioralEquiv p Tfam`. -/
theorem behavioralEquiv_coarsest {X R S : Type}
    (p : X → R) (Tfam : (X → X) → Prop) (rho : X → S)
    (href : ∀ a b, rho a = rho b → p a = p b)
    (hadeq : ∀ t, Tfam t → Adequate rho t) :
    ∀ a b, rho a = rho b → BehavioralEquiv p Tfam a b := by
  intro a b hab t ht
  exact href (t a) (t b) (hadeq t ht a b hab)

/-- Campaign 1 instantiation: `Tfam` is the family of iterates of a transition `T`. -/
def IterFamily {X : Type} (T : X → X) : (X → X) → Prop :=
  fun f => ∃ n : Nat, f = Nat.rec id (fun _ acc x => T (acc x)) n

theorem iterFamily_has_id {X : Type} (T : X → X) : IterFamily T id :=
  ⟨0, rfl⟩

/-- Campaign 2 instantiation: `Tfam` is finite word append/prepend transformations. -/
def WordEditFamily : (List Nat → List Nat) → Prop :=
  fun f => (∃ suffix : List Nat, f = fun w => w ++ suffix) ∨
           (∃ prefix_ : List Nat, f = fun w => prefix_ ++ w)

theorem wordEditFamily_has_id : WordEditFamily id :=
  Or.inl ⟨[], by funext w; simp⟩

#print axioms obstruction_blocks_descent
#print axioms descends_implies_adequate
#print axioms behavioralEquiv_refines_base
#print axioms behavioralEquiv_adequate
#print axioms behavioralEquiv_coarsest
#print axioms iterFamily_has_id
#print axioms wordEditFamily_has_id

end Aleph.Discovery.TransformationDescent
