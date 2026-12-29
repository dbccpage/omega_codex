import WitnessedDifference.NaturalSectionHolonomy

/-! The component data used by the holonomy criterion. -/
set_option autoImplicit false

namespace WitnessedDifference.ComponentHolonomy

open FamilyClosureNaturality NaturalSectionHolonomy

variable {D : HFamily}

/-- The local condition in OWE-28. Assign an admissible, loop-fixed pair at
every object. The assignment itself need not respect arrows. -/
def LocalLoopPairs (D : HFamily) : Prop :=
  ∃ p : HSec D, ∀ a, LoopFixed D a (p a)

/-- Stating the local condition at the roots of an arbitrary supplied forest
is equivalent to stating it at all objects. Loop fixes transfer by conjugacy. -/
theorem root_loop_pairs_iff (T : Forest D) :
    (∃ p : HSec D, ∀ a, LoopFixed D (T.root a) (p (T.root a))) ↔
      LocalLoopPairs D := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨T.spread p, ?_⟩
    intro a loop
    let w := T.path a
    let x := p (T.root a)
    have e := hp a ((w.append loop).append w.reverse)
    rw [transport_append, transport_append] at e
    have transported := congrArg w.transport e
    rw [reverse_transport_transport] at transported
    exact transported
  · rintro ⟨p, hp⟩
    exact ⟨p, fun a => hp (T.root a)⟩

section Components

variable {C : Type} (representative : C → D.Obj)

private theorem transport_to_representative (p : ∀ c, NonZeroPair (D.obs (representative c)))
    (fixed : ∀ c, LoopFixed D (representative c) (p c))
    {i j : C} (same : i = j) (w : Walk D (representative i) (representative j)) :
    w.transport (p i) = p j := by
  cases same
  exact fixed i w

private theorem transport_across_arrow (p : ∀ c, NonZeroPair (D.obs (representative c)))
    (fixed : ∀ c, LoopFixed D (representative c) (p c))
    {i j : C} (same : i = j) {a b : D.Obj} (e : D.Hom a b)
    (u : Walk D (representative i) a) (v : Walk D (representative j) b) :
    (D.iso a b e).mapPair (u.transport (p i)) = v.transport (p j) := by
  cases same
  have h := fixed i ((u.append (.fwd e (.nil b))).append v.reverse)
  rw [transport_append, transport_append] at h
  change v.reverse.transport ((D.iso a b e).mapPair (u.transport (p i))) = p i at h
  have e' := congrArg v.transport h
  rwa [reverse_transport_transport] at e'

/-- Given explicit component representatives and routes, every assignment
of loop-fixed values at the representatives extends uniquely to a natural
section. A natural extension forces the stated loop fixes. -/
theorem component_values_iff_unique_section (component : D.Obj → C)
    (rightInverse : ∀ c, component (representative c) = c)
    (route : ∀ a, Walk D (representative (component a)) a)
    (sameComponent : ∀ {a b : D.Obj}, D.Hom a b → component a = component b)
    (p : ∀ c, NonZeroPair (D.obs (representative c))) :
    (∀ c, LoopFixed D (representative c) (p c)) ↔
      ∃ s : HSec D, HIsNatural D s ∧ (∀ c, s (representative c) = p c) ∧
        ∀ t : HSec D, HIsNatural D t → (∀ c, t (representative c) = p c) → t = s := by
  constructor
  · intro fixed
    let s : HSec D := fun a => (route a).transport (p (component a))
    refine ⟨s, ?_, ?_, ?_⟩
    · intro a b e
      exact transport_across_arrow representative p fixed (sameComponent e) e (route a) (route b)
    · intro c
      exact transport_to_representative representative p fixed (rightInverse c) (route (representative c))
    · intro t ht agrees
      funext a
      change t a = (route a).transport (p (component a))
      rw [← agrees (component a)]
      exact (transport_of_natural ht (route a)).symm
  · rintro ⟨s, hs, agrees, _⟩ c w
    rw [← agrees c]
    exact transport_of_natural hs w

end Components

/-- The unqualified local-to-global implication, for every family. By
root_loop_pairs_iff this is the unresolved implication of OWE-28. -/
def UnrestrictedGluing : Prop :=
  ∀ D : HFamily, LocalLoopPairs D → ∃ s : HSec D, HIsNatural D s

private inductive Sign (p : Prop) where
  | agree : p → Sign p
  | disagree : (¬ p) → Sign p

private def signedIso {p : Prop} : Sign p → PresIso boolEqObs boolEqObs
  | .agree _ => PresIso.refl boolEqObs
  | .disagree _ => negIso

private theorem signed_iso_eq {p : Prop} (u v : Sign p) : signedIso u = signedIso v := by
  cases u with
  | agree hp =>
    cases v with
    | agree _ => rfl
    | disagree hn => exact (hn hp).elim
  | disagree hn =>
    cases v with
    | agree hp => exact (hn hp).elim
    | disagree _ => rfl

/-- An agreement arrow needs p and a disagreement arrow needs ¬p.
At most one of the two signs can occur. -/
private abbrev signFamily (p : Prop) : HFamily where
  Obj := Bool
  car _ := Bool
  res _ := Bool
  obs _ := boolEqObs
  Hom
    | false, true => Sign p
    | _, _ => Empty
  iso
    | false, true, h => signedIso h
    | false, false, h => h.elim
    | true, false, h => h.elim
    | true, true, h => h.elim

private def edgeSign {p : Prop} {a b : Bool} : (signFamily p).Hom a b → Sign p :=
  match a, b with
  | false, true => id
  | false, false => Empty.elim
  | true, false => Empty.elim
  | true, true => Empty.elim

private def basedSection {p : Prop} (root : Bool) (h : Sign p) : HSec (signFamily p)
  | false => if root then (signedIso h).symm.mapPair boolPair else boolPair
  | true => if root then boolPair else (signedIso h).mapPair boolPair

private theorem based_at {p : Prop} (root : Bool) (h : Sign p) :
    basedSection root h root = boolPair := by cases root <;> rfl

private theorem based_natural {p : Prop} (root : Bool) (h : Sign p) :
    HIsNatural (signFamily p) (basedSection root h) := by
  intro a b g
  cases a <;> cases b
  · exact g.elim
  · change (signedIso g).mapPair (basedSection root h false) = basedSection root h true
    rw [signed_iso_eq g h]
    cases root
    · rfl
    · exact mapPair_symm_right (signedIso h) boolPair
  · exact g.elim
  · exact g.elim

private theorem loop_fixes_with_sign {p : Prop} {a : Bool} (h : Sign p)
    (w : Walk (signFamily p) a a) : w.transport boolPair = boolPair := by
  have holds := transport_of_natural (based_natural a h) w
  rwa [based_at] at holds

private theorem sign_family_local (p : Prop) : LocalLoopPairs (signFamily p) := by
  refine ⟨fun _ => boolPair, ?_⟩
  intro a w
  cases w with
  | nil _ => rfl
  | fwd g tail => exact loop_fixes_with_sign (edgeSign g) (.fwd g tail)
  | bwd g tail => exact loop_fixes_with_sign (edgeSign g) (.bwd g tail)

/-- The unrestricted implication already entails weak excluded middle. Even
on two objects, loop-fixed local pairs can leave the connecting sign unpriced. -/
theorem unrestricted_gluing_implies_weak_excluded_middle (glue : UnrestrictedGluing) :
    ∀ p : Prop, ¬p ∨ ¬¬p := by
  intro p
  obtain ⟨s, hs⟩ := glue (signFamily p) (sign_family_local p)
  by_cases h : (s false).val.1 = (s true).val.1
  · right
    intro hn
    have e := congrArg (fun v : NonZeroPair boolEqObs => v.val.1)
      (hs false true (Sign.disagree hn))
    change (!(s false).val.1) = (s true).val.1 at e
    rw [← h] at e
    exact (show ∀ b : Bool, (!b) ≠ b from by decide) _ e
  · left
    intro hp
    have e := congrArg (fun v : NonZeroPair boolEqObs => v.val.1)
      (hs false true (Sign.agree hp))
    exact h e

end WitnessedDifference.ComponentHolonomy
