/-!
# Aleph.PreMark — reading before a named token

AuthorityEffect: None.

A local input shape S may be empty. A uniform way to read a value of
every result type from an S-indexed input already selects a position.
This uses host Type, functions, identity and equality. It does not generate S.
The logical order is PreMark → Mark within one stable reading address.
-/
namespace Aleph.PreMark

abbrev Read (S : Type) := (X : Type) → (S → X) → X

def Natural {S : Type} (r : Read S) : Prop :=
  ∀ (X Y : Type) (f : X → Y) (a : S → X), r Y (fun i => f (a i)) = f (r X a)

def atSlot {S : Type} (s : S) : Read S := fun _ a => a s

theorem atSlot_natural {S : Type} (s : S) : Natural (atSlot s) :=
  fun _ _ _ _ => rfl

theorem representation {S : Type} (r : Read S) (h : Natural r)
    (X : Type) (a : S → X) : r X a = a (r S id) :=
  h S X a id

theorem possible (S : Type) : (∃ r : Read S, Natural r) ↔ Nonempty S := by
  constructor
  · rintro ⟨r, _⟩
    exact ⟨r S id⟩
  · rintro ⟨s⟩
    exact ⟨atSlot s, atSlot_natural s⟩

-- Even for Bool, a choice cannot be invariant under swapping the inputs.
theorem noAnonymousChoice (r : Read Bool) (h : Natural r) :
    r Bool Bool.not ≠ r Bool id := by
  rw [representation r h Bool Bool.not]
  cases r Bool id <;> decide

theorem no_empty_reader (r : Read Empty) : False := nomatch (r Empty id)

#print axioms no_empty_reader
#print axioms representation
#print axioms possible
#print axioms noAnonymousChoice

end Aleph.PreMark
