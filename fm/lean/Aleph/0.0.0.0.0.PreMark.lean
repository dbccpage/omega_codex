/-!
# Aleph.PreMark — reading before a named token

AuthorityEffect: None.

A local input shape S may be empty. A uniform way to read a value of
every result type from an S-indexed input already selects a position
(by evaluation at `id : S → S`; `possible` does not spend `Natural r` in
its forward direction). Uniformity (`Natural`) is spent in `representation`
and `noAnonymousChoice` to force agreement across all result types `X`.
This uses host Type, functions, identity and equality. It does not generate S.
The logical order is PreMark → Mark within one stable reading address.

Terms (host, priced): Lean `Type` (monomorphic, not `Type u`), `Prop`,
dependent functions, identity/`Eq`, and the inductives `Empty`, `Unit`,
and `Bool` (`noAnonymousChoice` uses `Bool`/`Bool.not` as a two-element
diagnostic carrier). This is a Lean-internal model of reading before a
named token, not a pre-Lean bottom: `Read S` already takes the shape `S`
and the universe as terms. Anthology copies of this material under other
names (e.g. a `BottomMost`/`Seam` assembly) are not owners and are not
added; this file, `0.0.0.0.0.Mark`, and `0.0.0.0.0.MinusOne` are.
-/
namespace Aleph.PreMark

abbrev Read (S : Type) := (X : Type) → (S → X) → X

def Natural {S : Type} (r : Read S) : Prop :=
  ∀ (X Y : Type) (f : X → Y) (a : S → X), r Y (fun i => f (a i)) = f (r X a)

def atSlot {S : Type} (s : S) : Read S := fun _ a => a s

theorem atSlot_natural {S : Type} (s : S) : Natural (atSlot s) :=
  fun _ _ _ _ => rfl

/-- Distinct slots determine distinct readers (tested at `id : S → S`). -/
theorem atSlot_injective {S : Type} {s₁ s₂ : S}
    (h : ∀ (X : Type) (a : S → X), atSlot s₁ X a = atSlot s₂ X a) : s₁ = s₂ :=
  h S id

theorem representation {S : Type} (r : Read S) (h : Natural r)
    (X : Type) (a : S → X) : r X a = a (r S id) :=
  h S X a id

/-- Note: the forward direction uses only evaluation at `id : S → S`;
`Natural r` is not consumed there. Uniformity is used in `representation`
and `noAnonymousChoice`. -/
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

#print axioms atSlot_injective
#print axioms no_empty_reader
#print axioms representation
#print axioms possible
#print axioms noAnonymousChoice

end Aleph.PreMark
