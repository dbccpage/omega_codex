/- OWE-200 bounded advance. Lean core only; no imports.
   Meta principles (matching DER-400/DER-402 statements as recorded in the
   node inputs), their internal forms on the two-leaf fork diagram model,
   and a weak Boolean comprehension rung. -/

namespace Owe200Fork

/-- Excluded middle over `Prop` (DER-400's `EM`). -/
@[reducible] def EM : Prop := ∀ P : Prop, P ∨ ¬P

/-- Weak excluded middle (DER-400's weak law). -/
@[reducible] def WLEM : Prop := ∀ P : Prop, ¬P ∨ ¬¬P

/-- Boolean comprehension: every predicate has a Boolean characteristic
    function (DER-400's `BoolComp`). -/
@[reducible] def BoolComp : Prop :=
  ∀ (α : Type) (p : α → Prop), ∃ f : α → Bool, ∀ x, f x = true ↔ p x

/-- Unique choice (DER-402's `UniqueChoice`). -/
@[reducible] def UniqueChoice : Prop :=
  ∀ (α β : Type) (R : α → β → Prop),
    (∀ x, ∃ y, R x y ∧ ∀ z, R x z → z = y) → ∃ f : α → β, ∀ x, R x (f x)

/-- Unique choice into `Bool` (DER-400's `UniqueChoiceBool`). -/
@[reducible] def UniqueChoiceBool : Prop :=
  ∀ (α : Type) (R : α → Bool → Prop),
    (∀ x, ∃ b, R x b ∧ ∀ z, R x z → z = b) → ∃ f : α → Bool, ∀ x, R x (f x)

/-- Weak Boolean comprehension: every predicate has a Boolean test for its
    double negation. The rung between `WLEM` and `BoolComp`. -/
@[reducible] def WeakBoolComp : Prop :=
  ∀ (α : Type) (p : α → Prop), ∃ f : α → Bool, ∀ x, f x = true ↔ ¬¬p x

/-! ## The weak rung is exactly `WLEM ∧ UniqueChoiceBool` -/

theorem weakBoolComp_iff : WeakBoolComp ↔ WLEM ∧ UniqueChoiceBool := by
  constructor
  · intro h
    constructor
    · intro P
      obtain ⟨f, hf⟩ := h Unit (fun _ => P)
      cases hfu : f () with
      | false =>
        left
        intro hP
        have : f () = true := (hf ()).mpr (fun hn => hn hP)
        rw [hfu] at this
        exact Bool.false_ne_true this
      | true =>
        right
        exact (hf ()).mp hfu
    · intro α R hR
      obtain ⟨f, hf⟩ := h α (fun x => R x true)
      refine ⟨f, fun x => ?_⟩
      obtain ⟨b, hb, huniq⟩ := hR x
      cases hfx : f x with
      | true =>
        -- ¬¬ R x true, and totality+uniqueness force R x true
        have hnn : ¬¬R x true := (hf x).mp hfx
        cases b with
        | true => exact hb
        | false =>
          exfalso
          apply hnn
          intro hrt
          have : true = false := huniq true hrt
          exact Bool.noConfusion this
      | false =>
        have hnot : ¬R x true := by
          intro hrt
          have hnn : ¬¬R x true := fun hn => hn hrt
          have : f x = true := (hf x).mpr hnn
          rw [hfx] at this
          exact Bool.false_ne_true this
        cases b with
        | true => exact absurd hb hnot
        | false => exact hb
  · rintro ⟨hwlem, hucb⟩ α p
    -- Relation: true ↦ ¬¬p x, false ↦ ¬p x. Total by WLEM, single-valued
    -- because ¬¬p x and ¬p x are incompatible.
    obtain ⟨f, hf⟩ := hucb α
      (fun x b => match b with | true => ¬¬p x | false => ¬p x) (by
      intro x
      cases hwlem (p x) with
      | inl hnp => exact ⟨false, hnp, fun b hb => by cases b with
          | true => exact absurd hnp hb
          | false => rfl⟩
      | inr hnnp => exact ⟨true, hnnp, fun b hb => by cases b with
          | true => rfl
          | false => exact absurd hb hnnp⟩)
    refine ⟨f, fun x => ?_⟩
    have hfx := hf x
    constructor
    · intro htrue
      rw [htrue] at hfx
      exact hfx
    · intro hnnp
      cases h : f x with
      | true => rfl
      | false =>
        rw [h] at hfx
        exact absurd hfx hnnp

/-- Boundary check against DER-400's pricing `BoolComp ↔ EM ∧
    UniqueChoiceBool`: adding `EM` to the weak rung recovers `BoolComp`,
    consistently with `weakBoolComp_iff`. -/
theorem boolComp_of_em_weakBoolComp : EM → WeakBoolComp → BoolComp := by
  intro hem hweak α p
  obtain ⟨f, hf⟩ := hweak α p
  refine ⟨f, fun x => ?_⟩
  constructor
  · intro htrue
    have hnn : ¬¬p x := (hf x).mp htrue
    cases hem (p x) with
    | inl hp => exact hp
    | inr hnp => exact absurd hnp hnn
  · intro hp
    exact (hf x).mpr (fun hn => hn hp)

/-- Each EM instance is double-negation provable; the schema is not
    thereby decided. -/
theorem not_not_em_instance (P : Prop) : ¬¬(P ∨ ¬P) :=
  fun h => h (Or.inr (fun hp => h (Or.inl hp)))

/-! ## The two-leaf fork

Worlds: a root with two incomparable leaves. A proposition of the fork is
a monotone family of truth values; a data type is a diagram of sets with
restriction maps root → leaf. -/

inductive World where
  | root | left | right
deriving DecidableEq

/-- Accessibility: the root sees both leaves; leaves see only themselves. -/
def World.le (u v : World) : Prop := u = World.root ∨ u = v

/-- A fork proposition: monotone truth values. -/
structure ForkProp where
  holds : World → Prop
  mono : ∀ {u v : World}, u.le v → holds u → holds v

/-- Kripke negation at a world. -/
def ForkProp.negAt (P : ForkProp) (w : World) : Prop :=
  ∀ v, w.le v → ¬P.holds v

/-- The atom true only at the left leaf (DER-16120's fork atom). -/
def leftAtom : ForkProp where
  holds w := w = World.left
  mono := by
    intro u v huv hu
    subst hu
    cases huv with
    | inl h => exact World.noConfusion h
    | inr h => exact h.symm

/-- Internal EM at the root of the fork. -/
@[reducible] def EMFork : Prop :=
  ∀ P : ForkProp, P.holds .root ∨ P.negAt .root

/-- Internal WLEM at the root of the fork. -/
@[reducible] def WLEMFork : Prop :=
  ∀ P : ForkProp, P.negAt .root ∨ ∀ v, World.le .root v → ¬P.negAt v

/-- Internal Boolean comprehension on the terminal diagram: a constant
    Boolean classifying the proposition at every world. -/
@[reducible] def BoolCompFork : Prop :=
  ∀ P : ForkProp, ∃ b : Bool, ∀ w, (b = true ↔ P.holds w)

theorem not_emFork : ¬EMFork := by
  intro h
  cases h leftAtom with
  | inl hroot => exact World.noConfusion hroot
  | inr hneg => exact hneg .left (Or.inl rfl) rfl

theorem not_wlemFork : ¬WLEMFork := by
  intro h
  cases h leftAtom with
  | inl hneg => exact hneg .left (Or.inl rfl) rfl
  | inr hnn =>
    apply hnn .right (Or.inl rfl)
    intro v hv
    cases v with
    | root => intro hroot; exact World.noConfusion hroot
    | left =>
      cases hv with
      | inl h => exact World.noConfusion h
      | inr h => exact World.noConfusion h
    | right => intro hright; exact World.noConfusion hright

theorem not_boolCompFork : ¬BoolCompFork := by
  intro h
  obtain ⟨b, hb⟩ := h leftAtom
  have hleft : b = true := (hb .left).mpr rfl
  have hright : ¬(b = true) := fun ht => World.noConfusion ((hb .right).mp ht)
  exact hright hleft

/-! ## Diagram types and unique choice on the fork

A fork data type is a diagram `X₀ → X₁`, `X₀ → X₂`. A relation is a
subdiagram of the product: fibrewise predicates stable under restriction.
Internal unique choice asks for a diagram map whose graph is the relation. -/

structure ForkType where
  carrier : World → Type
  resLeft : carrier .root → carrier .left
  resRight : carrier .root → carrier .right

structure ForkMap (X Y : ForkType) where
  fn : ∀ w, X.carrier w → Y.carrier w
  natLeft : ∀ x, fn .left (X.resLeft x) = Y.resLeft (fn .root x)
  natRight : ∀ x, fn .right (X.resRight x) = Y.resRight (fn .root x)

/-- Constant diagram. -/
def ForkType.const (α : Type) : ForkType where
  carrier _ := α
  resLeft := id
  resRight := id

/-- A subdiagram relation between fork types. -/
structure ForkRel (X Y : ForkType) where
  rel : ∀ w, X.carrier w → Y.carrier w → Prop
  stableLeft : ∀ {x y}, rel .root x y → rel .left (X.resLeft x) (Y.resLeft y)
  stableRight : ∀ {x y}, rel .root x y → rel .right (X.resRight x) (Y.resRight y)

/-- Internal unique choice on fork diagrams. -/
@[reducible] def UniqueChoiceFork : Prop :=
  ∀ (X Y : ForkType) (R : ForkRel X Y),
    (∀ w x, ∃ y, R.rel w x y ∧ ∀ z, R.rel w x z → z = y) →
    ∃ f : ForkMap X Y, ∀ w x, R.rel w x (f.fn w x)

/-- Internal unique choice into the constant Boolean diagram. -/
@[reducible] def UniqueChoiceBoolFork : Prop :=
  ∀ (X : ForkType) (R : ForkRel X (ForkType.const Bool)),
    (∀ w x, ∃ b, R.rel w x b ∧ ∀ z, R.rel w x z → z = b) →
    ∃ f : ForkMap X (ForkType.const Bool), ∀ w x, R.rel w x (f.fn w x)

/-- The fork's unique-choice verdict is priced exactly by meta-level
    unique choice: extracting the fibrewise functions from their graphs
    is unique choice itself; naturality then follows from stability and
    single-valuedness at the leaves. In a set model, where a function is
    its graph, this extraction is free — that is the exact Term the
    diagram prose spends. -/
theorem uniqueChoiceFork_iff : UniqueChoiceFork ↔ UniqueChoice := by
  constructor
  · intro h α β R hR
    obtain ⟨f, hf⟩ := h (ForkType.const α) (ForkType.const β)
      ⟨fun _ => R, fun hr => hr, fun hr => hr⟩ (fun _ x => hR x)
    exact ⟨f.fn .root, hf .root⟩
  · intro huc X Y R hR
    obtain ⟨f₀, hf₀⟩ := huc _ _ (R.rel .root) (hR .root)
    obtain ⟨f₁, hf₁⟩ := huc _ _ (R.rel .left) (hR .left)
    obtain ⟨f₂, hf₂⟩ := huc _ _ (R.rel .right) (hR .right)
    refine ⟨⟨fun w => match w with
              | .root => f₀ | .left => f₁ | .right => f₂, ?_, ?_⟩, ?_⟩
    · intro x
      -- Both sides are related to `X.resLeft x` at the left leaf;
      -- single-valuedness there identifies them.
      obtain ⟨y, hy, huniq⟩ := hR .left (X.resLeft x)
      have h1 : R.rel .left (X.resLeft x) (f₁ (X.resLeft x)) := hf₁ _
      have h2 : R.rel .left (X.resLeft x) (Y.resLeft (f₀ x)) :=
        R.stableLeft (hf₀ x)
      show f₁ (X.resLeft x) = Y.resLeft (f₀ x)
      rw [huniq _ h1, huniq _ h2]
    · intro x
      obtain ⟨y, hy, huniq⟩ := hR .right (X.resRight x)
      have h1 : R.rel .right (X.resRight x) (f₂ (X.resRight x)) := hf₂ _
      have h2 : R.rel .right (X.resRight x) (Y.resRight (f₀ x)) :=
        R.stableRight (hf₀ x)
      show f₂ (X.resRight x) = Y.resRight (f₀ x)
      rw [huniq _ h1, huniq _ h2]
    · intro w x
      cases w with
      | root => exact hf₀ x
      | left => exact hf₁ x
      | right => exact hf₂ x

/-- Same pricing for the Boolean form. -/
theorem uniqueChoiceBoolFork_iff :
    UniqueChoiceBoolFork ↔ UniqueChoiceBool := by
  constructor
  · intro h α R hR
    obtain ⟨f, hf⟩ := h (ForkType.const α)
      ⟨fun _ => R, fun hr => hr, fun hr => hr⟩ (fun _ x => hR x)
    exact ⟨f.fn .root, hf .root⟩
  · intro hucb X R hR
    obtain ⟨f₀, hf₀⟩ := hucb _ (R.rel .root) (hR .root)
    obtain ⟨f₁, hf₁⟩ := hucb _ (R.rel .left) (hR .left)
    obtain ⟨f₂, hf₂⟩ := hucb _ (R.rel .right) (hR .right)
    refine ⟨⟨fun w => match w with
              | .root => f₀ | .left => f₁ | .right => f₂, ?_, ?_⟩, ?_⟩
    · intro x
      obtain ⟨y, hy, huniq⟩ := hR .left (X.resLeft x)
      have h1 : R.rel .left (X.resLeft x) (f₁ (X.resLeft x)) := hf₁ _
      have h2 : R.rel .left (X.resLeft x) (f₀ x) := R.stableLeft (hf₀ x)
      show f₁ (X.resLeft x) = f₀ x
      rw [huniq _ h1, huniq _ h2]
    · intro x
      obtain ⟨y, hy, huniq⟩ := hR .right (X.resRight x)
      have h1 : R.rel .right (X.resRight x) (f₂ (X.resRight x)) := hf₂ _
      have h2 : R.rel .right (X.resRight x) (f₀ x) := R.stableRight (hf₀ x)
      show f₂ (X.resRight x) = f₀ x
      rw [huniq _ h1, huniq _ h2]
    · intro w x
      cases w with
      | root => exact hf₀ x
      | left => exact hf₁ x
      | right => exact hf₂ x

/-- Conditional separation, stated exactly: if meta unique choice held,
    the fork would satisfy internal unique choice while refuting internal
    EM, WLEM and Boolean comprehension. The fork therefore separates
    unique choice from EM/WLEM/BoolComp in any host sound for this
    diagram semantics; it does not, by itself, decide meta unique choice. -/
theorem fork_separation_of_uniqueChoice (huc : UniqueChoice) :
    UniqueChoiceFork ∧ ¬EMFork ∧ ¬WLEMFork ∧ ¬BoolCompFork :=
  ⟨uniqueChoiceFork_iff.mpr huc, not_emFork, not_wlemFork, not_boolCompFork⟩

end Owe200Fork

#print axioms Owe200Fork.weakBoolComp_iff
#print axioms Owe200Fork.boolComp_of_em_weakBoolComp
#print axioms Owe200Fork.not_emFork
#print axioms Owe200Fork.not_wlemFork
#print axioms Owe200Fork.not_boolCompFork
#print axioms Owe200Fork.uniqueChoiceFork_iff
#print axioms Owe200Fork.uniqueChoiceBoolFork_iff
#print axioms Owe200Fork.fork_separation_of_uniqueChoice
