/-!
  # Presheaf.StrictCompletion
  Covering-edge descent and order-indexed strict functorial completion.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.Presheaf

universe u v w z

def ChainComposition
    {A : Type u} {B : Type v} {C : Type w}
    (rCB : C -> B) (rBA : B -> A) (rCA : C -> A) : Prop :=
  forall c : C, rBA (rCB c) = rCA c

theorem strict_completion_from_covering_edges
    {A : Type u} {B : Type v} {C : Type w}
    (rCB : C -> B) (rBA : B -> A) :
    exists rCA : C -> A, ChainComposition rCB rBA rCA := by
  exact ⟨fun c => rBA (rCB c), by intro c; rfl⟩

theorem strict_completion_unique_from_chain
    {A : Type u} {B : Type v} {C : Type w}
    {rCB : C -> B} {rBA : B -> A} {rCA sCA : C -> A}
    (hr : ChainComposition rCB rBA rCA)
    (hs : ChainComposition rCB rBA sCA) :
    rCA = sCA := by
  funext c
  exact (hr c).symm.trans (hs c)

theorem diamond_path_independence
    {A : Type u} {B : Type v} {D : Type w} {C : Type z}
    {rCB : C -> B} {rBA : B -> A}
    {rCD : C -> D} {rDA : D -> A}
    (h : forall c : C, rBA (rCB c) = rDA (rCD c)) :
    forall c : C, rBA (rCB c) = rDA (rCD c) :=
  h

theorem diamond_path_independence_of_common_completion
    {A : Type u} {B : Type v} {D : Type w} {C : Type z}
    {rCB : C -> B} {rBA : B -> A}
    {rCD : C -> D} {rDA : D -> A} {rCA : C -> A}
    (hleft : ChainComposition rCB rBA rCA)
    (hright : ChainComposition rCD rDA rCA) :
    forall c : C, rBA (rCB c) = rDA (rCD c) := by
  intro c
  exact (hleft c).trans (hright c).symm

/-- Order-indexed strict presheaf completion: restrictions `Fiber c -> Fiber a` are supplied
    only when `le a c` holds in the poset/preorder relation `le`. -/
structure StrictCompletion (Obj : Type u) (le : Obj -> Obj -> Prop) (Fiber : Obj -> Type v) where
  le_refl : forall a : Obj, le a a
  le_trans : forall {a b c : Obj}, le a b -> le b c -> le a c
  restr : forall {a c : Obj}, le a c -> Fiber c -> Fiber a
  id_law : forall (a : Obj) (x : Fiber a), restr (le_refl a) x = x
  comp_law :
    forall {a b c : Obj} (hab : le a b) (hbc : le b c) (x : Fiber c),
      restr hab (restr hbc x) = restr (le_trans hab hbc) x

namespace StrictCompletion

theorem identity
    {Obj : Type u} {le : Obj -> Obj -> Prop} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj le Fiber) (a : Obj) (x : Fiber a) :
    S.restr (S.le_refl a) x = x :=
  S.id_law a x

theorem chain_law
    {Obj : Type u} {le : Obj -> Obj -> Prop} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj le Fiber)
    {a b c : Obj} (hab : le a b) (hbc : le b c) (x : Fiber c) :
    S.restr hab (S.restr hbc x) = S.restr (S.le_trans hab hbc) x :=
  S.comp_law hab hbc x

theorem diamond
    {Obj : Type u} {le : Obj -> Obj -> Prop} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj le Fiber)
    {a b d c : Obj}
    (hab : le a b) (hbc : le b c)
    (had : le a d) (hdc : le d c)
    (hac : le a c)
    (x : Fiber c)
    (hleft : S.restr hab (S.restr hbc x) = S.restr hac x)
    (hright : S.restr had (S.restr hdc x) = S.restr hac x) :
    S.restr hab (S.restr hbc x) =
      S.restr had (S.restr hdc x) := by
  exact hleft.trans hright.symm

theorem diamond_from_chain_law
    {Obj : Type u} {le : Obj -> Obj -> Prop} {Fiber : Obj -> Type v}
    (S : StrictCompletion Obj le Fiber)
    {a b d c : Obj}
    (hab : le a b) (hbc : le b c)
    (had : le a d) (hdc : le d c)
    (x : Fiber c) :
    S.restr hab (S.restr hbc x) =
      S.restr had (S.restr hdc x) := by
  have h1 : S.restr hab (S.restr hbc x) = S.restr (S.le_trans hab hbc) x :=
    S.chain_law hab hbc x
  have h2 : S.restr had (S.restr hdc x) = S.restr (S.le_trans had hdc) x :=
    S.chain_law had hdc x
  have hproof : S.le_trans hab hbc = S.le_trans had hdc := Subsingleton.elim _ _
  rw [h1, h2, hproof]

/-- Directed two-object order `false <= true` on `Bool`. -/
def TwoChainLe (a c : Bool) : Prop :=
  a = false ∨ a = c

/-- Information-losing fiber over the two-object chain: `Bool` at the top object `true`
    and `Unit` at the bottom object `false`. -/
def BoolToUnitFiber : Bool -> Type
  | true => Bool
  | false => Unit

/-- Order-indexed restriction map for `BoolToUnitFiber`: identity on `true <= true` and `false <= false`,
    and the constant forgetting map `Bool -> Unit` on `false <= true`. -/
def boolToUnitRestr : {a c : Bool} -> TwoChainLe a c -> BoolToUnitFiber c -> BoolToUnitFiber a
  | false, false, _, _ => ()
  | false, true, _, _ => ()
  | true, true, _, x => x
  | true, false, h, _ => False.elim (by cases h with | inl h0 => cases h0 | inr h1 => cases h1)

/-- Concrete regression fixture: two-object `Bool -> Unit` information-losing `StrictCompletion`. -/
def boolToUnitCompletion : StrictCompletion Bool TwoChainLe BoolToUnitFiber where
  le_refl := fun a => Or.inr rfl
  le_trans := by
    intro a b c hab hbc
    cases hab with
    | inl ha => exact Or.inl ha
    | inr hab_eq =>
      subst hab_eq
      exact hbc
  restr := boolToUnitRestr
  id_law := by
    intro a x
    cases a <;> cases x <;> rfl
  comp_law := by
    intro a b c hab hbc x
    cases a <;> cases b <;> cases c
    · rfl
    · rfl
    · cases hbc with
      | inl h0 => cases h0
      | inr h1 => cases h1
    · rfl
    · cases hab with
      | inl h0 => cases h0
      | inr h1 => cases h1
    · cases hab with
      | inl h0 => cases h0
      | inr h1 => cases h1
    · cases hbc with
      | inl h0 => cases h0
      | inr h1 => cases h1
    · rfl

/-- Recurrence theorem: The non-invertible restriction `Bool -> Unit` along `false <= true`
    identifies distinct sections `true` and `false` of the top fiber without forcing bijectivity. -/
theorem bool_to_unit_restriction_non_injective :
    have hle : TwoChainLe false true := Or.inl rfl
    boolToUnitCompletion.restr hle (true : BoolToUnitFiber true) =
      boolToUnitCompletion.restr hle (false : BoolToUnitFiber true) ∧
    (true : BoolToUnitFiber true) ≠ (false : BoolToUnitFiber true) := by
  exact ⟨rfl, by decide⟩

end StrictCompletion

end ProjectionObstruction.Presheaf
