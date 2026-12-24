namespace Continuation

variable {S A O : Type}

-- The action can be disabled. A successful empty experiment always reports the current state.
def observe (step : S → A → Option S) (out : S → O) (s : S) : List A → Option O
  | [] => some (out s)
  | a :: w => (step s a).bind (fun t => observe step out t w)

def FutureEq (step : S → A → Option S) (out : S → O) (s t : S) : Prop :=
  ∀ w, observe step out s w = observe step out t w

def RelatedNext (R : S → S → Prop) : Option S → Option S → Prop
  | none, none => True
  | some s, some t => R s t
  | _, _ => False

def Stable (step : S → A → Option S) (out : S → O) (R : S → S → Prop) : Prop :=
  ∀ s t, R s t → out s = out t ∧ ∀ a, RelatedNext R (step s a) (step t a)

theorem futureEq_stable (step : S → A → Option S) (out : S → O) :
    Stable step out (FutureEq step out) := by
  intro s t h
  constructor
  · simpa [observe] using h []
  · intro a
    cases hs : step s a with
    | none =>
      cases ht : step t a with
      | none => trivial
      | some v => simpa [observe, hs, ht] using h [a]
    | some u =>
      cases ht : step t a with
      | none => simpa [observe, hs, ht] using h [a]
      | some v =>
        intro w
        simpa [observe, hs, ht] using h (a :: w)

theorem stable_preserves_futures (step : S → A → Option S) (out : S → O)
    (R : S → S → Prop) (stable : Stable step out R) {s t : S} (related : R s t) :
    FutureEq step out s t := by
  intro w
  induction w generalizing s t with
  | nil => simp [observe, (stable s t related).1]
  | cons a w ih =>
    have next := (stable s t related).2 a
    cases hs : step s a <;> cases ht : step t a <;>
      simp_all [observe, RelatedNext]
    exact ih next

-- Equality of a current record survives every finite continuation exactly under the one-step test.
theorem record_suffices_iff (step : S → A → Option S) (q : S → O) :
    (∀ s t, q s = q t → FutureEq step q s t) ↔
      Stable step q (fun s t => q s = q t) := by
  constructor
  · intro all s t eq
    have stable := futureEq_stable step q s t (all s t eq)
    refine ⟨eq, fun a => ?_⟩
    have next := stable.2 a
    cases hs : step s a <;> cases ht : step t a <;>
      simp [RelatedNext, hs, ht] at next ⊢
    simpa [observe] using next []
  · intro stable s t eq
    exact stable_preserves_futures step q _ stable eq

end Continuation
