import Mathlib.Data.Set.Basic

namespace Paper022.WangBuehlerKanTransport

universe u

-- Finite-discrete approximation of the Wang-Buehler transport picture.
-- This deliberately avoids claiming full categorical generality: it captures the
-- proof kernel needed by Paper 022a.

variable {OldSchema NewSchema : Type u}
variable (u : OldSchema → NewSchema)

variable {Evidence : Type u}
variable (I : OldSchema → Set Evidence)

-- Transported evidence: the union of old evidence over old objects mapped to y.
def Lan (y : NewSchema) : Set Evidence :=
  { e | ∃ x : OldSchema, u x = y ∧ e ∈ I x }

-- Theorem A: if a new schema object has no old preimage, transported old
-- evidence for that object is empty.
theorem transport_empty_of_no_preimage (y : NewSchema) (h : ∀ x, u x ≠ y) :
  Lan u I y = ∅ := by
  ext e
  constructor
  · intro he
    rcases he with ⟨x, h_eq, _⟩
    exact False.elim ((h x) h_eq)
  · intro he
    cases he

-- Accepted post-transition evidence at a new-schema object.
variable (J : NewSchema → Set Evidence)

-- Residual evidence is accepted evidence not supplied by old-evidence transport.
def Residual (y : NewSchema) : Set Evidence :=
  { e | e ∈ J y ∧ e ∉ Lan u I y }

-- If old transport is empty and the new state accepts e at y, then e is
-- residual content. This is residual detection, not certification.
theorem accepted_at_unreachable_is_residual
    (y : NewSchema) (e : Evidence)
    (h : ∀ x, u x ≠ y)
    (he : e ∈ J y) :
    e ∈ Residual u I J y := by
  constructor
  · exact he
  · rw [transport_empty_of_no_preimage (u := u) (I := I) y h]
    simp

end Paper022.WangBuehlerKanTransport
