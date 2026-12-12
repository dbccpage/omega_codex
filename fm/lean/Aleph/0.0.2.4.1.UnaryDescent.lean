import Aleph.«0.0.2.3.2.DiffInterface»

/-!
# Aleph.«0.0.2.4.1.UnaryDescent»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/UnaryDescent.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# A readout on the observer quotient

These are the two definitions and two theorems used by the U1 context
readings and the fixed Boolean reader. Their published names remain in
the `ObsDescent` namespace.
-/

namespace ObsDescent

open DiffInterface

variable {X R Y : Type}

/-- Compatibility of a view with the observer: constant on
zero-classes. -/
def ClassConstant (O : DiffObs X R) (f : X → Y) : Prop :=
  ∀ x y, ZeroRel O x y → f x = f y

/-- The descended view on the quotient. -/
def descend (O : DiffObs X R) (f : X → Y)
    (hf : ClassConstant O f) : ObsQuotient O → Y :=
  Quotient.lift f hf

/-- **Existence iff compatibility**: a view factors through the
quotient exactly when it is constant on zero-classes. -/
theorem descend_exists_iff (O : DiffObs X R) (f : X → Y) :
    (∃ F : ObsQuotient O → Y, ∀ x, F (ObsQuotient.mk O x) = f x) ↔
      ClassConstant O f := by
  constructor
  · intro h x y hxy
    obtain ⟨F, hF⟩ := h
    calc f x = F (ObsQuotient.mk O x) := (hF x).symm
      _ = F (ObsQuotient.mk O y) := by
            rw [obsQuotient_eq_of_zero O hxy]
      _ = f y := hF y
  · intro hf
    exact ⟨descend O f hf, fun _ => rfl⟩

/-- **Global uniqueness**: two factorizations agreeing on classes are
equal on the whole quotient, because the projection is epi. -/
theorem descend_unique (O : DiffObs X R) (f : X → Y)
    (F G : ObsQuotient O → Y)
    (hF : ∀ x, F (ObsQuotient.mk O x) = f x)
    (hG : ∀ x, G (ObsQuotient.mk O x) = f x) : F = G :=
  funext fun q =>
    Quotient.inductionOn q fun x => (hF x).trans (hG x).symm

end ObsDescent
