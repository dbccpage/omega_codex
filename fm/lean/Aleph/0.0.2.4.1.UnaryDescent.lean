import Aleph.«0.0.2.3.2.DiffInterface»
import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
# Aleph.«0.0.2.4.1.UnaryDescent»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/UnaryDescent.lean`.
Delegates `descend_exists_iff` and `descend_unique` to the canonical
universe-polymorphic theorems in `Aleph.«0.0.2.1.1.ZeroEquivalence»`.
Axioms used: `funext` (`descend_unique`) and `Quot.sound` (`descend_exists_iff`).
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

/-- **Existence iff compatibility** (delegates to `ZeroEquivalence.unary_descends_iff`). -/
theorem descend_exists_iff (O : DiffObs X R) (f : X → Y) :
    (∃ F : ObsQuotient O → Y, ∀ x, F (ObsQuotient.mk O x) = f x) ↔
      ClassConstant O f :=
  OmegaCodex.ZeroEquivalence.unary_descends_iff (obsSetoid O) f

/-- **Global uniqueness** (delegates to `ZeroEquivalence.unaryFactor_unique`). -/
theorem descend_unique (O : DiffObs X R) (f : X → Y)
    (F G : ObsQuotient O → Y)
    (hF : ∀ x, F (ObsQuotient.mk O x) = f x)
    (hG : ∀ x, G (ObsQuotient.mk O x) = f x) : F = G :=
  let hconst : OmegaCodex.ZeroEquivalence.UnaryCongruent (obsSetoid O) f :=
    (descend_exists_iff O f).mp ⟨F, hF⟩
  (OmegaCodex.ZeroEquivalence.unaryFactor_unique (obsSetoid O) f hconst F hF).trans
    (OmegaCodex.ZeroEquivalence.unaryFactor_unique (obsSetoid O) f hconst G hG).symm

#print axioms descend_exists_iff
#print axioms descend_unique

end ObsDescent
