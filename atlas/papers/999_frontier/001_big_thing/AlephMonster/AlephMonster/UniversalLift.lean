/-
UniversalLift.lean — typed lift/forget interfaces: Refinement,
Extension, Completion.

Why this file exists: `Engine.FreeLift` quantifies over ALL types
and ALL functions, and therefore collapses — its unit is forced
bijective (`Engine.FreeLift.freeLift_unit_bijective`). Genuine
completions (group completion `Nat → Int`, localization
`Int → Rat`, adjoining `i : Rat → QGauss`, the natural number
object) are universal only relative to STRUCTURED carriers and
LAWFUL morphisms, and their units are not surjective. This file is
the minimal typed interface that separates the three moves the
paper conflated at its peril:

* `Refinement` — SAME carrier, finer forgetful report. Adjoining a
  datum `D` to `forget : U → B` gives `refineForget forget D :
  U → B × Q`; the residual shrinks (`Engine.residual_refine_subset`,
  `Engine.refinement_strict_at_collision`). Nothing is adjoined to
  the carrier; the report is refined until the reports differ.
* `Extension` — a unit `η : B → U` adjoining elements and/or
  operations. No law is assumed: `η` may be non-surjective (the
  adjoined elements are exactly the missed ones), may or may not be
  injective. An `Extension` alone has no universal property.
* `Completion` (= `UniversalExtension`) — an extension equipped
  with a universal property relative to lawful morphisms, in data
  form: for each structured target `Y`, lawful maps out of the
  completed object (`UpperData Y`) are in bijection, up to stated
  pointwise-style equivalences, with lawful maps out of the base
  object into the forgotten target (`BaseData Y`), naturally in `Y`
  under lawful target morphisms. This is
  `Hom_U(LX, Y) ≅ Hom_B(X, FY)` for a FIXED source `X`, with the
  forgetful direction given by `restrict` (precomposition with the
  unit / forgetting upper structure to base data) and the free
  direction by `extend`.

Terminology, precisely as used here. A STRUCTURED CARRIER is an
element `Y : Target`: in the instances, a bundled carrier together
with its structure (e.g. `Σ A : Type, AddCommGroup A`). A LAWFUL
MORPHISM is an element of `TargetHom Y Z`: in the instances, a map
preserving the structure (additive map, ring hom, pointed-endomap
map), with identity and composition supplied as data. FORGET is
`restrict`: it sends a lawful map out of the completed object to
the induced base datum (in the instances, precomposition with the
unit, resp. reading off the base-level data). `BaseEq`/`UpperEq`
are setoid-style equivalences on data (pointwise equality of the
underlying maps in every instance), with reflexivity/symmetry/
transitivity and congruence for `restrict`/`extend`/pushforward as
explicit fields, so no function extensionality is used anywhere.

holds_on Terms: the fields of `UniversalExtension` are the priced
Terms; the generic theorems use only those fields (no choice, no
funext). Instances in `Arithmetic.lean` / `EulerCore.lean` discharge
the fields from the previously proved universal properties; where
`extend` is extracted from an existence theorem it uses classical
choice, labelled at the instance. Host carriers `Nat`/`Int`/`Rat`
in those instances are IMPORTED from Lean core, as before.
Domain/codomain: `Target : Type 1` (bundled structured carriers),
data and lawful morphisms in `Type`.
Does NOT establish / NOT claimed: a functor `L` defined on all
objects, an adjunction varying in the source, unit/counit laws for
varying source, any category (no associativity/unit laws for
`TargetHom` composition are assumed beyond their action on data up
to `BaseEq`/`UpperEq`), existence of a completion for any
particular source (each instance is a separate priced input), or
that the completed carrier is constructed rather than imported.
AuthorityEffect: None.
-/

import AlephMonster.Engine

namespace AlephMonster.UniversalLift

open AlephMonster.Engine

/-! ## Refinement: same carrier, finer forget

Refinement changes the report, not the world: the carrier `U` is
fixed, the forgetful map is refined by adjoining a datum. This is
the Engine residual-refinement move, packaged. Contrast
`Extension`, which changes the carrier. -/

/-- A refinement situation: carrier `U`, forgetful report
`forget : U → B`, and a datum `datum : U → Q` to adjoin to the
report. The refined report is `refineForget forget datum`.

holds_on Terms: none; definition.
Does NOT establish: that adjoining `datum` empties the residual
(only the pairs `datum` separates are repaired). -/
structure Refinement (U B Q : Type) where
  forget : U → B
  datum : U → Q

namespace Refinement

variable {U B Q : Type} (R : Refinement U B Q)

/-- The refined forgetful map: same carrier, finer report. -/
def refinedForget : U → B × Q :=
  refineForget R.forget R.datum

/-- Refinement shrinks the residual (Engine theorem, restated for
the packaged interface).

holds_on Terms: none. -/
theorem residual_refined_subset {a b : U}
    (h : Residual R.refinedForget a b) : Residual R.forget a b :=
  residual_refine_subset h

/-- A pair separated by the datum is not residual for the refined
report: refinement repairs exactly the collisions the datum sees.

holds_on Terms: `R.datum a ≠ R.datum b`. -/
theorem separated_not_residual {a b : U}
    (hD : R.datum a ≠ R.datum b) :
    ¬ Residual R.refinedForget a b :=
  residual_refine_separated hD

end Refinement

/-! ## Extension: adjoining elements/operations

An extension is just a unit map into a (typically larger) carrier.
Unlike refinement the carrier changes; unlike completion no
universal property is asserted. Non-surjectivity of `η` is the
precise sense in which elements were genuinely adjoined, and it is
exactly what the unrestricted `Engine.FreeLift` forbids. -/

/-- An extension of `B` by `U` along unit `η : B → U`. No law is
assumed: adjoining elements/operations is recorded by the
structured carriers in each instance, not by this bare interface.

holds_on Terms: none; definition.
Does NOT establish: injectivity, surjectivity, or any universal
property (that is `Completion`). -/
structure Extension (B U : Type) where
  η : B → U

namespace Extension

variable {B U : Type} (E : Extension B U)

/-- An element of `U` missed by the unit: a genuinely adjoined
element. -/
def Missed (u : U) : Prop :=
  ∀ b, E.η b ≠ u

/-- A missed element witnesses non-surjectivity: the extension
genuinely adjoins. This is the situation `Engine.FreeLift` rules
out by quantifying over all functions.

holds_on Terms: the missed element `u` and `E.Missed u`.
Does NOT establish: that the adjoined element was needed or
minimal (that is the universal property, `Completion`). -/
theorem not_surjective_of_missed {u : U} (hu : E.Missed u) :
    ¬ Function.Surjective E.η :=
  fun hsurj => hu (hsurj u).choose (hsurj u).choose_spec

/-- An injective extension collapses nothing: its residual is
empty. Adjoining need not identify.

holds_on Terms: injectivity of `E.η`. -/
theorem no_residual_of_injective (hinj : Function.Injective E.η)
    (a b : B) : ¬ Residual E.η a b :=
  (injective_iff_no_residual E.η).mp hinj a b

/-- Boundary check against Tier 3: if an extension's unit were a
free lift in the unrestricted `Engine.FreeLift` sense, it would be
bijective and miss nothing. Non-surjective extensions therefore
cannot be presented as unrestricted free lifts; they need the
relativized `Completion` interface below.

holds_on Terms: the supplied `FreeLift B U` with unit `E.η`.
Does NOT establish: that completions are free lifts (they are not,
in this unrestricted sense). -/
theorem bijective_of_freeLift (F : FreeLift B U)
    (hη : F.η = E.η) :
    Function.Injective E.η ∧ Function.Surjective E.η := by
  rw [← hη]
  exact F.freeLift_unit_bijective

end Extension

/-! ## Completion: universal extension relative to lawful morphisms

`UniversalExtension` is the adjunction
`Hom_U(LX, Y) ≅ Hom_B(X, FY)` in data form, for a fixed source:
`restrict` is the forgetful direction (precompose with the unit /
forget upper structure), `extend` is the free direction, the two
are mutually inverse up to the stated equivalences, and `restrict`
is natural in the target under lawful morphisms. Naturality of
`extend` is then a theorem, not a field. -/

/-- A completion (universal extension) for a fixed source, relative
to structured targets and lawful morphisms.

Fields: bundled structured carriers `Target`; base data
`BaseData Y` (lawful maps from the base object into the forgotten
target, in instance form) and upper data `UpperData Y` (lawful
maps from the completed object into `Y`); setoid equivalences
`BaseEq`/`UpperEq` (pointwise in the instances) with congruence
fields; lawful target morphisms `TargetHom` with `homId`/`homComp`
and pushforward of data along them, functorial up to the
equivalences; `restrict` (forget) and `extend` (free), mutually
inverse up to the equivalences; `restrict` natural in the target.

holds_on Terms: all fields are the priced Terms. Congruence fields
are what make the setoid form work without function
extensionality; they are discharged pointwise in the instances.
Does NOT establish: a left adjoint functor on all objects,
naturality in the source, category laws for `TargetHom` beyond
their action on data, or existence for any particular source. -/
structure UniversalExtension where
  /-- Bundled structured carriers (carrier + structure). -/
  Target : Type 1
  /-- Base data into a target: lawful maps from the base object
  into the forgotten target, in instance form. -/
  BaseData : Target → Type
  /-- Upper data into a target: lawful maps from the completed
  object into the target. -/
  UpperData : Target → Type
  /-- Equivalence of base data (pointwise in the instances). -/
  BaseEq : ∀ Y : Target, BaseData Y → BaseData Y → Prop
  /-- Equivalence of upper data (pointwise in the instances). -/
  UpperEq : ∀ Y : Target, UpperData Y → UpperData Y → Prop
  baseEq_refl : ∀ (Y : Target) (d : BaseData Y), BaseEq Y d d
  baseEq_symm : ∀ (Y : Target) {d d' : BaseData Y},
    BaseEq Y d d' → BaseEq Y d' d
  baseEq_trans : ∀ (Y : Target) {d d' d'' : BaseData Y},
    BaseEq Y d d' → BaseEq Y d' d'' → BaseEq Y d d''
  upperEq_refl : ∀ (Y : Target) (u : UpperData Y), UpperEq Y u u
  upperEq_symm : ∀ (Y : Target) {u u' : UpperData Y},
    UpperEq Y u u' → UpperEq Y u' u
  upperEq_trans : ∀ (Y : Target) {u u' u'' : UpperData Y},
    UpperEq Y u u' → UpperEq Y u' u'' → UpperEq Y u u''
  /-- Lawful morphisms between structured targets. -/
  TargetHom : Target → Target → Type
  homId : ∀ Y : Target, TargetHom Y Y
  /-- `homComp s t` is `s` after `t`. -/
  homComp : ∀ {Y Z W : Target},
    TargetHom Z W → TargetHom Y Z → TargetHom Y W
  /-- Push base data forward along a lawful target morphism
  (postcomposition, in instance form). -/
  pushBase : ∀ {Y Z : Target}, TargetHom Y Z → BaseData Y → BaseData Z
  /-- Push upper data forward along a lawful target morphism. -/
  pushUpper : ∀ {Y Z : Target},
    TargetHom Y Z → UpperData Y → UpperData Z
  /-- Forget: upper data to base data (precomposition with the
  unit / forgetting upper structure, in instance form). -/
  restrict : ∀ Y : Target, UpperData Y → BaseData Y
  /-- Free direction: base data to upper data. -/
  extend : ∀ Y : Target, BaseData Y → UpperData Y
  restrict_congr : ∀ (Y : Target) {u u' : UpperData Y},
    UpperEq Y u u' → BaseEq Y (restrict Y u) (restrict Y u')
  extend_congr : ∀ (Y : Target) {d d' : BaseData Y},
    BaseEq Y d d' → UpperEq Y (extend Y d) (extend Y d')
  pushBase_congr : ∀ {Y Z : Target} (t : TargetHom Y Z)
    {d d' : BaseData Y},
    BaseEq Y d d' → BaseEq Z (pushBase t d) (pushBase t d')
  pushUpper_congr : ∀ {Y Z : Target} (t : TargetHom Y Z)
    {u u' : UpperData Y},
    UpperEq Y u u' → UpperEq Z (pushUpper t u) (pushUpper t u')
  /-- `restrict ∘ extend = id` up to `BaseEq`: extending then
  forgetting recovers the base datum. -/
  restrict_extend : ∀ (Y : Target) (d : BaseData Y),
    BaseEq Y (restrict Y (extend Y d)) d
  /-- `extend ∘ restrict = id` up to `UpperEq`: an upper datum is
  the extension of its restriction (uniqueness). -/
  extend_restrict : ∀ (Y : Target) (u : UpperData Y),
    UpperEq Y (extend Y (restrict Y u)) u
  /-- `restrict` is natural in the target: forgetting after
  pushing forward is pushing forward after forgetting. -/
  restrict_natural : ∀ {Y Z : Target} (t : TargetHom Y Z)
    (u : UpperData Y),
    BaseEq Z (restrict Z (pushUpper t u))
      (pushBase t (restrict Y u))
  pushBase_id : ∀ (Y : Target) (d : BaseData Y),
    BaseEq Y (pushBase (homId Y) d) d
  pushBase_comp : ∀ {Y Z W : Target} (s : TargetHom Z W)
    (t : TargetHom Y Z) (d : BaseData Y),
    BaseEq W (pushBase (homComp s t) d) (pushBase s (pushBase t d))
  pushUpper_id : ∀ (Y : Target) (u : UpperData Y),
    UpperEq Y (pushUpper (homId Y) u) u
  pushUpper_comp : ∀ {Y Z W : Target} (s : TargetHom Z W)
    (t : TargetHom Y Z) (u : UpperData Y),
    UpperEq W (pushUpper (homComp s t) u)
      (pushUpper s (pushUpper t u))

/-- Completion is the universal extension: an `Extension` equipped
with the relativized universal property. The alias exists so the
three moves — `Refinement`, `Extension`, `Completion` — have
parallel names; all content is in `UniversalExtension`. -/
abbrev Completion : Type 2 :=
  UniversalExtension

namespace UniversalExtension

variable (E : UniversalExtension)

/-- `restrict` is injective up to the equivalences: upper data with
equivalent restrictions are equivalent. This is uniqueness of
extension, stated for two upper data at once.

holds_on Terms: the `UniversalExtension` fields
(`extend_restrict`, `extend_congr`).
Does NOT establish: injectivity on the nose (data may differ by
proof/witness components the equivalence ignores). -/
theorem restrict_injective_up_to_eq (Y : E.Target)
    {u u' : E.UpperData Y}
    (h : E.BaseEq Y (E.restrict Y u) (E.restrict Y u')) :
    E.UpperEq Y u u' :=
  E.upperEq_trans Y (E.upperEq_symm Y (E.extend_restrict Y u))
    (E.upperEq_trans Y (E.extend_congr Y h) (E.extend_restrict Y u'))

/-- `extend` is injective up to the equivalences: extensions that
agree determine equivalent base data (apply `restrict`).

holds_on Terms: the fields (`restrict_extend`, `restrict_congr`). -/
theorem extend_injective_up_to_eq (Y : E.Target)
    {d d' : E.BaseData Y}
    (h : E.UpperEq Y (E.extend Y d) (E.extend Y d')) :
    E.BaseEq Y d d' :=
  E.baseEq_trans Y (E.baseEq_symm Y (E.restrict_extend Y d))
    (E.baseEq_trans Y (E.restrict_congr Y h) (E.restrict_extend Y d'))

/-- Uniqueness of extension up to `UpperEq`: any upper datum whose
restriction is the given base datum is equivalent to `extend` of
it. This is the uniqueness half of the universal property, derived
from the two inverse laws.

holds_on Terms: the fields.
Does NOT establish: uniqueness on the nose, or existence of an
upper datum with a prescribed restriction beyond `extend` itself. -/
theorem extend_unique (Y : E.Target) (d : E.BaseData Y)
    (u : E.UpperData Y)
    (h : E.BaseEq Y (E.restrict Y u) d) :
    E.UpperEq Y u (E.extend Y d) :=
  E.restrict_injective_up_to_eq Y
    (E.baseEq_trans Y h (E.baseEq_symm Y (E.restrict_extend Y d)))

/-- Naturality of `extend` (composition preservation in the
target): extending pushed-forward base data is pushing forward the
extension. Derived from naturality of `restrict` plus the inverse
laws, via `restrict_injective_up_to_eq` — the standard adjunction
argument, in setoid form.

holds_on Terms: the fields, in particular `restrict_natural`.
Does NOT establish: naturality in the source (there is no varying
source in this interface). -/
theorem extend_natural {Y Z : E.Target} (t : E.TargetHom Y Z)
    (d : E.BaseData Y) :
    E.UpperEq Z (E.extend Z (E.pushBase t d))
      (E.pushUpper t (E.extend Y d)) := by
  apply E.restrict_injective_up_to_eq
  exact E.baseEq_trans Z (E.restrict_extend Z _)
    (E.baseEq_symm Z
      (E.baseEq_trans Z (E.restrict_natural t _)
        (E.pushBase_congr t (E.restrict_extend Y d))))

/-- Identity preservation for `extend`: extending data pushed
along the identity lawful morphism changes nothing up to
`UpperEq`.

holds_on Terms: the fields (`pushBase_id`, `extend_congr`). -/
theorem extend_id (Y : E.Target) (d : E.BaseData Y) :
    E.UpperEq Y (E.extend Y (E.pushBase (E.homId Y) d))
      (E.extend Y d) :=
  E.extend_congr Y (E.pushBase_id Y d)

/-- Composition preservation for `extend`: extending data pushed
along a composite lawful morphism is pushing the extension forward
along the factors in turn, up to `UpperEq`.

holds_on Terms: the fields (`pushBase_comp`, `extend_natural`,
`pushUpper_congr`).
Does NOT establish: associativity of `homComp` itself (only its
action on extended data, which is all this interface prices). -/
theorem extend_comp {Y Z W : E.Target} (s : E.TargetHom Z W)
    (t : E.TargetHom Y Z) (d : E.BaseData Y) :
    E.UpperEq W (E.extend W (E.pushBase (E.homComp s t) d))
      (E.pushUpper s (E.pushUpper t (E.extend Y d))) :=
  E.upperEq_trans W (E.extend_congr W (E.pushBase_comp s t d))
    (E.upperEq_trans W (E.extend_natural s (E.pushBase t d))
      (E.pushUpper_congr s (E.extend_natural t d)))

/-- Every base datum is, up to `BaseEq`, a restriction: `restrict`
is surjective up to the equivalence, with `extend` as section.
Together with `restrict_injective_up_to_eq` this is the bijection
`Hom_U(LX, Y) ≅ Hom_B(X, FY)` in setoid form.

holds_on Terms: the fields (`restrict_extend`). -/
theorem restrict_surjective_up_to_eq (Y : E.Target)
    (d : E.BaseData Y) :
    ∃ u : E.UpperData Y, E.BaseEq Y (E.restrict Y u) d :=
  ⟨E.extend Y d, E.restrict_extend Y d⟩

end UniversalExtension

end AlephMonster.UniversalLift
