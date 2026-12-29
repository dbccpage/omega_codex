import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Image-factor bridge

AuthorityEffect: None.

Three carriers stay distinct:

* `RealizedReportFiber pi` is the quotient of the source by `pi a = pi b`.
* `SubtypeImage pi` is the subtype of realized values inside the report codomain.
* `Factors pi need` asks for a total map on that whole codomain.

The `ObsQuotient` specialization lemmas (`class_constant_kernel_is_fiber`,
`factors_iff_class_constant_kernel_iff_realized`,
`kernel_quotient_decoder_not_ambient_total`) have been moved to
`0.2.3.1.0.QuotientDescent` so this module depends only on
`0.0.0.0.4.FiberObstruction`.
-/

set_option autoImplicit false

namespace Aleph.ImageFactor

open Aleph.Obstruction

universe u v w

/-- Realized values of `pi` inside the report codomain. -/
abbrev SubtypeImage {X : Type u} {R : Type v} (pi : X → R) :=
  { r : R // ∃ x : X, pi x = r }

/-- A subtype decoder forces fiber constancy. No section and no choice.
`GenesisAtlas.Ch02.factors_implies_fiber_constant` is this direction on
`ReportImage`. That file is not imported. -/
theorem fiber_constant_of_subtype_decoder {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} (d : SubtypeImage pi → Q)
    (hd : ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a) :
    ∀ a b, pi a = pi b → need a = need b := by
  intro a b hab
  have hpt : (⟨pi a, ⟨a, rfl⟩⟩ : SubtypeImage pi) = ⟨pi b, ⟨b, rfl⟩⟩ :=
    Subtype.ext hab
  exact (hd a).symm.trans ((congrArg d hpt).trans (hd b))

/-- Choice-free converse once a section of the subtype is supplied.
This is the shape of the section-taking `decoder_exists_iff_fiber_constant`
in `fm/lean/Math/WitnessedDifference/ComponentReports.lean`.
`GenesisAtlas.Ch02.finite_fiber_constant_factors` builds one section on
`Fin n` by `findRepPair`; that search is not this lemma. -/
theorem subtype_decoder_of_section {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} (sec : SubtypeImage pi → X)
    (hsec : ∀ r, pi (sec r) = r.1)
    (h : ∀ a b, pi a = pi b → need a = need b) :
    ∃ d : SubtypeImage pi → Q, ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a :=
  ⟨fun r => need (sec r), fun a =>
    h (sec ⟨pi a, ⟨a, rfl⟩⟩) a (hsec ⟨pi a, ⟨a, rfl⟩⟩)⟩

/-- Subtype decoder iff fiber constancy.
The forward half uses no choice. The reverse picks a preimage with
`Classical.choose`. This is not the section-taking biconditional, and it is
not a total decoder on the report codomain. -/
theorem subtype_decoder_iff_fiber_constant {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    (∃ d : SubtypeImage pi → Q, ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a) ↔
      (∀ a b, pi a = pi b → need a = need b) := by
  constructor
  · rintro ⟨d, hd⟩
    exact fiber_constant_of_subtype_decoder d hd
  · intro h
    refine ⟨fun r => need (Classical.choose r.2), ?_⟩
    intro a
    exact h (Classical.choose (⟨a, rfl⟩ : ∃ x, pi x = pi a)) a
      (Classical.choose_spec (⟨a, rfl⟩ : ∃ x, pi x = pi a))

/-- A subtype decoder yields a realized-fiber decoder. No choice:
fiber constancy, then `Quotient.lift`. -/
theorem realized_decode_of_subtype_decoder {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q}
    (h : ∃ d : SubtypeImage pi → Q, ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a) :
    ∃ decode : RealizedReportFiber pi → Q,
      ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a := by
  obtain ⟨d, hd⟩ := h
  exact (realized_fiber_decode_iff pi need).mpr
    (fiber_constant_of_subtype_decoder d hd)

/-- A realized-fiber decoder yields a subtype decoder.
This direction uses `Classical.choose` through
`subtype_decoder_iff_fiber_constant`. The two decoders are not the same
function: one has domain `RealizedReportFiber pi`, the other `SubtypeImage pi`. -/
theorem subtype_decoder_of_realized_decode {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q}
    (h : ∃ decode : RealizedReportFiber pi → Q,
      ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a) :
    ∃ d : SubtypeImage pi → Q, ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a :=
  (subtype_decoder_iff_fiber_constant pi need).mpr
    ((realized_fiber_decode_iff pi need).mp h)

/-- Existence of a subtype decoder is equivalent to existence of a
realized-fiber decoder. The subtype-from-quotient direction uses
`Classical.choose`. -/
theorem subtype_decoder_iff_realized_decode {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    (∃ d : SubtypeImage pi → Q, ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a) ↔
      (∃ decode : RealizedReportFiber pi → Q,
        ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a) :=
  ⟨fun h => realized_decode_of_subtype_decoder h,
   fun h => subtype_decoder_of_realized_decode h⟩

/-- Two subtype decoders of the same demand agree on the subtype. -/
theorem subtype_decoder_unique {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} {d e : SubtypeImage pi → Q}
    (hd : ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a)
    (he : ∀ a, e ⟨pi a, ⟨a, rfl⟩⟩ = need a)
    (r : SubtypeImage pi) : d r = e r := by
  obtain ⟨x, hx⟩ := r.2
  have hr : r = ⟨pi x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [hr, hd, he]

/-- Two realized-fiber decoders of the same demand agree on the quotient. -/
theorem realized_fiber_decoder_unique {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} {d e : RealizedReportFiber pi → Q}
    (hd : ∀ a, d (Quotient.mk (ReportKernel pi) a) = need a)
    (he : ∀ a, e (Quotient.mk (ReportKernel pi) a) = need a) : d = e :=
  funext fun q => Quotient.inductionOn q fun a => (hd a).trans (he a).symm

/-- The converse of `Aleph.Discovery.FiberDescent.fiberConstant_of_factors` is false.
`emptyReport` lands in `Unit`. Fiber constancy holds and no `Unit → Empty`
decoder exists. -/
theorem factor_implies_constant_not_converse :
    (∀ a b, emptyReport a = emptyReport b → emptyAnswer a = emptyAnswer b) ∧
      ¬ Factors emptyReport emptyAnswer :=
  ⟨fun a => a.elim, empty_source_no_factors⟩

/-- An `O` pair blocks the realized-fiber decoder. -/
theorem O_blocks_realized_decode {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} {a b : X} (h : O pi need a b) :
    ¬ ∃ decode : RealizedReportFiber pi → Q,
      ∀ x, decode (Quotient.mk (ReportKernel pi) x) = need x := by
  intro hex
  exact h.2 ((realized_fiber_decode_iff pi need).mp hex a b h.1)

/-- An `O` pair blocks a subtype decoder. No choice. -/
theorem O_blocks_subtype_decoder {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} {a b : X} (h : O pi need a b) :
    ¬ ∃ d : SubtypeImage pi → Q, ∀ x, d ⟨pi x, ⟨x, rfl⟩⟩ = need x := by
  intro ⟨d, hd⟩
  exact h.2 (fiber_constant_of_subtype_decoder d hd a b h.1)

/-- No `O` pair at `emptyReport` / `emptyAnswer`, and still no total decoder.
`no_obstruction_iff_fiberConstant` equates absence of every `O` pair with
fiber constancy. It does not state `Factors`. -/
theorem absence_of_O_is_not_total_decoder :
    (¬ ∃ a b, O emptyReport emptyAnswer a b) ∧ ¬ Factors emptyReport emptyAnswer :=
  ⟨empty_source_no_pair, empty_source_no_factors⟩

/-- Empty source, two encodings, both true, choice-free.
The subtype image and the realized-fiber quotient admit a decoder into
`Empty`. The ambient report codomain is `Unit`, and no map `Unit → Empty`
exists. The subtype image is empty, so it is not that `Unit`. -/
theorem empty_source_two_encodings :
    (¬ ∃ a b, O emptyReport emptyAnswer a b) ∧
    ¬ Factors emptyReport emptyAnswer ∧
    (∃ decode : RealizedReportFiber emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, decode (Quotient.mk (ReportKernel emptyReport) a) = emptyAnswer a) ∧
    (∃ d : SubtypeImage emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, d ⟨emptyReport a, ⟨a, rfl⟩⟩ = emptyAnswer a) ∧
    ¬ Nonempty (Unit → Aleph.EmptyCarrier.Presentation) ∧
    ¬ Nonempty (SubtypeImage emptyReport) := by
  refine ⟨empty_source_no_pair, empty_source_no_factors, ?_, ?_, ?_, ?_⟩
  · exact demand_descends_to_realized_fibers emptyReport emptyAnswer (fun a => a.elim)
  · exact ⟨fun r => False.elim (Exists.elim r.2 (fun x _ => nomatch x)),
      fun a => nomatch a⟩
  · rintro ⟨f⟩
    exact nomatch (f ())
  · rintro ⟨r⟩
    exact Exists.elim r.2 (fun x _ => nomatch x)

/-- Any two maps out of the empty subtype image agree, including into `Empty`. -/
theorem empty_image_decoder_unique
    (d e : SubtypeImage emptyReport → Aleph.EmptyCarrier.Presentation) : d = e :=
  funext fun r => Exists.elim r.2 (fun x _ => nomatch x)

#print axioms fiber_constant_of_subtype_decoder
#print axioms subtype_decoder_of_section
#print axioms subtype_decoder_iff_fiber_constant
#print axioms realized_decode_of_subtype_decoder
#print axioms subtype_decoder_of_realized_decode
#print axioms subtype_decoder_iff_realized_decode
#print axioms factor_implies_constant_not_converse
#print axioms empty_source_two_encodings

end Aleph.ImageFactor

/-! ## Public theorem axiom census -/

#print axioms Aleph.ImageFactor.O_blocks_realized_decode
#print axioms Aleph.ImageFactor.O_blocks_subtype_decoder
#print axioms Aleph.ImageFactor.absence_of_O_is_not_total_decoder
#print axioms Aleph.ImageFactor.empty_image_decoder_unique
#print axioms Aleph.ImageFactor.realized_fiber_decoder_unique
#print axioms Aleph.ImageFactor.subtype_decoder_unique
