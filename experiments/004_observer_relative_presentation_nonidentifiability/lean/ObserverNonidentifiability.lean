/-
Experiment 004 — Observer-relative presentation non-identifiability: formal layer.

GLM recovery assignment B. This file GENUINELY IMPORTS the existing Aleph
owners and composes them; only the `ImageFactorBridge` block is fenced (its
`FiberDescent` import chain is outside the assembled closure; see the change
log). It compiles against an assembled closure of the repository's pinned
toolchain (`leanprover/lean4:v4.33.0`, plain `lean`, `LEAN_PATH` at the
assembled root — the repository's recorded standalone-build practice).

Imported owners (dependency closure assembled and compiled locally):

  Aleph.«0.0.0.0.2.Reports»             Report/Demand/Occasion/pi/keepCase
  Aleph.«0.0.0.0.3.Obstruction»         O/Factors/Cert/ReportKernel/RealizedReportFiber/
                                        realized_fiber_decode_iff/O_blocks_factors/
                                        demand_descends_to_realized_fibers/
                                        empty_source_no_pair/empty_source_no_factors
  Aleph.«0.0.0.0.4.Refinement»          Joint/joint_eq_iff/joint_adequate/adequate_preserves
  Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»
                                        C2/C5/C7/C10 residue: M0/M1, transcript,
                                        reverseAnswer, Residual/Identifiable/
                                        identifiable_iff, coupled boundary, one-bit
                                        receipts, three-value pigeonhole
  Aleph.«1.2.0.0.34.MirrorNonIdentification»
                                        two-model completion criterion pattern
  Aleph.«1.2.0.0.41.ReportDescent»      Answers/answers_iff_joint_descent/memory_separates
                                        (Fin n carriers)
  Aleph.«1.2.0.0.46.SummarySufficiency» summaryClosed_iter/Hadamard erasure counterexample
  Aleph.«0.2.4.9.0.InstitutionRecovery» side_recovery_iff (multi-observer refinement)

New work: namespaced `Orpni001.Bridge` (composition bridges) and
`Orpni001.Fenced` (the ImageFactorBridge block, restated against imported
obstruction pieces because that owner's chain is not in the closure), plus an
embedded `#print axioms` audit. Every carrier is an explicit parameter of the
declaration that uses it; no privileged observer, universal representation, or
external container is introduced, and nothing here claims anything about any
application's implementation.
-/

import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.0.0.0.4.Refinement»
import Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»
import Aleph.«1.2.0.0.34.MirrorNonIdentification»
import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.2.0.0.46.SummarySufficiency»
import Aleph.«0.2.4.9.0.InstitutionRecovery»

/-! ## Bridge: composition over the imported obstruction core -/

namespace Orpni001.Bridge

open Aleph.Report Aleph.Obstruction Aleph.Refinement

/-- BRIDGE (kernel-inclusion form of the central factorization theorem).
`ker q ⊆ ker f` is exactly factorization through the realized image of `q`.
Composition of the imported `Aleph.Obstruction.realized_fiber_decode_iff`. -/
theorem kernel_subset_iff_realized_decode {X : Type u} {R : Type v} {Q : Type w}
    (q : Report X R) (f : Demand X Q) :
    (∀ x y, q x = q y → f x = f y) ↔
    (∃ decode : RealizedReportFiber q → Q,
      ∀ x, decode (Quotient.mk (ReportKernel q) x) = f x) :=
  (realized_fiber_decode_iff q f).symm

/-- BRIDGE (multi-observer, joint refinement). A protected demand factors
through the joint of two admitted reports iff it is constant on the fibers of
each. Composition of the imported `realized_fiber_decode_iff` with
`Aleph.Refinement.joint_eq_iff` (`Quotient.lift` over the joint kernel;
choice-free). -/
theorem demand_factors_joint_iff {X : Type u} {R : Type v} {S : Type z} {Q : Type w}
    (q₁ : Report X R) (q₂ : Report X S) (f : Demand X Q) :
    (∀ x y, q₁ x = q₁ y → q₂ x = q₂ y → f x = f y) ↔
      (∃ decode : RealizedReportFiber (Joint q₁ q₂) → Q,
        ∀ x, decode (Quotient.mk (ReportKernel (Joint q₁ q₂)) x) = f x) := by
  constructor
  · intro h
    refine ⟨Quotient.lift f ?_, fun x => rfl⟩
    intro x y hxy
    exact h x y (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)
  · rintro ⟨decode, hd⟩ x y h₁ h₂
    have hjoint : Joint q₁ q₂ x = Joint q₁ q₂ y := Prod.ext h₁ h₂
    calc
      f x = decode (Quotient.mk (ReportKernel (Joint q₁ q₂)) x) := (hd x).symm
      _ = decode (Quotient.mk (ReportKernel (Joint q₁ q₂)) y) :=
        congrArg decode (Quotient.sound hjoint)
      _ = f y := hd y

/-- A generic actor keeping a memory `m` beside the report answers the readout.
Generalization of the imported `OmegaCodex.Reasoning.ReportDescent.Answers`
(whose owner proves the biconditional constructively on `Fin n` carriers); the
statement here is the choice-free direction at arbitrary carriers. -/
def Answers {X : Type u} {R : Type v} {M : Type z} {Q : Type w}
    (q : Report X R) (m : X → M) (a : Demand X Q) : Prop :=
  ∃ g : R → M → Q, ∀ x, a x = g (q x) (m x)

/-- Choice-free direction of the imported
`OmegaCodex.Reasoning.ReportDescent.answers_iff_joint_descent`, generalized:
an answering actor forces the demand to be constant on the fibers of the
joint report `(q, m)`. -/
theorem answers_require_joint_fiber_constancy
    {X : Type u} {R : Type v} {M : Type z} {Q : Type w}
    (q : Report X R) (m : X → M) (a : Demand X Q)
    (h : Answers q m a) :
    ∀ x y, q x = q y → m x = m y → a x = a y := by
  intro x y hq hm
  obtain ⟨g, hg⟩ := h
  rw [hg x, hg y, hq, hm]

/-- BRIDGE (memory-assisted reconstruction). An actor with per-case memory `m`
reconstructing the demand from the admitted report forces the demand to
descend through the joint `(q, m)`: reconstruction by admitted operations is
joint refinement with the operations' records. Choice-free composition of
`answers_require_joint_fiber_constancy` with the imported
`Aleph.Refinement.joint_eq_iff`. -/
theorem memory_reconstruction_requires_joint_descent
    {X : Type u} {R : Type v} {M : Type z} {Q : Type w}
    (q : Report X R) (m : X → M) (f : Demand X Q)
    (h : Answers q m f) :
    ∀ x y, Joint q m x = Joint q m y → f x = f y := by
  intro x y hjoint
  exact answers_require_joint_fiber_constancy q m f h x y
    (congrArg Prod.fst hjoint) (congrArg Prod.snd hjoint)

/-- BRIDGE (two-model completion criterion, MirrorNonIdentification pattern).
Necessity half: for a two-model task whose answers differ, any decoder of the
augmented report forces the augmentation to separate the models. Recovered
from the `decoding_requires_fiber_constancy` pattern of the imported
`Aleph.«1.2.0.0.34.MirrorNonIdentification»`. No decidability needed. -/
theorem two_model_decoding_requires_separation {X : Type u} {Y : Type v} {Z : Type w}
    (a b : X) (answer : X → Y) (extra : X → Z)
    (task : answer a ≠ answer b)
    (h : ∃ f : Z → Y, ∀ x ∈ [a, b], f (extra x) = answer x) :
    extra a ≠ extra b := by
  intro heq
  obtain ⟨f, hf⟩ := h
  exact task ((hf a (by simp)).symm.trans ((congrArg f heq).trans (hf b (by simp))))

/-- BRIDGE (two-model completion criterion, sufficiency half). A separating
augmentation yields a decoder on the two-model pair, via a decidable test on
the augmentation value. Recovered from the `decoder` /
`decodes_iff_fiber_constant` pattern of the imported
`Aleph.«1.2.0.0.34.MirrorNonIdentification»`. -/
theorem two_model_decoding_of_separation {X : Type u} {Y : Type v} {Z : Type w}
    [DecidableEq Z] (a b : X) (answer : X → Y) (extra : X → Z)
    (hsep : extra a ≠ extra b) :
    ∃ f : Z → Y, ∀ x ∈ [a, b], f (extra x) = answer x :=
  ⟨fun z => if z = extra a then answer a else answer b,
   by
     intro x hx
     simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
     rcases hx with rfl | rfl
     · exact if_pos rfl
     · exact if_neg (Ne.symm hsep)⟩

/-- BRIDGE (witnessed obstruction ⇒ joint correction). After a witnessed
obstruction `O q f`, the joint report `Joint q f` both factors the demand and
separates the witnessed pair: correction following a witnessed obstruction.
Composition of the imported `Aleph.Refinement.joint_adequate` with
`adequate_preserves`; packaged for experiment 005 item 5. -/
theorem correction_after_obstruction {X : Type u} {R : Type v} {Q : Type w}
    (q : Report X R) (f : Demand X Q) {a b : X} (h : O q f a b) :
    (∃ d : R × Q → Q, ∀ x, d (Joint q f x) = f x)
      ∧ Joint q f a ≠ Joint q f b := by
  have hf := joint_adequate q f
  refine ⟨hf.2, ?_⟩
  intro heq
  exact h.2 (congrArg Prod.snd heq)

/-- BRIDGE (scoping demonstration). Non-identifiability needs no carrier
terms: for every carrier, every report and every demand, a single witnessed
`O` pair blocks total reconstruction. Universal form of the imported
`Aleph.Obstruction.O_blocks_factors`; the carrier is an explicit parameter
and carries no decidability, finiteness or authority. -/
theorem no_decoder_needs_no_carrier_terms
    (X R Q : Type) (q : Report X R) (f : Demand X Q) :
    (∃ a b, q a = q b ∧ f a ≠ f b) → ¬ Factors q f :=
  fun ⟨_, _, hq, hf⟩ => O_blocks_factors q f ⟨hq, hf⟩

/-- BRIDGE (erased distinction stays erased). If a presentation `s` is closed
under the step, whatever it erases stays erased for every future readout that
factors through it: no downstream function of `s` can recover a distinction
that `s` already identified, at any horizon. Composition of the imported
`OmegaCodex.Reasoning.SummarySufficiency.summaryClosed_iter` with congruence. -/
theorem erased_stays_erased {X S V : Type} (s : X → S) (step : X → X)
    (hclosed : ∀ x y, s x = s y → s (step x) = s (step y))
    (r : S → V) (x y : X) (hsame : s x = s y) (k : Nat) :
    r (s (OmegaCodex.Reasoning.SummarySufficiency.iterStep step k x))
      = r (s (OmegaCodex.Reasoning.SummarySufficiency.iterStep step k y)) :=
  congrArg r (OmegaCodex.Reasoning.SummarySufficiency.summaryClosed_iter s step hclosed
    k x y hsame)

end Orpni001.Bridge

/-! ## Fenced block: the ImageFactorBridge residue

Owner: `Aleph.«0.2.1.3.2.ImageFactorBridge»`. That owner's import chain
reaches `0.2.3.1.3.FiberDescent` → `0.2.3.1.0.QuotientDescent` →
`1.2.0.0.8.ObsDescent` → the `0.0.2.3.x` primitive-difference family, which is
outside the assembled closure for this slice, so the block is RESTATEd here
against the imported obstruction pieces (`Aleph.Obstruction` supplies
`ReportKernel`, `RealizedReportFiber`, `realized_fiber_decode_iff`,
`O_blocks_factors`, `demand_descends_to_realized_fibers`,
`empty_source_no_pair`, `empty_source_no_factors`, `emptyReport`,
`emptyAnswer`). Wiring this owner into the closure remains open follow-up
work. -/

namespace Orpni001.Fenced

open Aleph.Report Aleph.Obstruction

/-- Realized values of `pi` inside the report codomain.
Owner: `Aleph.ImageFactor.SubtypeImage`. -/
abbrev SubtypeImage {X : Type u} {R : Type v} (pi : X → R) :=
  { r : R // ∃ x : X, pi x = r }

/-- A subtype decoder forces fiber constancy. No choice.
Owner: `Aleph.ImageFactor.fiber_constant_of_subtype_decoder`. -/
theorem fiber_constant_of_subtype_decoder {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} (d : SubtypeImage pi → Q)
    (hd : ∀ a, d ⟨pi a, ⟨a, rfl⟩⟩ = need a) :
    ∀ a b, pi a = pi b → need a = need b := by
  intro a b hab
  have hpt : (⟨pi a, ⟨a, rfl⟩⟩ : SubtypeImage pi) = ⟨pi b, ⟨b, rfl⟩⟩ :=
    Subtype.ext hab
  exact (hd a).symm.trans ((congrArg d hpt).trans (hd b))

/-- Subtype decoder iff fiber constancy (the reverse uses `Classical.choice`,
as in the owner). Owner:
`Aleph.ImageFactor.subtype_decoder_iff_fiber_constant`. -/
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

/-- An `O` pair blocks a subtype decoder. Owner:
`Aleph.ImageFactor.O_blocks_subtype_decoder`. -/
theorem O_blocks_subtype_decoder {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} {a b : X} (h : O pi need a b) :
    ¬ ∃ d : SubtypeImage pi → Q, ∀ x, d ⟨pi x, ⟨x, rfl⟩⟩ = need x := by
  intro ⟨d, hd⟩
  exact h.2 (fiber_constant_of_subtype_decoder d hd a b h.1)

/-- Empty source, two encodings, both true: no `O` pair exists, total
reconstruction is impossible, yet reconstruction over the realized image and
over the subtype image both exist. Realized-image reconstruction is NOT total
reconstruction, and neither is identity. Owner:
`Aleph.ImageFactor.empty_source_two_encodings`, composed here from the
imported `Aleph.Obstruction` pieces. -/
theorem empty_source_two_encodings :
    ¬ (∃ a b, Aleph.Obstruction.O Aleph.Obstruction.emptyReport
        Aleph.Obstruction.emptyAnswer a b) ∧
    ¬ (Aleph.Obstruction.Factors Aleph.Obstruction.emptyReport
        Aleph.Obstruction.emptyAnswer) ∧
    (∃ decode : RealizedReportFiber Aleph.Obstruction.emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, decode (Quotient.mk (ReportKernel Aleph.Obstruction.emptyReport) a)
        = Aleph.Obstruction.emptyAnswer a) ∧
    (∃ d : SubtypeImage Aleph.Obstruction.emptyReport → Aleph.EmptyCarrier.Presentation,
      ∀ a, d ⟨Aleph.Obstruction.emptyReport a, ⟨a, rfl⟩⟩ = Aleph.Obstruction.emptyAnswer a) ∧
    ¬ Nonempty (Unit → Aleph.EmptyCarrier.Presentation) ∧
    ¬ Nonempty (SubtypeImage Aleph.Obstruction.emptyReport) := by
  have hpair := Aleph.Obstruction.empty_source_no_pair
  have hfac := Aleph.Obstruction.empty_source_no_factors
  refine ⟨hpair, hfac, ?_, ?_, ?_, ?_⟩
  · exact Aleph.Obstruction.demand_descends_to_realized_fibers
      Aleph.Obstruction.emptyReport Aleph.Obstruction.emptyAnswer
      (fun a => Empty.elim a)
  · exact ⟨fun r => False.elim (Exists.elim r.2 (fun x _ => Empty.elim x)),
      fun a => Empty.elim a⟩
  · rintro ⟨f⟩
    exact Empty.elim (f ())
  · rintro ⟨r⟩
    exact Exists.elim r.2 (fun x _ => Empty.elim x)

end Orpni001.Fenced

/-! ## Finite executable witnesses -/

namespace Orpni001.Witness

open Aleph.Discovery.ObserverRelativeNonidentifiability
  OmegaCodex.Reasoning.SummarySufficiency

/- Witness: the two sampled presentations differ (the reported distinction)
in both models. -/
#eval (transcript M0 : ForwardValue × ForwardValue)
#eval (transcript M1 : ForwardValue × ForwardValue)

/- Witness: the models agree on the transcript and disagree on the reverse
query — the two-line countermodel of the source note. -/
#eval decide (transcript M0 = transcript M1)
#eval decide (reverseAnswer M0 ≠ reverseAnswer M1)
#eval decide (reverseChanges M1)
#eval decide (¬ reverseChanges M0)

/- Witness: the magnitude summary identifies the two inputs, the downstream
energies separate them. -/
#eval decide (magSummary ((1, 0), (1, 0)) = magSummary ((1, 0), (-1, 0)))
#eval decide (firstSectorEnergy (h2Step ((1, 0), (1, 0))) = 4)
#eval decide (firstSectorEnergy (h2Step ((1, 0), (-1, 0))) = 0)

end Orpni001.Witness

#print axioms Orpni001.Bridge.kernel_subset_iff_realized_decode
#print axioms Orpni001.Bridge.demand_factors_joint_iff
#print axioms Orpni001.Bridge.memory_reconstruction_requires_joint_descent
#print axioms Orpni001.Bridge.two_model_decoding_requires_separation
#print axioms Orpni001.Bridge.two_model_decoding_of_separation
#print axioms Orpni001.Bridge.correction_after_obstruction
#print axioms Orpni001.Bridge.no_decoder_needs_no_carrier_terms
#print axioms Orpni001.Bridge.erased_stays_erased
#print axioms Orpni001.Fenced.fiber_constant_of_subtype_decoder
#print axioms Orpni001.Fenced.subtype_decoder_iff_fiber_constant
#print axioms Orpni001.Fenced.O_blocks_subtype_decoder
#print axioms Orpni001.Fenced.empty_source_two_encodings