import Aleph.«0.2.3.1.3.FiberDescent»
import Aleph.«0.2.1.3.1.FiberWidth»
import Aleph.«0.2.1.3.2.ImageFactorBridge»
import Aleph.«0.3.0.2.0.WitnessExtraction»

/-!
# Fiber descent classifier (paper 110, Wave 1)

AuthorityEffect: None. GenesisEffect: None.

This module extends the existing owner `Aleph.Discovery.FiberDescent`
(`0.2.3.1.3.FiberDescent`); it is not a second fiber-descent framework.
It packages, in one kernel-inclusion vocabulary, relationships whose
proofs already live with their owners, and adds the three pieces no
owner stated:

1. `KernelLe r d` (`ker r ⊆ ker d`) is equivalent to realized-image
   decoding (`Aleph.Obstruction.realized_fiber_decode_iff`), to
   subtype-image decoding (`Aleph.ImageFactor`), and to
   `InstitutionalReasoning.Recoverable`; ambient total decoding
   (`Aleph.Obstruction.Factors`) is strictly stronger in general and
   its exact boundary is
   `Aleph.Discovery.FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report`.
   Realized decoding never needs a default value for unrealized marks;
   ambient decoding does exactly when a report value exists but no
   demand value does.
2. Computable finite witness extraction: `findObstruction` returns an
   actual pair from a listed carrier (sound, complete for listed
   pairs, and equivalent to the owner's Boolean `obstructionIn`
   checker), where `obstructionIn_sound` only gave existence.
   Extraction is list-relative: a `none` result on a non-covering list
   proves nothing about unlisted points (countermodel below).
3. The coarsest admissible refinement of a report `p` for a demand
   `d` — admissible meaning finer than `p` and sufficient for `d` —
   is the joint report `Aleph.Refinement.Joint p d`, and admissibility
   is equivalent to refining that joint report. This is minimality
   inside the refinement order over `p`, not absolute minimality over
   all reports, and the joint report adjoins the demand itself: it is
   an existence statement, not a discovery algorithm.

It also promotes the all-inner selected-composition converse
(paper 110 C09, previously only in the non-aggregate
`Discovery/ProjectionObstruction/AbsorbResidue` and in the
paper-local Bool example) into the owner namespace at general
`X, M`, with no section law, surjectivity, or inhabitedness assumed,
and records the single-inner countermodel (C10) in the paper's own
`T₂(a,b) = (a ⊕ b, b)` form. The CONDITIONAL ledger rows
C02/C03/C06/C12/C13/C14 are applied here by name, so they no longer
rest on read-but-unapplied text.

Terms: carrier, report, demand, transformation, and section are
supplied. No geometry, dynamics beyond the supplied transformation,
probability, or authority claim is made. This module does not
establish C15/C19–C21/C23/C26/C30/C31 (finite/executable fixtures),
C22 (indefinite geometry), or the OPEN rows C24/C32/C37/C38.
-/

namespace Aleph.Discovery.FiberDescent

open Aleph.Obstruction
open InstitutionalReasoning

universe u v w t

/-! ## 1. Kernel inclusion and the three decoders -/

/-- `KernelLe r d` is `ker r ⊆ ker d`: every pair the report
identifies, the demand also identifies. This is the owner's
`FiberConstant r d` and the owner's `Refines r d` under the
kernel-inclusion name; the three are definitionally equal. -/
def KernelLe {X : Type u} {R : Type v} {Q : Type w}
    (r : X → R) (d : X → Q) : Prop :=
  ∀ a b, r a = r b → d a = d b

theorem kernelLe_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (r : X → R) (d : X → Q) :
    KernelLe r d ↔ FiberConstant r d :=
  Iff.rfl

theorem kernelLe_iff_refines {X : Type u} {R : Type v} {Q : Type w}
    (r : X → R) (d : X → Q) :
    KernelLe r d ↔ Refines r d :=
  Iff.rfl

/-- Realized-image decoding is exactly kernel inclusion. No
inhabitedness hypothesis: the quotient contains only realized
reports, so no default demand value is needed. Owner:
`Aleph.Obstruction.realized_fiber_decode_iff` (110 C03, applied). -/
theorem kernelLe_iff_realized_decode {X : Type u} {R : Type v} {Q : Type w}
    (r : X → R) (d : X → Q) :
    KernelLe r d ↔
      ∃ decode : RealizedReportFiber r → Q,
        ∀ a, decode (Quotient.mk (ReportKernel r) a) = d a :=
  (realized_fiber_decode_iff r d).symm

/-- Subtype-image decoding is exactly kernel inclusion. Owner:
`Aleph.ImageFactor.subtype_decoder_iff_fiber_constant`; the
subtype-from-kernel direction there uses `Classical.choose` to pick
preimages, unlike the quotient decoder above. -/
theorem kernelLe_iff_subtype_decoder {X : Type u} {R : Type v} {Q : Type w}
    (r : X → R) (d : X → Q) :
    KernelLe r d ↔
      ∃ dec : Aleph.ImageFactor.SubtypeImage r → Q,
        ∀ a, dec ⟨r a, ⟨a, rfl⟩⟩ = d a :=
  (Aleph.ImageFactor.subtype_decoder_iff_fiber_constant r d).symm

/-- Institutional recoverability (decoder on the `Quot` image) is
exactly kernel inclusion. Owner:
`InstitutionalReasoning.recoverable_iff_fiber_constant`. -/
theorem kernelLe_iff_recoverable {X : Type u} {R : Type v} {Q : Type w}
    (r : X → R) (d : X → Q) :
    KernelLe r d ↔ Recoverable r d :=
  (recoverable_iff_fiber_constant r d).symm

/-- Ambient total decoding, exact boundary: a decoder on the whole
report type exists iff kernel inclusion holds and a demand value
exists whenever a report value exists. Owner:
`Aleph.Discovery.FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report`.
In particular `Nonempty Q` is sufficient but not necessary
(empty report type, empty demand type), and kernel inclusion alone
is not sufficient (empty source, unit report, empty demand:
`fiberConstant_not_factors_empty_demand`). -/
theorem ambient_factors_iff_kernelLe_and_nonempty
    {X : Type u} {R : Type v} {Q : Type w} (r : X → R) (d : X → Q) :
    Factors r d ↔ KernelLe r d ∧ (Nonempty R → Nonempty Q) :=
  (Aleph.Discovery.FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report
    r d).trans
    (and_congr (kernelLe_iff_recoverable r d).symm Iff.rfl)

/-- The classifier in one statement: realized, subtype, and
recoverable decoding are each equivalent to kernel inclusion;
ambient decoding is kernel inclusion plus the exact inhabitedness
boundary; and an obstruction pair exists iff kernel inclusion
fails (classical existence — for a listed finite carrier use
`findObstruction` below instead). -/
theorem descent_classifier {X : Type u} {R : Type v} {Q : Type w}
    (r : X → R) (d : X → Q) :
    (KernelLe r d ↔
      ∃ decode : RealizedReportFiber r → Q,
        ∀ a, decode (Quotient.mk (ReportKernel r) a) = d a)
    ∧ (KernelLe r d ↔
      ∃ dec : Aleph.ImageFactor.SubtypeImage r → Q,
        ∀ a, dec ⟨r a, ⟨a, rfl⟩⟩ = d a)
    ∧ (KernelLe r d ↔ Recoverable r d)
    ∧ (Factors r d ↔ KernelLe r d ∧ (Nonempty R → Nonempty Q))
    ∧ ((∃ a b, O r d a b) ↔ ¬ KernelLe r d) := by
  refine ⟨kernelLe_iff_realized_decode r d,
    kernelLe_iff_subtype_decoder r d,
    kernelLe_iff_recoverable r d,
    ambient_factors_iff_kernelLe_and_nonempty r d, ?_⟩
  constructor
  · rintro ⟨a, b, h⟩ hle
    exact h.2 (hle a b h.1)
  · intro h
    apply Classical.byContradiction
    intro hcon
    apply h
    intro a b hab
    by_cases hd : d a = d b
    · exact hd
    · exact absurd ⟨a, b, hab, hd⟩ hcon

/-! ## 2. Computable finite witness extraction -/

/-- First listed partner obstructing `a`, if any. Decidable and
executable; returns the witness, not only its existence. -/
def findPartner {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (r : X → R) (d : X → Q) (a : X) :
    List X → Option X
  | [] => none
  | b :: t =>
    if r a = r b ∧ d a ≠ d b then some b else findPartner r d a t

theorem findPartner_some {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q} {a b : X}
    {l : List X} (h : findPartner r d a l = some b) :
    b ∈ l ∧ O r d a b := by
  induction l with
  | nil => cases h
  | cons c t ih =>
    unfold findPartner at h
    by_cases hc : r a = r c ∧ d a ≠ d c
    · rw [if_pos hc] at h
      cases h
      exact ⟨List.mem_cons_self, hc⟩
    · rw [if_neg hc] at h
      obtain ⟨hb, ho⟩ := ih h
      exact ⟨List.mem_cons_of_mem c hb, ho⟩

theorem findPartner_none {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q} {a : X}
    {l : List X} (h : findPartner r d a l = none) :
    ∀ b ∈ l, ¬ O r d a b := by
  induction l with
  | nil => intro b hb; cases hb
  | cons c t ih =>
    unfold findPartner at h
    by_cases hc : r a = r c ∧ d a ≠ d c
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      intro b hb
      cases hb with
      | head _ => exact hc
      | tail _ ht => exact ih h b ht

theorem findPartner_complete {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q} {a b : X}
    {l : List X} (hb : b ∈ l) (ho : O r d a b) :
    ∃ c, findPartner r d a l = some c ∧ O r d a c := by
  cases hf : findPartner r d a l with
  | some c => exact ⟨c, rfl, (findPartner_some hf).2⟩
  | none => exact absurd ho (findPartner_none hf b hb)

/-- First listed obstruction pair, if any. -/
def findObstruction {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (r : X → R) (d : X → Q) :
    List X → Option (X × X)
  | [] => none
  | a :: t =>
    match findPartner r d a (a :: t) with
    | some b => some (a, b)
    | none => findObstruction r d t

theorem findObstruction_some {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q}
    {l : List X} {a b : X} (h : findObstruction r d l = some (a, b)) :
    a ∈ l ∧ b ∈ l ∧ O r d a b ∧ ¬ Factors r d ∧ ¬ KernelLe r d := by
  induction l with
  | nil => cases h
  | cons c t ih =>
    unfold findObstruction at h
    cases hf : findPartner r d c (c :: t) with
    | some b' =>
      rw [hf] at h
      cases h
      obtain ⟨hb, ho⟩ := findPartner_some hf
      exact ⟨List.mem_cons_self, hb, ho,
        O_blocks_factors r d ho, fun hle => ho.2 (hle _ _ ho.1)⟩
    | none =>
      rw [hf] at h
      obtain ⟨ha, hb, ho, hnf, hnk⟩ := ih h
      exact ⟨List.mem_cons_of_mem c ha, List.mem_cons_of_mem c hb,
        ho, hnf, hnk⟩

theorem findObstruction_none {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q}
    {l : List X} (h : findObstruction r d l = none) :
    ∀ a ∈ l, ∀ b ∈ l, ¬ O r d a b := by
  induction l with
  | nil => intro a ha; cases ha
  | cons c t ih =>
    unfold findObstruction at h
    cases hf : findPartner r d c (c :: t) with
    | some b' => rw [hf] at h; cases h
    | none =>
      rw [hf] at h
      intro a ha b hb
      cases ha with
      | head _ => exact findPartner_none hf b hb
      | tail _ hat =>
        cases hb with
        | head _ =>
          -- `a ∈ t`, `b = c`: use symmetry of `O` and the head scan.
          intro ho
          exact findPartner_none hf a (List.mem_cons_of_mem c hat)
            (O_symm ho)
        | tail _ hbt => exact ih h a hat b hbt

theorem findObstruction_complete {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q}
    {l : List X} {a b : X} (ha : a ∈ l) (hb : b ∈ l) (ho : O r d a b) :
    ∃ p, findObstruction r d l = some p ∧ O r d p.1 p.2 := by
  cases hf : findObstruction r d l with
  | some p =>
    obtain ⟨-, -, ho', -, -⟩ := findObstruction_some hf
    exact ⟨p, rfl, ho'⟩
  | none => exact absurd ho (findObstruction_none hf a ha b hb)

/-- Extraction agrees with the owner's Boolean checker
`obstructionIn`: the checker fires iff extraction returns a pair. -/
theorem obstructionIn_eq_true_iff_findObstruction_some
    {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (r : X → R) (d : X → Q) (l : List X) :
    obstructionIn r d l = true ↔
      ∃ p, findObstruction r d l = some p := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, ho⟩ := obstructionIn_sound h
    obtain ⟨p, hp, -⟩ := findObstruction_complete ha hb ho
    exact ⟨p, hp⟩
  · rintro ⟨⟨a, b⟩, hp⟩
    obtain ⟨ha, hb, ho, -, -⟩ := findObstruction_some hp
    exact obstructionIn_complete ha hb ho

/-- A clean extraction on a covering list is a realized decoder.
The covering hypothesis is load-bearing (see the countermodel
below); `none` on a partial list certifies nothing off-list. -/
theorem kernelLe_of_findObstruction_none_cover
    {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q}
    {l : List X} (hcover : ∀ a, a ∈ l)
    (h : findObstruction r d l = none) : KernelLe r d := by
  intro a b hab
  by_cases hd : d a = d b
  · exact hd
  · exact absurd ⟨hab, hd⟩
      (findObstruction_none h a (hcover a) b (hcover b))

/-- Boundary countermodel: extraction on a non-covering list can
return `none` while an obstruction pair exists off-list. Constant
report, identity demand on `Bool`, list `[false]` only. -/
theorem findObstruction_none_not_covering_countermodel :
    findObstruction (fun _ : Bool => ()) id [false] = none
      ∧ ∃ a b, O (fun _ : Bool => ()) id a b := by
  constructor
  · decide
  · exact ⟨false, true, rfl, by decide⟩

/-- Boundary: a singleton list never extracts, by irreflexivity of
`O`; the empty list never extracts. -/
theorem findObstruction_singleton_none {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (r : X → R) (d : X → Q) (a : X) :
    findObstruction r d [a] = none := by
  cases hf : findObstruction r d [a] with
  | none => rfl
  | some p =>
    obtain ⟨ha, hb, ho, -, -⟩ := findObstruction_some hf
    have h1 : p.1 = a := by simpa using ha
    have h2 : p.2 = a := by simpa using hb
    rw [h1, h2] at ho
    exact absurd ho (O_irrefl r d a)

/-- The `WitnessExtraction` owner's `Mistake` is the same pair
shape as `O` at the sheet's report; no second witness notion. -/
theorem mistake_iff_O {H : Type} {A : Type}
    (need : H → A) (σ : Aleph.WitnessExtraction.Sheet H) (h x : H) :
    Aleph.WitnessExtraction.Mistake need σ h x ↔ O σ.report need h x :=
  Iff.rfl

/-! ## 3. Coarsest admissible refinement -/

/-- A report `s` is an admissible refinement of `p` for demand `d`
when it is finer than `p` and sufficient for `d`
(`ker s ⊆ ker p` and `ker s ⊆ ker d`). The candidate family is the
refinements of `p`; minimality below is inside that family only. -/
def AdmissibleRefinement {X : Type u} {R : Type v} {Q : Type w}
    {S : Type t} (p : X → R) (d : X → Q) (s : X → S) : Prop :=
  Refines s p ∧ KernelLe s d

/-- The joint report is admissible: it refines `p`
(`joint_refines_left`) and is sufficient for `d`
(`joint_refines_right`). It adjoins the demand itself, so this is
existence of a repair, not a procedure for discovering `d`. -/
theorem joint_admissible {X : Type u} {R : Type v} {Q : Type w}
    (p : X → R) (d : X → Q) :
    AdmissibleRefinement p d (Aleph.Refinement.Joint p d) :=
  ⟨joint_refines_left p d, joint_refines_right p d⟩

/-- Every admissible refinement refines the joint report: the joint
report is the coarsest (least distinguishing) admissible
refinement of `p` for `d`. -/
theorem joint_coarsest_admissible {X : Type u} {R : Type v} {Q : Type w}
    {S : Type t} {p : X → R} {d : X → Q} {s : X → S}
    (hs : AdmissibleRefinement p d s) :
    Refines s (Aleph.Refinement.Joint p d) :=
  -- Direct: the owner's `refines_joint_of_refines_both` restricts the
  -- refining report's codomain to the carrier universe.
  fun a b hab => (joint_eq_iff p d a b).mpr ⟨hs.1 a b hab, hs.2 a b hab⟩

/-- Admissibility is exactly refining the joint report. -/
theorem admissible_iff_refines_joint {X : Type u} {R : Type v} {Q : Type w}
    {S : Type t} (p : X → R) (d : X → Q) (s : X → S) :
    AdmissibleRefinement p d s ↔
      Refines s (Aleph.Refinement.Joint p d) := by
  constructor
  · exact joint_coarsest_admissible
  · intro hs
    exact ⟨fun a b hab => ((joint_eq_iff p d a b).mp (hs a b hab)).1,
      fun a b hab => ((joint_eq_iff p d a b).mp (hs a b hab)).2⟩

/-- If `p` is already sufficient, adjoining the demand adds no
distinctions: the joint report and `p` have the same kernel. The
repair is then free; if `p` is obstructed, the joint report is
strictly finer at the obstruction pair. -/
theorem joint_kernel_eq_of_kernelLe {X : Type u} {R : Type v} {Q : Type w}
    {p : X → R} {d : X → Q} (h : KernelLe p d) (a b : X) :
    Aleph.Refinement.Joint p d a = Aleph.Refinement.Joint p d b
      ↔ p a = p b := by
  rw [joint_eq_iff]
  exact ⟨fun hp => hp.1, fun hp => ⟨hp, h a b hp⟩⟩

theorem joint_strictly_finer_at_obstruction
    {X : Type u} {R : Type v} {Q : Type w}
    {p : X → R} {d : X → Q} {a b : X} (ho : O p d a b) :
    p a = p b ∧ Aleph.Refinement.Joint p d a ≠ Aleph.Refinement.Joint p d b := by
  refine ⟨ho.1, fun hj => ho.2 ((joint_eq_iff p d a b).mp hj).2⟩

/-! ## 4. Selected composition: all-inner converse (110 C09/C10) -/

/-- Selected map of a transformation at a supplied section-like map
`i`. Existence of this map is not descent; `i` need not be a
section. This is `AbsorbResidue.sel` restated in owner vocabulary
only as the statement carrier for the two theorems below. -/
def selectedMap {X : Type u} {M : Type v} (p : X → M) (i : M → X)
    (T : X → X) (a : M) : M :=
  p (T (i a))

/-- 110 C09, general form: if selected composition
`S_{T∘U} = S_T ∘ S_U` holds for every inner map `U`, then `T`
obeys the fiber law. No section law `p ∘ i = id`, no surjectivity,
and no inhabitedness is assumed; the constant inner maps do the
work. The forward direction under a section law is the owner's
`Aleph.Discovery.TransformationDescent.projected_comp` (C08). -/
theorem fiber_law_of_selected_comp_all_inner
    {X : Type u} {M : Type v} (p : X → M) (i : M → X) (T : X → X)
    (h : ∀ U : X → X, ∀ a : M,
      selectedMap p i (T ∘ U) a = selectedMap p i T (selectedMap p i U a)) :
    ∀ x y : X, p x = p y → p (T x) = p (T y) := by
  have key : ∀ x : X, p (T x) = p (T (i (p x))) := by
    intro x
    have hx := h (fun _ => x) (p x)
    unfold selectedMap at hx
    simpa using hx
  intro x y hxy
  rw [key x, key y, hxy]

/-- Corollary in owner vocabulary: all-inner selected composition
gives adequacy of `T` and hence a total descended map
(`exists_descent_iff_fiber_law`) and a quotient endomorphism
(`adequate_iff_quotient`). -/
theorem adequate_of_selected_comp_all_inner
    {X : Type} {M : Type} (p : X → M) (i : M → X) (T : X → X)
    (h : ∀ U : X → X, ∀ a : M,
      selectedMap p i (T ∘ U) a = selectedMap p i T (selectedMap p i U a)) :
    Aleph.Discovery.TransformationDescent.Adequate p T :=
  fiber_law_of_selected_comp_all_inner p i T h

/-- 110 C10, the paper's countermodel: one inner map is not
enough. `X = Bool × Bool`, `p = Prod.fst`, `i a = (a, false)`,
`T₂(a,b) = (a ⊕ b, b)`. `T₂` fails the fiber law at
`(false,false)` vs `(false,true)`, yet selected composition for
the single inner map `U = T₂` holds at every mark
(`S_{T₂∘T₂} = S_{T₂} ∘ S_{T₂} = id`). -/
theorem selected_comp_single_inner_not_enough_T2 :
    let p : Bool × Bool → Bool := Prod.fst
    let i : Bool → Bool × Bool := fun a => (a, false)
    let T : Bool × Bool → Bool × Bool :=
      fun x => (Bool.xor x.1 x.2, x.2)
    (∃ x y, p x = p y ∧ p (T x) ≠ p (T y))
      ∧ ∀ a, selectedMap p i (T ∘ T) a
          = selectedMap p i T (selectedMap p i T a) := by
  refine ⟨⟨(false, false), (false, true), rfl, by decide⟩, ?_⟩
  intro a
  cases a <;> rfl

/-! ## 5. Applied ledger rows C02/C06/C12/C13/C14

These apply the owners by name; they add no new proof content
beyond C13's corollary, which no owner stated. -/

/-- 110 C02, applied: a witnessed irreflexive relation need not be
an `O` relation. Owner: `Aleph.Obstruction.directed_not_obstruction_relation`. -/
theorem directed_not_obstruction_applied :
    ¬ ∃ (R : Type v) (Q : Type w) (report : Bool → R) (need : Bool → Q),
      ∀ a b, Aleph.Relation.directed a b ↔ O report need a b :=
  Aleph.Obstruction.directed_not_obstruction_relation

/-- 110 C06, applied: quotient endomorphism exists iff the fiber
law, and it is unique. Owners:
`Aleph.Discovery.TransformationDescent.adequate_iff_quotient`,
`quotientStep_unique`. -/
theorem quotient_descent_iff_and_unique {X : Type} {M : Type}
    (p : X → M) (T : X → X) :
    (Aleph.Discovery.TransformationDescent.Adequate p T ↔
      ∃ f : Image p → Image p, ∀ x, f (compress p x) = compress p (T x))
    ∧ ∀ (h : Aleph.Discovery.TransformationDescent.Adequate p T)
        (f : Image p → Image p),
        (∀ x, f (compress p x) = compress p (T x)) →
        f = Aleph.Discovery.TransformationDescent.quotientStep p T h :=
  ⟨Aleph.Discovery.TransformationDescent.adequate_iff_quotient p T,
   fun h f hf =>
     Aleph.Discovery.TransformationDescent.quotientStep_unique p T h f hf⟩

/-- 110 C12, applied: under the fiber law, unique total descent iff
surjective or subsingleton codomain. Owner: `descent_unique_iff`. -/
theorem descent_unique_applied {X : Type u} {M : Type v}
    {p : X → M} {T : X → X}
    (hlaw : ∀ a b, p a = p b → p (T a) = p (T b)) :
    UniqueDescent p T ↔ Function.Surjective p ∨ Subsingleton M :=
  descent_unique_iff hlaw

/-- 110 C13, the repaired converse: unique total descent implies
surjectivity once the fiber law holds and the codomain is not a
subsingleton. Both hypotheses are load-bearing: without the
non-subsingleton hypothesis, `descent_unique_empty_unit` refutes
the bare converse (C11). -/
theorem surjective_of_unique_descent {X : Type u} {M : Type v}
    {p : X → M} {T : X → X}
    (hlaw : ∀ a b, p a = p b → p (T a) = p (T b))
    (huniq : UniqueDescent p T) (hsub : ¬ Subsingleton M) :
    Function.Surjective p := by
  cases (descent_unique_iff hlaw).mp huniq with
  | inl hsurj => exact hsurj
  | inr hss => exact absurd hss hsub

/-- 110 C14, applied: descended maps agree on the realized image
with no surjectivity hypothesis. Owner:
`Aleph.Discovery.ObservationalAdequacy.induced_unique_on_image`. -/
theorem induced_unique_on_image_applied {X : Type} {M : Type}
    (p : X → M) (T : X → X) {T₁ T₂ : M → M}
    (h₁ : ∀ x, T₁ (p x) = p (T x)) (h₂ : ∀ x, T₂ (p x) = p (T x)) :
    ∀ x, T₁ (p x) = T₂ (p x) :=
  Aleph.Discovery.ObservationalAdequacy.induced_unique_on_image p T h₁ h₂

/-! ## Axiom audit -/

#print axioms kernelLe_iff_fiberConstant
#print axioms kernelLe_iff_refines
#print axioms kernelLe_iff_realized_decode
#print axioms kernelLe_iff_subtype_decoder
#print axioms kernelLe_iff_recoverable
#print axioms ambient_factors_iff_kernelLe_and_nonempty
#print axioms descent_classifier
#print axioms findPartner_some
#print axioms findPartner_none
#print axioms findPartner_complete
#print axioms findObstruction_some
#print axioms findObstruction_none
#print axioms findObstruction_complete
#print axioms obstructionIn_eq_true_iff_findObstruction_some
#print axioms kernelLe_of_findObstruction_none_cover
#print axioms findObstruction_none_not_covering_countermodel
#print axioms findObstruction_singleton_none
#print axioms mistake_iff_O
#print axioms joint_admissible
#print axioms joint_coarsest_admissible
#print axioms admissible_iff_refines_joint
#print axioms joint_kernel_eq_of_kernelLe
#print axioms joint_strictly_finer_at_obstruction
#print axioms fiber_law_of_selected_comp_all_inner
#print axioms adequate_of_selected_comp_all_inner
#print axioms selected_comp_single_inner_not_enough_T2
#print axioms directed_not_obstruction_applied
#print axioms quotient_descent_iff_and_unique
#print axioms descent_unique_applied
#print axioms surjective_of_unique_descent
#print axioms induced_unique_on_image_applied

end Aleph.Discovery.FiberDescent
