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
   an existence statement, not a discovery algorithm. It is also not
   minimality of storage, description length, alphabet size, or any
   other cost: those are priced Terms that must be supplied with a
   monotonicity law before order-minimality says anything about them
   (the §7 cost fence below).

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


/-! ## 6. Dynamical fiber descent: adequacy for `D ∘ T`

Slice B generalization. No new adequacy definition is introduced:
dynamical adequacy of a report `P` for a demand `D` after dynamics
`T` is the existing `KernelLe P (D ∘ T)`, i.e. `D ∘ T` is constant
on `P`-fibers. Static adequacy `KernelLe P D` neither implies nor
is implied by it; the fiber law for `T` plus static adequacy is
sufficient but not necessary. -/

/-- Dynamical adequacy is exactly constancy of `D ∘ T` on
`P`-fibers. This is definitional (`KernelLe`/`FiberConstant`/
`Refines` are the same predicate); the content is in the decoder
and boundary forms below. -/
theorem dyn_kernelLe_iff_fiberConstant {X : Type u} {R : Type v}
    {Q : Type w} (P : X → R) (D : X → Q) (T : X → X) :
    KernelLe P (D ∘ T) ↔ ∀ a b, P a = P b → D (T a) = D (T b) :=
  Iff.rfl

/-- Realized-image dynamical decoder: no inhabitedness hypothesis,
no surjectivity of `P`. Unrealized reports carry no obligation. -/
theorem dyn_kernelLe_iff_realized_decode {X : Type u} {R : Type v}
    {Q : Type w} (P : X → R) (D : X → Q) (T : X → X) :
    KernelLe P (D ∘ T) ↔
      ∃ decode : RealizedReportFiber P → Q,
        ∀ a, decode (Quotient.mk (ReportKernel P) a) = D (T a) :=
  kernelLe_iff_realized_decode P (D ∘ T)

/-- Ambient dynamical decoder, exact boundary: kernel inclusion
plus a demand value whenever a report value exists. In
particular dynamical adequacy alone does not give a total decoder
on a nonsurjective/empty boundary (see the countermodel below). -/
theorem dyn_ambient_factors_iff {X : Type u} {R : Type v}
    {Q : Type w} (P : X → R) (D : X → Q) (T : X → X) :
    Factors P (D ∘ T) ↔ KernelLe P (D ∘ T) ∧ (Nonempty R → Nonempty Q) :=
  ambient_factors_iff_kernelLe_and_nonempty P (D ∘ T)

/-- No dynamical obstruction pair anywhere is exactly dynamical
adequacy. The reverse direction is the owner's
`no_obstruction_iff_fiberConstant`; deciding `D (T a) = D (T b)`
for arbitrary `Q` is where classical reasoning enters. -/
theorem dyn_no_obstruction_iff {X : Type u} {R : Type v}
    {Q : Type w} (P : X → R) (D : X → Q) (T : X → X) :
    (∀ a b, ¬ O P (D ∘ T) a b) ↔ KernelLe P (D ∘ T) :=
  no_obstruction_iff_fiberConstant P (D ∘ T)

/-- Sufficient repair: static adequacy plus the fiber law for `T`
(`P ∘ T` constant on `P`-fibers, the owner's `Adequate P T` at
`Type`) gives dynamical adequacy. Neither hypothesis is necessary
in general (countermodels below). -/
theorem dyn_kernelLe_of_static_of_fiberLaw {X : Type u} {R : Type v}
    {Q : Type w} {P : X → R} {D : X → Q} {T : X → X}
    (hstatic : KernelLe P D)
    (hlaw : ∀ a b, P a = P b → P (T a) = P (T b)) :
    KernelLe P (D ∘ T) :=
  fun a b hab => hstatic (T a) (T b) (hlaw a b hab)

/-- Static adequacy does not imply dynamical adequacy: first
coordinate report/demand, swap dynamics. -/
theorem static_not_dyn_countermodel :
    KernelLe (Prod.fst : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) ∧
      ¬ KernelLe (Prod.fst : Bool × Bool → Bool) ((Prod.fst : Bool × Bool → Bool) ∘ (Prod.swap : Bool × Bool → Bool × Bool)) := by
  refine ⟨fun _ _ h => h, fun h => ?_⟩
  have h' := h (true, false) (true, true) rfl
  exact Bool.noConfusion h'

/-- Dynamical adequacy does not imply static adequacy: collapsing
dynamics makes `D ∘ T` constant while `D` itself is obstructed. -/
theorem dyn_not_static_countermodel :
    ¬ KernelLe (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool) ∧
      KernelLe (Prod.fst : Bool × Bool → Bool) (Prod.snd ∘ fun _ : Bool × Bool => (false, false)) := by
  refine ⟨fun h => Bool.noConfusion (h (true, false) (true, true) rfl),
    fun _ _ _ => rfl⟩

/-- The fiber law is stronger than needed: with a constant demand,
static and dynamical adequacy both hold while swap violates the
fiber law for the first-coordinate report. -/
theorem dyn_fiberLaw_not_necessary :
    KernelLe (Prod.fst : Bool × Bool → Bool) (fun _ : Bool × Bool => false) ∧
      KernelLe (Prod.fst : Bool × Bool → Bool) ((fun _ : Bool × Bool => false) ∘ Prod.swap) ∧
      ¬ ∀ a b : Bool × Bool, Prod.fst a = Prod.fst b →
          Prod.fst (Prod.swap a) = Prod.fst (Prod.swap b) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun h => ?_⟩
  exact Bool.noConfusion (h (true, false) (true, true) rfl)

/-- Empty boundary: dynamical adequacy and realized decoding hold
vacuously, ambient decoding fails (`Unit → Empty` does not exist).
Kernel inclusion alone is therefore not an ambient decoder. -/
theorem dyn_empty_ambient_boundary :
    KernelLe (fun _ : Empty => ()) ((fun e : Empty => (Empty.elim e : Empty)) ∘ (id : Empty → Empty)) ∧
      ¬ Factors (fun _ : Empty => ()) ((fun e : Empty => (Empty.elim e : Empty)) ∘ (id : Empty → Empty)) := by
  refine ⟨fun a => Empty.elim a, fun h => ?_⟩
  obtain ⟨g, -⟩ := h
  exact Empty.elim (g ())

/-- Nonsurjective report: ambient dynamical decoders, when they
exist, need not be unique; they can differ at unrealized reports.
Uniqueness holds only on the realized image. -/
theorem dyn_nonsurjective_decoder_not_unique :
    ∃ g₁ g₂ : Bool → Bool,
      (∀ a : Bool, g₁ ((fun _ : Bool => false) a) =
          (fun _ : Bool => false) (id a)) ∧
      (∀ a : Bool, g₂ ((fun _ : Bool => false) a) =
          (fun _ : Bool => false) (id a)) ∧
      g₁ ≠ g₂ :=
  ⟨fun _ => false, id, fun _ => rfl, fun _ => rfl,
    fun h => Bool.noConfusion (congrFun h true)⟩

/-- Iteration: static adequacy plus the fiber law gives adequacy
for every iterate, in the owner's `TransformationDescent.iter`
vocabulary (hence `Type`, not universe-polymorphic). The converse
package is false: adequacy at every iterate does not imply the
fiber law when the demand is constant. -/
theorem dyn_kernelLe_iterate_of_static_of_fiberLaw {X R Q : Type}
    {P : X → R} {D : X → Q} {T : X → X}
    (hstatic : KernelLe P D)
    (hlaw : ∀ a b, P a = P b → P (T a) = P (T b)) (n : Nat) :
    KernelLe P (D ∘ Aleph.Discovery.TransformationDescent.iter T n) := by
  induction n with
  | zero => exact fun a b hab => hstatic a b hab
  | succ n ih =>
    intro a b hab
    exact ih (T a) (T b) (hlaw a b hab)

/-! ## 7. Joint refinement is the least informative repair

`joint_coarsest_admissible` already says every admissible
refinement refines `Joint p d`. The additions here are the
obstruction-removing reading, forced separations, uniqueness up
to kernel equality (not literal uniqueness), and the fence that
leastness is inside the refinements of `p`, not global. -/

/-- The joint report removes every obstruction pair for `d`. -/
theorem joint_obstruction_removing {X : Type u} {R : Type v}
    {Q : Type w} (p : X → R) (d : X → Q) :
    ∀ a b, ¬ O (Aleph.Refinement.Joint p d) d a b :=
  fun _ _ h => h.2 ((joint_eq_iff p d _ _).mp h.1).2

/-- Least-informative package: `Joint p d` is admissible,
obstruction-removing, and every admissible refinement refines it
(so it makes no distinction an admissible repair can avoid). -/
theorem joint_least_informative_admissible {X : Type u} {R : Type v}
    {Q : Type w} (p : X → R) (d : X → Q) :
    AdmissibleRefinement p d (Aleph.Refinement.Joint p d) ∧
      (∀ a b, ¬ O (Aleph.Refinement.Joint p d) d a b) ∧
      ∀ {S : Type t} (s : X → S), AdmissibleRefinement p d s →
        Refines s (Aleph.Refinement.Joint p d) :=
  ⟨joint_admissible p d, joint_obstruction_removing p d,
    fun _ hs => joint_coarsest_admissible hs⟩

/-- Obstruction-removing refinements of `p` are exactly the
admissible ones, hence refine the joint report. Decidable demand
equality keeps this direction constructive; without it, passing
from `¬ O s d a b` to `d a = d b` is classical. -/
theorem joint_least_obstruction_removing {X : Type u} {R : Type v}
    {Q : Type w} {S : Type t} [DecidableEq Q]
    {p : X → R} {d : X → Q} {s : X → S}
    (href : Refines s p) (hno : ∀ a b, ¬ O s d a b) :
    AdmissibleRefinement p d s ∧
      Refines s (Aleph.Refinement.Joint p d) := by
  have hadm : AdmissibleRefinement p d s := ⟨href, fun a b hab => by
    by_cases hd : d a = d b
    · exact hd
    · exact absurd ⟨hab, hd⟩ (hno a b)⟩
  exact ⟨hadm, joint_coarsest_admissible hadm⟩

/-- Forced separations: every admissible (indeed every sufficient)
report separates demand-distinct pairs. The joint report
separates exactly the pairs distinguished by `p` or by `d`
(decidable form), so its extra separations over a sufficient
report are precisely the `p`-distinctions admissibility demands. -/
theorem admissible_separates_demand {X : Type u} {R : Type v}
    {Q : Type w} {S : Type t} {p : X → R} {d : X → Q} {s : X → S}
    (hs : AdmissibleRefinement p d s) {a b : X} (hd : d a ≠ d b) :
    s a ≠ s b :=
  fun h => hd (hs.2 a b h)

theorem joint_separates_iff {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (p : X → R) (d : X → Q) (a b : X) :
    Aleph.Refinement.Joint p d a ≠ Aleph.Refinement.Joint p d b ↔
      p a ≠ p b ∨ d a ≠ d b := by
  constructor
  · intro h
    by_cases hp : p a = p b
    · refine Or.inr (fun hd => h ?_)
      exact (joint_eq_iff p d a b).mpr ⟨hp, hd⟩
    · exact Or.inl hp
  · rintro (hp | hd) h
    · exact hp ((joint_eq_iff p d a b).mp h).1
    · exact hd ((joint_eq_iff p d a b).mp h).2

/-- Uniqueness is up to kernel equality: an admissible report that
the joint report refines has exactly the joint kernel. -/
theorem joint_kernel_eq_of_admissible_of_joint_refines
    {X : Type u} {R : Type v} {Q : Type w} {S : Type t}
    {p : X → R} {d : X → Q} {s : X → S}
    (hs : AdmissibleRefinement p d s)
    (hjoint : Refines (Aleph.Refinement.Joint p d) s) (a b : X) :
    s a = s b ↔
      Aleph.Refinement.Joint p d a = Aleph.Refinement.Joint p d b :=
  ⟨fun h => joint_coarsest_admissible hs a b h,
    fun h => hjoint a b h⟩

/-- Literal uniqueness fails: `Joint fst snd` and `Joint snd fst`
on `Bool × Bool` are both coarsest admissible for `fst`/`snd`,
have the same (discrete) kernel, and are different functions. -/
theorem joint_coarsest_not_literal_unique :
    AdmissibleRefinement (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool)
        (Aleph.Refinement.Joint (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool)) ∧
      Refines (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool))
        (Aleph.Refinement.Joint (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool)) ∧
      Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool) (Prod.snd : Bool × Bool → Bool) ≠
        Aleph.Refinement.Joint (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) := by
  refine ⟨⟨fun a b h => ((joint_eq_iff _ _ a b).mp h).2,
      fun a b h => ((joint_eq_iff _ _ a b).mp h).1⟩,
    fun a b h => (joint_eq_iff _ _ a b).mpr
      ⟨((joint_eq_iff _ _ a b).mp h).2, ((joint_eq_iff _ _ a b).mp h).1⟩,
    fun h => ?_⟩
  have h' := congrFun h (true, false)
  exact Bool.noConfusion (congrArg Prod.fst h')

/-- Leastness is relative to refinements of `p`, not global: a
constant report is sufficient for a constant demand and strictly
coarser than `Joint id (const)`, but it does not refine `id`, so
it is not admissible and does not contradict joint leastness. -/
theorem joint_not_globally_least_countermodel :
    KernelLe (fun _ : Bool => ()) (fun _ : Bool => false) ∧
      ¬ Refines (fun _ : Bool => ()) id ∧
      Refines (Aleph.Refinement.Joint id (fun _ : Bool => false))
        (fun _ : Bool => ()) ∧
      ¬ Refines (fun _ : Bool => ())
        (Aleph.Refinement.Joint id (fun _ : Bool => false)) := by
  refine ⟨fun _ _ _ => rfl, fun h => Bool.noConfusion (h false true rfl),
    fun _ _ _ => rfl, fun h => ?_⟩
  have h' := h false true rfl
  exact Bool.noConfusion (congrArg Prod.fst h')

/-- Dynamical joint repair: adjoining the evolved demand, not the
static demand, is the coarsest admissible repair for dynamical
adequacy. The static joint report can remain dynamically
obstructed. -/
theorem dyn_joint_coarsest {X : Type u} {R : Type v} {Q : Type w}
    (P : X → R) (D : X → Q) (T : X → X) :
    AdmissibleRefinement P (D ∘ T)
        (Aleph.Refinement.Joint P (D ∘ T)) ∧
      ∀ {S : Type t} (s : X → S),
        AdmissibleRefinement P (D ∘ T) s →
          Refines s (Aleph.Refinement.Joint P (D ∘ T)) :=
  ⟨joint_admissible P (D ∘ T),
    fun _ hs => joint_coarsest_admissible hs⟩

theorem joint_static_not_dyn_countermodel :
    ¬ KernelLe (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool))
        ((Prod.fst : Bool × Bool → Bool) ∘ (Prod.swap : Bool × Bool → Bool × Bool)) ∧
      KernelLe (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool) ((Prod.fst : Bool × Bool → Bool) ∘ (Prod.swap : Bool × Bool → Bool × Bool)))
        ((Prod.fst : Bool × Bool → Bool) ∘ (Prod.swap : Bool × Bool → Bool × Bool)) := by
  refine ⟨fun h => Bool.noConfusion (h (true, false) (true, true) rfl),
    (joint_admissible _ _).2⟩

/-! ### Cost fence: coarsest is order-minimality, not cost-minimality

`joint_coarsest_admissible` / `joint_least_informative_admissible`
say the joint report makes no distinction an admissible repair can
avoid. They say nothing about storage, description length, alphabet
size, runtime, or any other cost of representing or computing the
report: no cost function occurs in `AdmissibleRefinement`, and the
refinement order does not price its own elements. A cost claim
needs two extra supplied Terms — a cost function and its
monotonicity under refinement — and then, and only then,
order-minimality transfers to cost-minimality
(`joint_coarsest_cost_minimal_of_monotone_cost`). Without
monotonicity the transfer fails already on `Bool × Bool`: two
reports with the same (discrete) kernel, each coarsest admissible,
carry different supplied costs
(`joint_coarsest_not_cost_minimal_countermodel`), and the coarsest
repair's realized alphabet can strictly exceed the original
report's (`joint_coarsest_realized_alphabet_exceeds_report`): the
repair adjoins the demand, so "least informative admissible" must
never be read as "cheaper to store than `p`". -/

/-- The exact extra hypothesis that turns coarsest into cheapest:
if the supplied `cost` is monotone under refinement (a finer
report costs at least as much as any report it refines), then the
joint report minimizes `cost` among admissible refinements. The
monotonicity is a hypothesis on the cost Term, not a consequence
of the refinement order. -/
theorem joint_coarsest_cost_minimal_of_monotone_cost
    {X R Q : Type} (p : X → R) (d : X → Q)
    (cost : ∀ {S : Type}, (X → S) → Nat)
    (hmono : ∀ {S T : Type} (s : X → S) (t : X → T),
      Refines s t → cost t ≤ cost s)
    {S : Type} (s : X → S) (hs : AdmissibleRefinement p d s) :
    cost (Aleph.Refinement.Joint p d) ≤ cost s :=
  hmono s (Aleph.Refinement.Joint p d) (joint_coarsest_admissible hs)

/-- Without cost monotonicity, coarsest does not select a cheapest
representative: `Joint fst snd` and `Joint snd fst` are both
coarsest admissible for `fst`/`snd` (same kernel, each refines the
other), yet the supplied cost below prices the first at `1` and
the second at `0`. The cost is deliberately arbitrary — that is
the point: nothing in order-minimality constrains it. Any real
storage/description/alphabet cost must be supplied and proved
monotone (previous theorem) before "coarsest" may be read as
"cheapest". -/
theorem joint_coarsest_not_cost_minimal_countermodel :
    ∃ cost : (Bool × Bool → Bool × Bool) → Nat,
      AdmissibleRefinement (Prod.fst : Bool × Bool → Bool)
          (Prod.snd : Bool × Bool → Bool)
          (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool)) ∧
        AdmissibleRefinement (Prod.fst : Bool × Bool → Bool)
          (Prod.snd : Bool × Bool → Bool)
          (Aleph.Refinement.Joint (Prod.snd : Bool × Bool → Bool)
            (Prod.fst : Bool × Bool → Bool)) ∧
        Refines (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool))
          (Aleph.Refinement.Joint (Prod.snd : Bool × Bool → Bool)
            (Prod.fst : Bool × Bool → Bool)) ∧
        Refines (Aleph.Refinement.Joint (Prod.snd : Bool × Bool → Bool)
            (Prod.fst : Bool × Bool → Bool))
          (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool)) ∧
        cost (Aleph.Refinement.Joint (Prod.snd : Bool × Bool → Bool)
            (Prod.fst : Bool × Bool → Bool)) <
          cost (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool)) := by
  refine ⟨fun f => if (f (true, false)).1 then 1 else 0,
    joint_admissible _ _, ⟨fun a b h => ((joint_eq_iff _ _ a b).mp h).2,
      fun a b h => ((joint_eq_iff _ _ a b).mp h).1⟩,
    fun a b h => (joint_eq_iff _ _ a b).mpr
      ⟨((joint_eq_iff _ _ a b).mp h).2, ((joint_eq_iff _ _ a b).mp h).1⟩,
    fun a b h => (joint_eq_iff _ _ a b).mpr
      ⟨((joint_eq_iff _ _ a b).mp h).2, ((joint_eq_iff _ _ a b).mp h).1⟩,
    by decide⟩

/-- Alphabet fence: the coarsest admissible repair can have a
strictly larger realized alphabet than the report it repairs.
`fst` takes two values; its coarsest admissible repair for demand
`snd`, namely `Joint fst snd`, takes four pairwise distinct
values. Least-informative among admissible refinements is
compatible with strictly more storage than the original report;
alphabet/storage minimality is a separate, priced claim. -/
theorem joint_coarsest_realized_alphabet_exceeds_report :
    AdmissibleRefinement (Prod.fst : Bool × Bool → Bool)
        (Prod.snd : Bool × Bool → Bool)
        (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
          (Prod.snd : Bool × Bool → Bool)) ∧
      (∀ {S : Type} (s : Bool × Bool → S),
        AdmissibleRefinement (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) s →
          Refines s (Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool))) ∧
      (∀ x : Bool × Bool, Prod.fst x = false ∨ Prod.fst x = true) ∧
      ∃ a b c e : Bool × Bool,
        Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) a ≠
          Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) b ∧
        Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) a ≠
          Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) c ∧
        Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) a ≠
          Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) e ∧
        Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) b ≠
          Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) c ∧
        Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) b ≠
          Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) e ∧
        Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) c ≠
          Aleph.Refinement.Joint (Prod.fst : Bool × Bool → Bool)
            (Prod.snd : Bool × Bool → Bool) e := by
  refine ⟨joint_admissible _ _, fun _ hs => joint_coarsest_admissible hs,
    fun x => match x with
      | (false, _) => Or.inl rfl
      | (true, _) => Or.inr rfl,
    (false, false), (false, true), (true, false), (true, true),
    by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 8. Restricted search: the exact coverage condition

A negative finite search (`findObstruction r d l = none`) yields
universal adequacy under representative coverage: every point has
a listed representative with the same report and demand values.
Literal covering (`∀ a, a ∈ l`) is sufficient but strictly
stronger than needed; no coverage at all is insufficient. -/

/-- Representative coverage is the load-bearing hypothesis:
negative search on representatives is universal kernel inclusion. -/
theorem kernelLe_of_findObstruction_none_representatives
    {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q}
    {l : List X}
    (hrep : ∀ a, ∃ a' ∈ l, r a' = r a ∧ d a' = d a)
    (h : findObstruction r d l = none) : KernelLe r d := by
  intro a b hab
  by_cases hd : d a = d b
  · exact hd
  · obtain ⟨a', ha', hra, hda⟩ := hrep a
    obtain ⟨b', hb', hrb, hdb⟩ := hrep b
    exact absurd ⟨by rw [hra, hrb]; exact hab,
      by rw [hda, hdb]; exact hd⟩
      (findObstruction_none h a' ha' b' hb')

/-- Literal covering implies representative coverage, recovering
`kernelLe_of_findObstruction_none_cover` as the special case. -/
theorem representatives_of_cover {X : Type u} {R : Type v} {Q : Type w}
    {r : X → R} {d : X → Q} {l : List X} (hcover : ∀ a, a ∈ l) :
    ∀ a, ∃ a' ∈ l, r a' = r a ∧ d a' = d a :=
  fun a => ⟨a, hcover a, rfl, rfl⟩

/-- Representative coverage is strictly weaker than covering:
`[false]` represents all of `Bool` for constant report/demand,
although `true ∉ [false]`. -/
theorem representatives_strictly_weaker :
    (∀ a : Bool, ∃ a' ∈ [false],
      (fun _ : Bool => ()) a' = (fun _ : Bool => ()) a ∧
        (fun _ : Bool => false) a' = (fun _ : Bool => false) a) ∧
      (¬ ∀ a : Bool, a ∈ [false]) ∧
      findObstruction (fun _ : Bool => ()) (fun _ : Bool => false)
          [false] = none ∧
      KernelLe (fun _ : Bool => ()) (fun _ : Bool => false) := by
  refine ⟨fun a => ⟨false, by simp, rfl, rfl⟩, fun h => by
      have h' := h true; simp at h', by decide, fun _ _ _ => rfl⟩

/-- Boolean-checker form: `obstructionIn = false` plus
representative coverage is universal adequacy. -/
theorem kernelLe_of_obstructionIn_false_representatives
    {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {r : X → R} {d : X → Q}
    {l : List X}
    (hrep : ∀ a, ∃ a' ∈ l, r a' = r a ∧ d a' = d a)
    (h : obstructionIn r d l = false) : KernelLe r d := by
  cases hf : findObstruction r d l with
  | none => exact kernelLe_of_findObstruction_none_representatives hrep hf
  | some p =>
    have htrue : obstructionIn r d l = true :=
      (obstructionIn_eq_true_iff_findObstruction_some r d l).mpr ⟨p, hf⟩
    rw [h] at htrue
    exact Bool.noConfusion htrue

/-- Dynamical form: negative search for `D ∘ T` on representatives
(w.r.t. `P` and `D ∘ T`) is universal dynamical adequacy. -/
theorem dyn_kernelLe_of_findObstruction_none_representatives
    {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {P : X → R} {D : X → Q}
    {T : X → X} {l : List X}
    (hrep : ∀ a, ∃ a' ∈ l, P a' = P a ∧ D (T a') = D (T a))
    (h : findObstruction P (D ∘ T) l = none) :
    KernelLe P (D ∘ T) :=
  kernelLe_of_findObstruction_none_representatives hrep h

/-- Positive detection is unconditional: a found dynamical
obstruction blocks dynamical adequacy, with no coverage needed.
Coverage is only the price of reading a negative result. -/
theorem dyn_not_kernelLe_of_findObstruction_some
    {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {P : X → R} {D : X → Q}
    {T : X → X} {l : List X} {a b : X}
    (h : findObstruction P (D ∘ T) l = some (a, b)) :
    O P (D ∘ T) a b ∧ ¬ KernelLe P (D ∘ T) :=
  ⟨(findObstruction_some h).2.2.1, (findObstruction_some h).2.2.2.2⟩

/-- Empty-list boundary: search on `[]` is always negative, and
representative coverage for `[]` holds only when the carrier is
empty. A negative empty search on a nonempty carrier certifies
nothing. -/
theorem findObstruction_nil_boundary {X : Type u} {R : Type v}
    {Q : Type w} [DecidableEq R] [DecidableEq Q]
    (r : X → R) (d : X → Q) :
    findObstruction r d [] = none ∧
      ((∀ a, ∃ a' ∈ ([] : List X), r a' = r a ∧ d a' = d a) →
        (X → False)) :=
  ⟨rfl, fun hrep a => by
    obtain ⟨a', ha', -⟩ := hrep a
    cases ha'⟩

/-- Integer countermodel: negative search on `[0]` for the
constant report and identity demand, no representative coverage,
and universal adequacy fails. The coverage hypothesis cannot be
dropped. -/
theorem restricted_search_not_universal_int :
    findObstruction (fun _ : Int => ()) id [0] = none ∧
      ¬ KernelLe (fun _ : Int => ()) id ∧
      ¬ ∀ a : Int, ∃ a' ∈ [(0 : Int)],
          (fun _ : Int => ()) a' = (fun _ : Int => ()) a ∧ id a' = id a := by
  refine ⟨by decide, fun h => by
      have h' := h 0 1 rfl; simp at h', fun hrep => ?_⟩
  obtain ⟨a', ha', -, hd⟩ := hrep 1
  simp at ha'
  rw [ha'] at hd
  simp at hd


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

#print axioms dyn_kernelLe_iff_fiberConstant
#print axioms dyn_kernelLe_iff_realized_decode
#print axioms dyn_ambient_factors_iff
#print axioms dyn_no_obstruction_iff
#print axioms dyn_kernelLe_of_static_of_fiberLaw
#print axioms static_not_dyn_countermodel
#print axioms dyn_not_static_countermodel
#print axioms dyn_fiberLaw_not_necessary
#print axioms dyn_empty_ambient_boundary
#print axioms dyn_nonsurjective_decoder_not_unique
#print axioms dyn_kernelLe_iterate_of_static_of_fiberLaw
#print axioms joint_obstruction_removing
#print axioms joint_least_informative_admissible
#print axioms joint_least_obstruction_removing
#print axioms admissible_separates_demand
#print axioms joint_separates_iff
#print axioms joint_kernel_eq_of_admissible_of_joint_refines
#print axioms joint_coarsest_not_literal_unique
#print axioms joint_not_globally_least_countermodel
#print axioms dyn_joint_coarsest
#print axioms joint_static_not_dyn_countermodel
#print axioms joint_coarsest_cost_minimal_of_monotone_cost
#print axioms joint_coarsest_not_cost_minimal_countermodel
#print axioms joint_coarsest_realized_alphabet_exceeds_report
#print axioms kernelLe_of_findObstruction_none_representatives
#print axioms representatives_of_cover
#print axioms representatives_strictly_weaker
#print axioms kernelLe_of_obstructionIn_false_representatives
#print axioms dyn_kernelLe_of_findObstruction_none_representatives
#print axioms dyn_not_kernelLe_of_findObstruction_some
#print axioms findObstruction_nil_boundary
#print axioms restricted_search_not_universal_int

end Aleph.Discovery.FiberDescent
