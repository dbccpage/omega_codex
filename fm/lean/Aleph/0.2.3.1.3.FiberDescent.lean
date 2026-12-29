import Aleph.«0.0.0.0.5.Refinement»
import Aleph.«0.1.5.0.0.ReportCapacity»

/-!
# Aleph.Discovery.FiberDescent

AuthorityEffect: None.

Piece 1 of the piece-by-piece expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction` (papers 010--130), base
`cf80c893245e0de65906f4d519d406d766444569`.

This module is the finite fiber/report residue that the existing owners do
not already state, recovered at statement level before writing:

- `Aleph.Obstruction` (`0.0.0.0.4.FiberObstruction`) owns `O`, `Factors`
  (decoder on the whole report type), `Cert`, `ReportKernel`,
  `RealizedReportFiber`, and decode-from-realized-quotient iff fiber
  constancy (`realized_fiber_decode_iff`).
- `Aleph.Refinement` (`0.0.0.0.5.Refinement`) owns the joint report
  `Joint`, `joint_adequate` (both coordinates factor through `Joint`),
  and `joint_eq_iff`; this module uses `Joint` directly, with no local
  copy.
- `Aleph.ReportCapacity` (`0.1.5.0.0.ReportCapacity`) owns the finite
  pigeonhole `fin_pigeonhole`; the stop-bit collision below is a
  wrapper of it, not a reproof.
- `InstitutionalReasoning` (`0.2.4.9.0.InstitutionRecovery`) owns
  `FiberConstant`, `Recoverable` (decoder on the image quotient), and
  `recoverable_iff_fiber_constant`, `side_recovery_iff`.
- `Aleph.Discovery.TransformationDescent` / `ObservationalAdequacy` own
  descent/adequacy for a transition demand, behavioral profiles, and the
  finite stabilization bound with `dedupList`/`classCount`.

Residue built here (the finite core underlying 010's fiber/quotient
language, 110 set-theoretic fiber descent, and 130 stop-bit fiber
collisions, at statement level; 110/130 manuscripts were not fetched in
this piece -- see the campaign ledger fence):

1. The bridge `Factors pi need ↔ FiberConstant pi need` under a
   nonempty demand type (sufficient, not necessary in general: an
   empty report type also admits a total decoder into an empty demand
   type; the exact boundary
   `Factors p q ↔ Recoverable p q ∧ (Nonempty R → Nonempty Q)` is
   `FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report`),
   with the empty-demand counterexample at a nonempty report type
   showing some hypothesis is needed (boundary check).
2. The refinement order on reports: joint report is the least
   distinguishing (coarsest) common refinement; obstruction persists
   under coarsening and can be destroyed by refinement (counterexample);
   factorization is monotone under refinement.
3. A decidable finite obstruction checker over a listed carrier, sound
   and complete for pairs in the list, with positive-detection (stop-bit)
   and negative (identity report) cases.
4. The stop-bit pigeonhole: a report `Fin (n+1) → Fin n` collides, so any
   injective demand is obstructed; sharpness at `Fin n → Fin n` by the
   identity report.
5. The smallest joint Schur-residual obstruction (Track D CM-P-03):
   zero diagonal residuals with a nonzero cross-residual `δ` give
   determinant `-δ * δ < 0` and an indefinite scalar form
   `2 * δ * x * y`, so separate (diagonal) redundancy does not imply
   joint redundancy. PSD companion: a scalar form
   `a * x * x + 2 * r * x * y + c * y * y` nonnegative on all integer
   pairs with a zero diagonal entry (`a = 0`, resp. `c = 0`) forces
   the cross-entry `r = 0`; hence the zero-diagonal residual block
   with `r ≠ 0` is not PSD (not jointly Euclidean-realizable as a
   Gram/Schur residual), however admissible each diagonal entry is
   separately. Scalar `Int` entries only; no matrix, Gram,
   Schur-congruence, Sylvester, or signature theorem is stated here.

Terms: carrier, report, and demand are supplied. No analytic, quantum,
stochastic, or continuum claim is made. This module does not establish
any theorem of papers 010--130 beyond the finite statements proved here;
the analytic content of 010 (defect bounds, quotient observability with
a finite constant `K`, minimax values) stays priced as Terms in the
campaign ledger, not imported here.
-/

set_option autoImplicit false

namespace Aleph.Discovery.FiberDescent

open Aleph.Obstruction

universe u v w

/-! ## 1. Factors versus fiber constancy: the nonempty boundary -/

/-- A decoder on the whole report type restricts to fiber constancy.
No hypothesis needed. -/
theorem fiberConstant_of_factors {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} (h : Factors pi need) :
    FiberConstant pi need := by
  obtain ⟨d, hd⟩ := h
  intro a b hab
  exact (hd a).symm.trans ((congrArg d hab).trans (hd b))

/-- Fiber constancy gives a decoder on the whole report type once a
default demand value is supplied for unrealized reports. The decoder is
built from the realized-fiber quotient owner
(`demand_descends_to_realized_fibers`) plus the default; choice is used
only to pick a preimage of a realized report. -/
theorem factors_of_fiberConstant {X : Type u} {R : Type v} {Q : Type w}
    [Nonempty Q] {pi : X → R} {need : X → Q}
    (h : FiberConstant pi need) : Factors pi need := by
  classical
  refine ⟨fun r => if hr : ∃ a, pi a = r then need (Classical.choose hr)
    else Classical.choice inferInstance, ?_⟩
  intro a
  have hr : ∃ b, pi b = pi a := ⟨a, rfl⟩
  dsimp only
  rw [dif_pos hr]
  exact h _ a (Classical.choose_spec hr)

/-- The bridge under a sufficient hypothesis: `Nonempty Q` supplies a
default demand value for unrealized reports. It is not necessary in
general (empty report type, empty demand type: a total decoder exists
vacuously); the exact boundary is stated in `FiberWidth`
(`factors_iff_recoverable_and_nonempty_of_nonempty_report`). -/
theorem factors_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w}
    [Nonempty Q] (pi : X → R) (need : X → Q) :
    Factors pi need ↔ FiberConstant pi need :=
  ⟨fiberConstant_of_factors, factors_of_fiberConstant⟩

/-- Boundary check: without a nonempty demand type the bridge fails.
Empty carrier, unit report, empty demand: fiber constancy holds
vacuously, but a decoder `Unit → Empty` does not exist. This is the
singleton/empty counterexample searched before asserting the bridge. -/
theorem fiberConstant_not_factors_empty_demand :
    FiberConstant (fun _ : Empty => ()) (fun e : Empty => (Empty.elim e : Empty))
      ∧ ¬ Factors (fun _ : Empty => ()) (fun e : Empty => (Empty.elim e : Empty)) := by
  constructor
  · intro a; exact a.elim
  · rintro ⟨d, _⟩; exact Empty.elim (d ())

/-- No obstruction pair anywhere is exactly fiber constancy. -/
theorem no_obstruction_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    (∀ a b, ¬ O pi need a b) ↔ FiberConstant pi need := by
  constructor
  · intro h a b hab
    by_cases hn : need a = need b
    · exact hn
    · exact absurd ⟨hab, hn⟩ (h a b)
  · intro h a b habs
    exact habs.2 (h a b habs.1)

/-! ## 2. Refinement order and the joint report -/

/-- `Refines p q`: `p` distinguishes at least everything `q` does
(`p` is finer, `q` is coarser). -/
def Refines {X : Type u} {R : Type v} {S : Type w} (p : X → R) (q : X → S) :
    Prop :=
  ∀ a b, p a = p b → q a = q b

theorem refines_refl {X : Type u} {R : Type v} (p : X → R) : Refines p p :=
  fun _ _ h => h

theorem refines_trans {X : Type u} {R : Type v} {S : Type w} {T : Type u}
    {p : X → R} {q : X → S} {r : X → T}
    (h₁ : Refines p q) (h₂ : Refines q r) : Refines p r :=
  fun a b h => h₂ a b (h₁ a b h)

/-- Postprocessing a report coarsens it. -/
theorem refines_postprocess {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (g : R → S) : Refines p (g ∘ p) :=
  fun _ _ h => congrArg g h

/-- Component recovery, left: the joint report refines its first
coordinate. Derived from the owner's `Aleph.Refinement.joint_eq_iff`
(the joint report itself is `Aleph.Refinement.Joint`; no local copy). -/
theorem joint_refines_left {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (q : X → S) : Refines (Aleph.Refinement.Joint p q) p :=
  fun a b h => (Aleph.Refinement.joint_eq_iff p q a b).mp h |>.1

/-- Component recovery, right. -/
theorem joint_refines_right {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (q : X → S) : Refines (Aleph.Refinement.Joint p q) q :=
  fun a b h => (Aleph.Refinement.joint_eq_iff p q a b).mp h |>.2

/-- Direction check: the joint report is the *least* distinguishing
common refinement -- every common refinement refines it. It is not the
greatest: the identity-style report `fun x => x` also refines both and
is strictly finer in general. -/
theorem refines_joint_of_refines_both {X : Type u} {R : Type v} {S : Type w}
    {T : Type u} {p : X → R} {q : X → S} {r : X → T}
    (hp : Refines r p) (hq : Refines r q) :
    Refines r (Aleph.Refinement.Joint p q) :=
  fun a b h =>
    (Aleph.Refinement.joint_eq_iff p q a b).mpr ⟨hp a b h, hq a b h⟩

/-- Obstruction persists under coarsening: if `p` refines `q` and the
demand is obstructed at the finer report, it is obstructed at the
coarser one, at the same pair. -/
theorem obstruction_of_refines {X : Type u} {R : Type v} {S : Type w}
    {Q : Type u} {p : X → R} {q : X → S} {need : X → Q}
    (href : Refines p q) {a b : X} (h : O p need a b) : O q need a b :=
  ⟨href a b h.1, h.2⟩

/-- Factorization is monotone under refinement: a demand decodable from
a coarser report is decodable from any finer report (nonempty demand
type for the bridge; fiber constancy itself needs no hypothesis). -/
theorem fiberConstant_of_refines {X : Type u} {R : Type v} {S : Type w}
    {Q : Type u} {p : X → R} {q : X → S} {need : X → Q}
    (href : Refines p q) (h : FiberConstant q need) :
    FiberConstant p need :=
  fun a b hab => h a b (href a b hab)

theorem factors_of_refines {X : Type u} {R : Type v} {S : Type w}
    {Q : Type u} [Nonempty Q] {p : X → R} {q : X → S} {need : X → Q}
    (href : Refines p q) (h : Factors q need) : Factors p need :=
  factors_of_fiberConstant
    (fiberConstant_of_refines href (fiberConstant_of_factors h))

/-- Refinement can destroy an obstruction (the converse of
`obstruction_of_refines` is false): the constant report on `Bool`
obstructs the identity demand, its refinement by the identity report
does not. Positive-detection pair for the checker below. -/
theorem refinement_destroys_obstruction :
    O (fun _ : Bool => ()) id false true
      ∧ ¬ O (id : Bool → Bool) id false true
      ∧ Factors (id : Bool → Bool) id := by
  refine ⟨⟨rfl, by decide⟩, ?_, ⟨id, fun _ => rfl⟩⟩
  rintro ⟨h, -⟩
  cases h

/-- Joint repair: pairing the report with the demand itself always
removes the obstruction: this is the second component of the owner's
`Aleph.Refinement.joint_adequate`, restated in `Factors` form.
(Fiber-constancy form is also owned by
`ReportFiberDescent.joint_report_sufficient` outside Aleph.) -/
theorem factors_joint_demand {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    Factors (Aleph.Refinement.Joint pi need) need :=
  (Aleph.Refinement.joint_adequate pi need).2

/-! ## 3. Decidable finite obstruction checker -/

/-- Exhaustive obstruction search over a listed carrier. Returns `true`
iff some listed pair is obstructed. -/
def obstructionIn {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (pi : X → R) (need : X → Q)
    (l : List X) : Bool :=
  l.any fun a => l.any fun b => decide (pi a = pi b ∧ need a ≠ need b)

/-- Constructive `List.any` elimination (round 3): proved by list
induction instead of `List.any_eq_true`, whose core proof carries
`propext`/`Quot.sound`. The detector calculus is decidable finite
computation and should carry no axioms. -/
private theorem exists_mem_of_any_eq_true {α : Type u} {g : α → Bool} :
    ∀ {l : List α}, l.any g = true → ∃ a ∈ l, g a = true
  | [], h => by cases h
  | a :: t, h => by
    rw [List.any_cons] at h
    cases hga : g a with
    | true => exact ⟨a, List.mem_cons_self, hga⟩
    | false =>
      rw [hga] at h
      obtain ⟨b, hb, hgb⟩ := exists_mem_of_any_eq_true h
      exact ⟨b, List.mem_cons_of_mem a hb, hgb⟩

/-- Constructive `List.any` introduction, companion to the above. -/
private theorem any_eq_true_of_mem {α : Type u} {g : α → Bool} :
    ∀ {l : List α} {a : α}, a ∈ l → g a = true → l.any g = true
  | [], _, ha, _ => by cases ha
  | b :: t, a, ha, hga => by
    rw [List.any_cons]
    cases ha with
    | head _ => rw [hga]; rfl
    | tail _ ht => rw [any_eq_true_of_mem ht hga]; cases g b <;> rfl

theorem obstructionIn_sound {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {pi : X → R} {need : X → Q}
    {l : List X} (h : obstructionIn pi need l = true) :
    ∃ a ∈ l, ∃ b ∈ l, O pi need a b := by
  obtain ⟨a, ha, h⟩ := exists_mem_of_any_eq_true h
  obtain ⟨b, hb, h⟩ := exists_mem_of_any_eq_true h
  exact ⟨a, ha, b, hb, (of_decide_eq_true h : pi a = pi b ∧ need a ≠ need b)⟩

theorem obstructionIn_complete {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] {pi : X → R} {need : X → Q}
    {l : List X} {a b : X} (ha : a ∈ l) (hb : b ∈ l)
    (h : O pi need a b) : obstructionIn pi need l = true :=
  any_eq_true_of_mem ha (any_eq_true_of_mem hb (decide_eq_true (show pi a = pi b ∧ need a ≠ need b from h)))

/-- Checker-clean on a list covering the carrier gives fiber constancy,
hence (nonempty demand) a decoder. -/
theorem factors_of_obstructionIn_false {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] [Nonempty Q]
    {pi : X → R} {need : X → Q} {l : List X}
    (hcover : ∀ a, a ∈ l) (h : obstructionIn pi need l = false) :
    Factors pi need := by
  apply factors_of_fiberConstant
  rw [← no_obstruction_iff_fiberConstant]
  intro a b habs
  have := obstructionIn_complete (hcover a) (hcover b) habs
  rw [h] at this
  cases this

/-- Positive detection: the checker fires on the stop-bit collision
(constant report, identity demand on `Bool`). -/
theorem obstructionIn_stop_bit :
    obstructionIn (fun _ : Bool => ()) id [false, true] = true := by
  decide

/-- Negative case: the checker is clean for the identity report. -/
theorem obstructionIn_identity_clean :
    obstructionIn (id : Bool → Bool) id [false, true] = false := by
  decide

/-! ## 4. Stop-bit pigeonhole -/

/-- A report into a strictly smaller finite type collides: some pair
shares a report value. This is a wrapper of the owner's constructive
`Aleph.ReportCapacity.fin_pigeonhole`
(`0.1.5.0.0.ReportCapacity`), whose statement is exactly this; no
local reproof and no `Classical` argument. Axiom footprint:
`fin_pigeonhole` depends on `propext` only (checked by `#print
axioms` in the audit below), despite its docstring claiming
`0 propext`. -/
theorem exists_collision_of_report_fin_succ {n : Nat}
    (pi : Fin (n + 1) → Fin n) :
    ∃ a b : Fin (n + 1), a ≠ b ∧ pi a = pi b :=
  Aleph.ReportCapacity.fin_pigeonhole pi

/-- Stop-bit form: any injective demand on `Fin (n+1)` is obstructed by
any report into `Fin n`, hence does not factor through it. -/
theorem stop_bit_obstruction {n : Nat} {Q : Type u}
    (pi : Fin (n + 1) → Fin n) (need : Fin (n + 1) → Q)
    (hinj : ∀ a b, need a = need b → a = b) :
    ∃ a b, O pi need a b ∧ ¬ Factors pi need := by
  obtain ⟨a, b, hne, hpi⟩ := exists_collision_of_report_fin_succ pi
  have hneed : need a ≠ need b := fun h => hne (hinj a b h)
  exact ⟨a, b, ⟨hpi, hneed⟩, O_blocks_factors pi need ⟨hpi, hneed⟩⟩

/-- Sharpness boundary: at equal size the identity report factors the
identity demand, so `n + 1 → n` cannot be improved to `n → n`. -/
theorem stop_bit_sharp (n : Nat) :
    Factors (id : Fin n → Fin n) id :=
  ⟨id, fun _ => rfl⟩

/-- Degenerate boundary: `Fin 1 → Fin 0` has no report at all, and the
pigeonhole statement at `n = 0` is vacuous for want of a report; the
first real collision is `Fin 2 → Fin 1` (constant report). -/
theorem stop_bit_first_collision :
    ∃ a b : Fin 2, O (fun _ : Fin 2 => (0 : Fin 1)) id a b := by
  exact ⟨0, 1, rfl, by decide⟩

/-! ## 5. Composition calculus and the one-bit refusal -/

/-- Kernel-intersection form of the joint report: two source cases agree
on the joint report iff they agree on each component. This is the
owner's `Aleph.Refinement.joint_eq_iff`, restated under this module's
name for the composition calculus below; no separate proof. -/
theorem joint_eq_iff {X : Type u} {R : Type v} {S : Type w}
    (p : X → R) (q : X → S) (a b : X) :
    Aleph.Refinement.Joint p q a = Aleph.Refinement.Joint p q b
      ↔ p a = p b ∧ q a = q b :=
  Aleph.Refinement.joint_eq_iff p q a b

/-- Demand post-composition: decoding `need` decodes any function of it. -/
theorem factors_postcompose_demand {X : Type u} {R : Type v} {Q : Type w}
    {Q' : Type u} {pi : X → R} {need : X → Q} (g : Q → Q')
    (h : Factors pi need) : Factors pi (g ∘ need) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨g ∘ d, fun a => congrArg g (hd a)⟩

/-- Report post-composition, sound direction: if the demand decodes from
a coarsened report it decodes from the original. The converse is false
(`refinement_destroys_obstruction`). -/
theorem factors_of_postcompose_report {X : Type u} {R : Type v} {S : Type w}
    {Q : Type u} {pi : X → R} {need : X → Q} (g : R → S)
    (h : Factors (g ∘ pi) need) : Factors pi need := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d ∘ g, hd⟩

/-- One-bit refusal (boundary check): no single Bool side record repairs
the constant report on a three-element carrier with identity demand.
Naive "one extra bit always suffices" is false; the stop-bit pigeonhole
is the general statement. -/
theorem one_bit_side_insufficient (side : Fin 3 → Bool) :
    ¬ Factors (Aleph.Refinement.Joint (fun _ : Fin 3 => ()) side) id := by
  intro h
  have hfc : FiberConstant (Aleph.Refinement.Joint (fun _ : Fin 3 => ()) side) id :=
    fiberConstant_of_factors h
  let pi2 : Fin 3 → Fin 2 := fun x => ⟨(side x).toNat, by
    cases side x <;> decide⟩
  obtain ⟨a, b, hne, hpi⟩ := exists_collision_of_report_fin_succ pi2
  have hside : side a = side b := by
    have : (side a).toNat = (side b).toNat := congrArg Fin.val hpi
    cases ha : side a <;> cases hb : side b <;> simp_all
  exact hne (hfc a b ((joint_eq_iff _ _ a b).mpr ⟨rfl, hside⟩))

/-! ## 6. Transformation descent (110 Thm 1, corrected) and report
sufficiency direction (130, corrected)

Round-2 remediation. Owner check: `TransformationDescent` owns
`Descends p t := Factors p (p ∘ t)`, `Adequate p t := FiberConstant
p (p ∘ t)`, `descends_implies_adequate`, and the quotient form
`adequate_iff_quotient`; it does not state the total-map existence
iff with no inhabitedness hypothesis, nor any uniqueness
characterization. That residue is built here, in `Factors` /
`FiberConstant` vocabulary so it bridges to the owner by definition.

Manuscript check (110, fetched): Theorem 1 states existence iff the
fiber law, and "`T̄` is unique on the image of `p`, and unique on
all of `M` exactly when `p` is surjective." The existence half is
correct, including the empty carrier. The uniqueness half is false
as stated: `X = Empty`, `M = Unit` has a unique descended map
although `p` is not surjective (`descent_unique_empty_unit` below).
Correct characterization, assuming the fiber law:
unique descent ↔ `Surjective p ∨ Subsingleton M`
(`descent_unique_iff`). The manuscript is not edited; the ledger
records the correction. -/

/-- Existence half of 110 Theorem 1, no inhabitedness hypothesis:
a total descended map exists iff the fiber law holds. Unlike general
demand factorization (`FiberWidth` exact boundary), the codomain
here is the report type itself, so the identity extends the decoder
off the realized image and no default value is needed. -/
theorem exists_descent_iff_fiber_law {X : Type u} {M : Type v}
    (p : X → M) (T : X → X) :
    (∃ Tbar : M → M, ∀ x, Tbar (p x) = p (T x))
      ↔ ∀ a b, p a = p b → p (T a) = p (T b) := by
  constructor
  · rintro ⟨Tbar, h⟩ a b hab
    rw [← h a, ← h b, hab]
  · intro h
    classical
    refine ⟨fun m => if hm : ∃ x, p x = m then p (T (Classical.choose hm))
      else m, ?_⟩
    intro x
    have hx : ∃ y, p y = p x := ⟨x, rfl⟩
    show (if hm : ∃ y, p y = p x then p (T (Classical.choose hm)) else p x)
      = p (T x)
    rw [dif_pos hx]
    exact h _ x (Classical.choose_spec hx)

/-- Uniqueness of the descended map, as a predicate: any two total
descended maps are equal. (Existence is separate:
`exists_descent_iff_fiber_law`.) -/
def UniqueDescent {X : Type u} {M : Type v} (p : X → M) (T : X → X) :
    Prop :=
  ∀ T₁ T₂ : M → M, (∀ x, T₁ (p x) = p (T x)) →
    (∀ x, T₂ (p x) = p (T x)) → T₁ = T₂

/-- Corrected uniqueness characterization for 110 Theorem 1.
Assuming the fiber law (so a descended map exists), uniqueness on
all of `M` holds iff `p` is surjective or `M` is a subsingleton.
The manuscript's "exactly when `p` is surjective" omits the
subsingleton case. Forward: if `p` is not surjective and `M` has
two distinct values, modify a descended map at an unrealized report
value to a value different from its current one. -/
theorem descent_unique_iff {X : Type u} {M : Type v}
    {p : X → M} {T : X → X}
    (hlaw : ∀ a b, p a = p b → p (T a) = p (T b)) :
    UniqueDescent p T ↔ Function.Surjective p ∨ Subsingleton M := by
  classical
  constructor
  · intro huniq
    by_cases hsurj : Function.Surjective p
    · exact Or.inl hsurj
    · right
      obtain ⟨m₀, hm₀⟩ : ∃ m, ∀ x, p x ≠ m := by
        apply Classical.byContradiction
        intro hcon
        apply hsurj
        intro m
        apply Classical.byContradiction
        intro hm
        exact hcon ⟨m, fun x hpx => hm ⟨x, hpx⟩⟩
      obtain ⟨Tbar, hTbar⟩ := (exists_descent_iff_fiber_law p T).mpr hlaw
      constructor
      intro a b
      by_cases ha : a = Tbar m₀
      · -- modify at m₀ to b; uniqueness forces b = Tbar m₀ = a
        have hmod : (fun m => if m = m₀ then b else Tbar m) = Tbar := by
          apply huniq
          · intro x
            show (if p x = m₀ then b else Tbar (p x)) = p (T x)
            rw [if_neg (hm₀ x)]
            exact hTbar x
          · exact hTbar
        have := congrFun hmod m₀
        rw [if_pos rfl] at this
        rw [ha, this]
      · -- modify at m₀ to a; uniqueness forces a = Tbar m₀, contradiction
        -- unless a = b already handled by symmetry of the same argument
        have hmod : (fun m => if m = m₀ then a else Tbar m) = Tbar := by
          apply huniq
          · intro x
            show (if p x = m₀ then a else Tbar (p x)) = p (T x)
            rw [if_neg (hm₀ x)]
            exact hTbar x
          · exact hTbar
        have := congrFun hmod m₀
        rw [if_pos rfl] at this
        exact absurd this ha
  · rintro (hsurj | hsub) T₁ T₂ h₁ h₂
    · funext m
      obtain ⟨x, hx⟩ := hsurj m
      rw [← hx, h₁ x, h₂ x]
    · haveI := hsub
      funext m
      exact Subsingleton.elim _ _

/-- Counterexample to the manuscript's uniqueness claim as stated:
empty carrier, unit report type. The descended map is unique
(there is one map `Unit → Unit`) although `p` is not surjective.
This is the degenerate case the corrected characterization
(`descent_unique_iff`, subsingleton disjunct) accounts for. -/
theorem descent_unique_empty_unit :
    UniqueDescent (fun e : Empty => ()) (fun e : Empty => e)
      ∧ ¬ Function.Surjective (fun _e : Empty => ()) := by
  constructor
  · intro T₁ T₂ _ _
    funext m
    cases m
    cases T₁ () <;> cases T₂ () <;> rfl
  · intro hsurj
    obtain ⟨x, -⟩ := hsurj ()
    exact x.elim

/-- Positive-detection companion: with two report values and an
unrealized one, uniqueness genuinely fails. `X = Unit`,
`M = Bool`, `p = const true`, `T = id`: descended maps may send
`false` anywhere. -/
theorem descent_not_unique_unrealized :
    ¬ UniqueDescent (fun _ : Unit => true) (id : Unit → Unit) := by
  intro huniq
  have h := huniq id (fun _ => true) (fun _ => rfl) (fun _ => rfl)
  have := congrFun h false
  cases this

/-! ### Report sufficiency: direction correction (130)

Manuscript check (130, fetched): "the disposition map itself is
the coarsest sufficient report: a sufficient report must be
constant within each answer class, and four distinct answers are
realized." The explanatory condition reverses the implication.
Sufficiency is `ker p ⊆ ker q` (`p a = p b → q a = q b`, i.e.
`Refines p q` in §2's vocabulary: `p` finer than `q`); constancy
within answer classes is `ker q ⊆ ker p`, the no-extra-distinctions
condition. The minimum-width conclusion for the four-machine
fixture is unchanged; only the stated reason is corrected. The
ledger records the correction; the manuscript is not edited. -/

/-- Sufficiency of a report for a demand is exactly refinement:
`ker p ⊆ ker q`. Direction checked against §2: `Refines p q`
means `p` distinguishes at least everything `q` does. -/
theorem sufficient_iff_refines {X : Type u} {R : Type v} {Q : Type w}
    (p : X → R) (q : X → Q) :
    FiberConstant p q ↔ Refines p q :=
  Iff.rfl

/-- Minimally distinguishing sufficient report: sufficient and no
extra distinctions, i.e. kernel equality. The disposition map in
130 is coarsest sufficient because its kernel equals the demand
kernel, not because sufficient reports are constant within answer
classes. -/
theorem minimally_sufficient_iff_kernel_eq {X : Type u} {R : Type v}
    {Q : Type w} (p : X → R) (q : X → Q) :
    (FiberConstant p q ∧ Refines q p)
      ↔ ∀ a b, p a = p b ↔ q a = q b :=
  ⟨fun h a b => ⟨h.1 a b, h.2 a b⟩, fun h => ⟨fun a b => (h a b).mp,
    fun a b => (h a b).mpr⟩⟩

/-- Counterexample to the manuscript's stated condition: identity
report on `Fin 3`, demand `q = (0, 0, 1)`. The report is sufficient
but distinguishes `0` from `1`, which lie in the same answer class;
so a sufficient report need not be constant within answer classes
(`¬ Refines q p`). -/
theorem sufficient_not_constant_within_answer_classes :
    FiberConstant (id : Fin 3 → Fin 3)
        (fun x : Fin 3 => if x = 2 then 1 else 0)
      ∧ ¬ Refines (fun x : Fin 3 => if x = 2 then (1 : Fin 2) else 0)
          (id : Fin 3 → Fin 3) := by
  constructor
  · intro a b hab
    have h : a = b := hab
    rw [h]
  · intro h
    have := h 0 1 (by decide)
    cases this



/-! ## 5. Joint Schur residual: separate redundancy is not joint

Finite scalar-entry form of the Track D CM-P-03 hidden-null example
(`atlas/papers/006_quantum_mechanics_and_gravity/000_general_relativity/docs/two_ships/paper.md`): retained table
`diag(9, 16)`, cross-vectors `(9, 16)` and `(9, -16)`, diagonal entries
`25`, recorded cross-entry `-6` against the joint-redundancy prediction
`-7`. The quotients in `uᵀ diag(9,16)⁻¹ u = 81/9 + 256/16` are entered
through the exact integer identities `81 = 9 * 9` and `256 = 16 * 16`,
so the diagonal residuals are `25 - (9 + 16) = 0` and the cross-residual
is `-6 - (9 - 16) = 1`. No rational division, matrix type, Gram
realization, Schur-complement congruence, or signature claim is
formalized; those stay Terms of the paper statement. The boundary case
is the predicted cross-entry `-7`, whose cross-residual is `0`.

PSD companion (Track D repair): separate admissibility of the two
diagonal residuals does not give joint realizability. If the scalar
form `a * x * x + 2 * r * x * y + c * y * y` is nonnegative on every
integer pair (the scalar PSD condition, checked on integer pairs
only -- a weaker hypothesis than nonnegativity on all rational or
real pairs, and already enough to force the conclusion) and one
diagonal entry vanishes, then the cross-entry vanishes. Applied to
the residual block with both diagonal entries `0`, a nonzero
cross-residual is therefore not PSD. This is the scalar-entry shadow
of "a PSD block with a zero diagonal entry has zero row/column";
no matrix or Gram type, and no rational/real PSD theory, is stated.
-/

/-- A `2 × 2` residual block with zero diagonal entries and nonzero
cross-residual `δ` (scalar entries `0, δ, δ, 0`) has negative
determinant `0 * 0 - δ * δ`, and its scalar form `2 * δ * x * y` is
indefinite: neither everywhere nonnegative nor everywhere
nonpositive. Zero diagonal residuals therefore do not certify joint
redundancy when the cross-residual is nonzero. -/
theorem joint_schur_residual_zero_diag_obstruction (δ : Int) (hδ : δ ≠ 0) :
    (0 * 0 - δ * δ : Int) < 0 ∧
    ¬ (∀ x y : Int, 0 ≤ 2 * δ * x * y) ∧
    ¬ (∀ x y : Int, 2 * δ * x * y ≤ 0) := by
  have hpos : 0 < δ * δ := by
    rcases Int.lt_or_gt_of_ne hδ with h | h
    · exact Int.mul_pos_of_neg_of_neg h h
    · exact Int.mul_pos h h
  refine ⟨by omega, ?_, ?_⟩ <;> intro h
  · have h1 := h 1 1
    have h2 := h 1 (-1)
    omega
  · have h1 := h 1 1
    have h2 := h 1 (-1)
    omega

/-- CM-P-03 concrete entries: both diagonal Schur residuals vanish,
the cross-residual is `1`, the joint residual determinant is `-1`,
the form takes values `2` and `-2`, and the boundary cross-entry `-7`
(predicted by joint redundancy) would give cross-residual `0`. -/
theorem cm_p_03_joint_schur_residual :
    (81 : Int) = 9 * 9 ∧ (256 : Int) = 16 * 16 ∧
    25 - (9 + 16) = 0 ∧
    -6 - (9 - 16) = 1 ∧
    (0 * 0 - 1 * 1 : Int) = -1 ∧
    2 * 1 * 1 * 1 = 2 ∧ 2 * 1 * 1 * (-1) = -2 ∧
    -7 - (9 - 16) = 0 := by
  decide

/-- PSD companion, left diagonal: if the scalar form
`a * x * x + 2 * r * x * y + c * y * y` is nonnegative on all integer
pairs and the left diagonal entry `a` is `0`, the cross-entry `r` is
`0`. Proof: at `y = 1` the form is `2 * r * x + c`; taking
`x = ±(c.natAbs + 1)` with the sign opposing `r` makes it negative
unless `r = 0`, since `|r| ≥ 1` for nonzero integer `r`. -/
theorem psd_zero_diag_forces_zero_cross {a c r : Int}
    (hpsd : ∀ x y : Int, 0 ≤ a * x * x + 2 * r * x * y + c * y * y)
    (ha : a = 0) : r = 0 := by
  by_cases hr : r = 0
  · exact hr
  · exfalso
    have hc : c ≤ (c.natAbs : Int) := Int.le_natAbs
    have hK : (0 : Int) ≤ (c.natAbs : Int) + 1 := by omega
    rcases Int.lt_or_gt_of_ne hr with hneg | hpos
    · -- `r ≤ -1`: evaluate at `(c.natAbs + 1, 1)`.
      have h := hpsd ((c.natAbs : Int) + 1) 1
      simp [ha] at h
      have hmul : r * ((c.natAbs : Int) + 1) ≤ -((c.natAbs : Int) + 1) := by
        have hle := Int.mul_le_mul_of_nonneg_right (a := r) (b := -1)
          (c := (c.natAbs : Int) + 1) (by omega) hK
        simpa using hle
      rw [Int.mul_assoc] at h
      omega
    · -- `r ≥ 1`: evaluate at `(-(c.natAbs + 1), 1)`.
      have h := hpsd (-((c.natAbs : Int) + 1)) 1
      simp [ha] at h
      have hmul : (c.natAbs : Int) + 1 ≤ r * ((c.natAbs : Int) + 1) := by
        have hle := Int.mul_le_mul_of_nonneg_right (a := 1) (b := r)
          (c := (c.natAbs : Int) + 1) (by omega) hK
        simpa using hle
      rw [Int.mul_neg, Int.mul_assoc] at h
      omega

/-- PSD companion, right diagonal (symmetric form): nonnegativity on
all integer pairs with the right diagonal entry `c = 0` likewise
forces the cross-entry `r = 0`; proved by symmetry from the left-diagonal theorem (exchange `x ↔ y`, `a ↔ c`). -/
theorem psd_zero_diag_right_forces_zero_cross {a c r : Int}
    (hpsd : ∀ x y : Int, 0 ≤ a * x * x + 2 * r * x * y + c * y * y)
    (hc : c = 0) : r = 0 := by
  -- Symmetry: exchange `x ↔ y` and `a ↔ c`, reducing to the left
  -- diagonal theorem `psd_zero_diag_forces_zero_cross`.
  refine psd_zero_diag_forces_zero_cross (a := c) (c := a) ?_ hc
  intro x y
  have h := hpsd y x
  have hcross : 2 * r * x * y = 2 * r * y * x := by
    rw [Int.mul_assoc (2 * r) x y, Int.mul_comm x y, ← Int.mul_assoc]
  rw [hcross]
  omega

/-- Joint residual block, PSD direction: if the zero-diagonal
residual form `2 * r * x * y` (scalar entries `0, r, r, 0`) is
nonnegative on all integer pairs, the cross-residual `r` is `0`.
Separate (diagonal) redundancy therefore does not certify joint
realizability: joint PSD is exactly what forces the cross-term. -/
theorem joint_residual_psd_forces_zero_cross {r : Int}
    (hpsd : ∀ x y : Int, 0 ≤ 0 * x * x + 2 * r * x * y + 0 * y * y) :
    r = 0 :=
  psd_zero_diag_forces_zero_cross hpsd rfl

/-- Joint residual block, contrapositive: a zero-diagonal residual
with nonzero cross-residual `r` is not PSD -- its scalar form is not
nonnegative on all integer pairs, so it is not jointly
Euclidean-realizable as a Gram/Schur residual, even though each
diagonal residual vanishes separately. -/
theorem joint_residual_not_psd_of_cross_ne_zero {r : Int} (hr : r ≠ 0) :
    ¬ (∀ x y : Int, 0 ≤ 0 * x * x + 2 * r * x * y + 0 * y * y) :=
  fun h => hr (joint_residual_psd_forces_zero_cross h)

/-! ## Axiom audit (complete)

`#print axioms` for every public theorem in this file (42 theorems;
the 2 private `List.any` helpers are audited in the same capture).
Output captured in `Discovery/ProjectionObstruction/TRACK_D_AXIOM_AUDIT.txt`.
-/

#print axioms fiberConstant_of_factors
#print axioms factors_of_fiberConstant
#print axioms factors_iff_fiberConstant
#print axioms fiberConstant_not_factors_empty_demand
#print axioms no_obstruction_iff_fiberConstant
#print axioms refines_refl
#print axioms refines_trans
#print axioms refines_postprocess
#print axioms joint_refines_left
#print axioms joint_refines_right
#print axioms refines_joint_of_refines_both
#print axioms obstruction_of_refines
#print axioms fiberConstant_of_refines
#print axioms factors_of_refines
#print axioms refinement_destroys_obstruction
#print axioms factors_joint_demand
#print axioms obstructionIn_sound
#print axioms obstructionIn_complete
#print axioms factors_of_obstructionIn_false
#print axioms obstructionIn_stop_bit
#print axioms obstructionIn_identity_clean
#print axioms exists_collision_of_report_fin_succ
#print axioms stop_bit_obstruction
#print axioms stop_bit_sharp
#print axioms stop_bit_first_collision
#print axioms joint_eq_iff
#print axioms factors_postcompose_demand
#print axioms factors_of_postcompose_report
#print axioms one_bit_side_insufficient

#print axioms exists_descent_iff_fiber_law

#print axioms descent_unique_iff

#print axioms descent_unique_empty_unit

#print axioms descent_not_unique_unrealized

#print axioms sufficient_iff_refines

#print axioms minimally_sufficient_iff_kernel_eq

#print axioms sufficient_not_constant_within_answer_classes

#print axioms joint_schur_residual_zero_diag_obstruction
#print axioms cm_p_03_joint_schur_residual
#print axioms psd_zero_diag_forces_zero_cross
#print axioms psd_zero_diag_right_forces_zero_cross
#print axioms joint_residual_psd_forces_zero_cross
#print axioms joint_residual_not_psd_of_cross_ne_zero


/-! ## Surjective presentation descent, section factorization, retraction defect

Migrated from `One/8.0.WitnessedDifference.lean` (PR #1584 census):
the surjective-hypothesis descent iff (incomparable with the
`[Nonempty Q]` form above; classical total descent), factor uniqueness
on the whole presentation type under surjectivity, explicitly supplied
section factorization, and the retraction-defect package were absent
from this canonical owner. Choice-free realized-quotient descent remains
`Aleph.Obstruction.realized_fiber_decode_iff`; uniqueness here is on
the entire report type only under surjectivity. -/

theorem function_descends_iff_fiber_constant
    {State Presentation Output : Type _}
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present) :
    Factors present target ↔ FiberConstant present target := by
  constructor
  · rintro ⟨descended, hagree⟩ left right hsame
    rw [← hagree left, ← hagree right, hsame]
  · intro hfiber
    let preimage (value : Presentation) : State :=
      Classical.choose (hsurjective value)
    have hpreimage (value : Presentation) : present (preimage value) = value :=
      Classical.choose_spec (hsurjective value)
    refine ⟨fun value => target (preimage value), ?_⟩
    intro state
    exact hfiber _ _ (hpreimage (present state))

section PresentationObstruction

variable {State Presentation Output : Type _}

/-- An empty `O` obstruction predicate is fiber constancy. -/
theorem obstruction_empty_iff_fiber_constant
    (present : State → Presentation) (target : State → Output) :
    (¬ ∃ x y, O present target x y) ↔
      FiberConstant present target := by
  constructor
  · intro hempty left right hsame
    exact Classical.byContradiction fun hne => hempty ⟨left, right, hsame, hne⟩
  · rintro hfiber ⟨x, y, hsame, hne⟩
    exact hne (hfiber _ _ hsame)

/-- The obstruction set of pairs with equal presentation and unequal target is
empty exactly when the target factors through the surjective presentation. -/
theorem obstruction_empty_iff_factors
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present) :
    (¬ ∃ x y, O present target x y) ↔
      Factors present target := by
  rw [obstruction_empty_iff_fiber_constant,
    function_descends_iff_fiber_constant present target hsurjective]

/-- A factor through a surjective presentation is unique. -/
theorem factor_unique_of_surjective
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present)
    (first second : Presentation → Output)
    (hfirst : ∀ state, first (present state) = target state)
    (hsecond : ∀ state, second (present state) = target state) :
    first = second := by
  funext value
  obtain ⟨state, rfl⟩ := hsurjective value
  rw [hfirst state, hsecond state]

/-- For a section `i` of the presentation (`q ∘ i = id`), the target equals
`F ∘ i ∘ q` exactly when the obstruction set is empty. -/
theorem section_factorization_iff
    (present : State → Presentation) (target : State → Output)
    (sect : Presentation → State)
    (hsection : ∀ value, present (sect value) = value) :
    target = target ∘ sect ∘ present ↔
      ¬ ∃ x y, O present target x y := by
  rw [obstruction_empty_iff_fiber_constant]
  constructor
  · intro heq left right hsame
    have hleft := congrFun heq left
    have hright := congrFun heq right
    simp only [Function.comp] at hleft hright
    rw [hleft, hright, hsame]
  · intro hfiber
    funext state
    simp only [Function.comp]
    exact (hfiber _ _ (hsection (present state))).symm

/-- If the target equals `F ∘ i ∘ q` for one section `i`, the equality holds
for every section. -/
theorem section_factorization_all_sections
    (present : State → Presentation) (target : State → Output)
    (sect : Presentation → State)
    (hsection : ∀ value, present (sect value) = value)
    (heq : target = target ∘ sect ∘ present) :
    ∀ other : Presentation → State,
      (∀ value, present (other value) = value) →
        target = target ∘ other ∘ present := by
  intro other hother
  have hempty := (section_factorization_iff present target sect hsection).mp heq
  exact (section_factorization_iff present target other hother).mpr hempty

/-- The presentation-descent signature for a surjective presentation `q` and
a target `F`. -/
theorem presentation_descent_signature
    (present : State → Presentation) (target : State → Output)
    (hsurjective : Function.Surjective present) :
    ((¬ ∃ x y, O present target x y) ↔
        Factors present target)
      ∧ (∀ first second : Presentation → Output,
          (∀ state, first (present state) = target state) →
          (∀ state, second (present state) = target state) →
            first = second)
      ∧ (∀ sect : Presentation → State,
          (∀ value, present (sect value) = value) →
            (target = target ∘ sect ∘ present ↔
              ¬ ∃ x y, O present target x y))
      ∧ ((¬ ∃ x y, O present target x y) →
          ∀ sect : Presentation → State,
            (∀ value, present (sect value) = value) →
              target = target ∘ sect ∘ present) := by
  refine ⟨obstruction_empty_iff_factors present target hsurjective,
    factor_unique_of_surjective present target hsurjective,
    fun sect hsection => section_factorization_iff present target sect hsection,
    ?_⟩
  intro hempty sect hsection
  exact (section_factorization_iff present target sect hsection).mpr hempty

end PresentationObstruction

section RetractionDefect

variable {C D : Type _}

/-- The retraction defect `ε = 1 - i ∘ r`, pointwise. -/
def retractionDefect [Sub C] (incl : D → C) (retr : C → D) (x : C) : C :=
  x - incl (retr x)

/-- The retraction defect commutes with the differential. -/
theorem retraction_defect_commutes [Sub C]
    (d : C → C) (dD : D → D) (incl : D → C) (retr : C → D)
    (d_sub : ∀ x y, d (x - y) = d x - d y)
    (d_incl : ∀ z, d (incl z) = incl (dD z))
    (dD_retr : ∀ x, dD (retr x) = retr (d x))
    (x : C) :
    d (x - incl (retr x)) = d x - incl (retr (d x)) := by
  rw [d_sub, d_incl, dD_retr]

/-- The function form of `retraction_defect_commutes`: `d ∘ ε = ε ∘ d`. -/
theorem retraction_defect_comp_eq [Sub C]
    (d : C → C) (dD : D → D) (incl : D → C) (retr : C → D)
    (d_sub : ∀ x y, d (x - y) = d x - d y)
    (d_incl : ∀ z, d (incl z) = incl (dD z))
    (dD_retr : ∀ x, dD (retr x) = retr (d x)) :
    d ∘ retractionDefect incl retr = retractionDefect incl retr ∘ d := by
  funext x
  exact retraction_defect_commutes d dD incl retr d_sub d_incl dD_retr x

/-- When `r ∘ i` is the identity, `i ∘ r` is idempotent. -/
theorem ir_idempotent (incl : D → C) (retr : C → D)
    (hretract : ∀ z, retr (incl z) = z) :
    (incl ∘ retr) ∘ (incl ∘ retr) = incl ∘ retr := by
  funext x
  simp only [Function.comp, hretract]

end RetractionDefect


#print axioms function_descends_iff_fiber_constant
#print axioms factor_unique_of_surjective
#print axioms section_factorization_iff
#print axioms section_factorization_all_sections
#print axioms presentation_descent_signature
#print axioms retraction_defect_comp_eq
#print axioms ir_idempotent

end Aleph.Discovery.FiberDescent

/-! ## Public theorem axiom census -/

#print axioms Aleph.Discovery.FiberDescent.obstruction_empty_iff_factors
#print axioms Aleph.Discovery.FiberDescent.obstruction_empty_iff_fiber_constant
#print axioms Aleph.Discovery.FiberDescent.retraction_defect_commutes
