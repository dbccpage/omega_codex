import Aleph.Discovery.FiberDescent

/-!
# Aleph.Discovery.FiberWidth

AuthorityEffect: None.

Piece 2 of the piece-by-piece expansion of `Aleph.Discovery` from
`atlas/papers/003_projection_obstruction` (papers 110 set-theoretic fiber
descent and 130 stop-bit fiber collisions), base
`cf80c893245e0de65906f4d519d406d766444569`.

Fence, stated before any claim: the 110/130 manuscript bodies were not
fetched in this piece. A GitHub HTTP 429 hard stop hit while listing
paper 080, after top-level listings for 110 and 130 were obtained
(110: `README.md` + `set_theoretic_fiber_descent.md`, 8,618 B, no code;
130: `README.md` + `stop_bit_fiber_collisions.md`, 5,657 B, + `code/`).
This module is therefore a **reconstruction** of the finite fiber-width /
collision-counting residue identified by piece 1's owner recovery
(`ProjectionObstruction/OWNER_RECOVERY.md` §4.2, §4.3, §4.5), not a
transcription of 110/130 statements. No theorem here is claimed to be a
theorem of those manuscripts as written.

Residue built (absent from the 39-file Aleph baseline recovered in
piece 1; "absent" means absent from that subset, not from all Aleph):

1. Realized-image bridges: the three presentations
   `Obstruction.RealizedReportFiber pi` (Quotient of ReportKernel),
   `InstitutionalReasoning.Image pi` (Quot), and the subtype image
   `{r // ∃ x, pi x = r}` are equivalent, and the decoder notions on
   them coincide with `Recoverable`. The total decoder `Factors`
   coincides with `Recoverable` exactly under the boundary condition
   `Nonempty R → Nonempty Q`
   (`factors_iff_recoverable_and_nonempty_of_nonempty_report`): a
   decoder on unrealized reports needs a demand value only when a
   report value exists at all. `Nonempty Q` (or `Nonempty X`, so
   `need` itself inhabits `Q`) is sufficient but not necessary --
   with `R` and `Q` both empty a total decoder exists vacuously
   (`factors_empty_report_empty_demand`). The empty-source /
   unit-report / empty-demand counterexample is exactly the case
   where the boundary condition fails (boundary check).
2. Side-code width: a side record repairs a report iff it separates
   every obstructed pair (kernel form, no inhabitedness hypothesis in
   `Recoverable` form). Necessity counting: a side code into `Fin k`
   that repairs must have `k` at least the number of distinct demand
   values in any single fiber (listed form). Constant-report width is
   exact: a repairing side code `Fin m → Fin k` for the identity
   demand exists iff `m ≤ k` (both directions; sharpness is the
   `m = k` case, refusal is `m = k + 1`, generalizing piece 1's
   one-bit refusal). One Bool side separates one named collision pair
   (local form); the global one-bit form is false (piece 1,
   `one_bit_side_insufficient`).
3. Collision counting: `collisionPairs` counts ordered obstructed
   pairs in a listed carrier; it is zero iff no listed pair is
   obstructed, positive iff piece 1's checker fires, and bounded by
   the square of the list length. Positive detection: constant report
   on `Bool` counts exactly 2; identity report counts 0.
4. Refinement order completion: antisymmetry up to kernel equality,
   `Factors p q ↔ Refines p q` (nonempty codomain), and the indexed
   joint report with its universal property and empty-family boundary
   (joint over `Empty` is constant, kernel total).

5. Four-machine stop-bit example (130, small mechanized instance):
   carrier `Machine` = completed/refused/cyclic/productive, stop bit
   `stopBit`, disposition demand `id`; two obstructed fibers, no
   factorization through the stop bit, one side bit making the joint
   report injective and factoring the disposition, and four realized
   values necessary for any injective report (via the width counting
   of item 2), sharp at `Fin 4`.

Terms: carrier, report, demand, side record, and listed carrier are
supplied. No analytic, quantum, stochastic, or continuum claim is
made. This module does not establish any statement of papers 110/130
beyond the finite statements proved here, and does not price or prove
witness-construction costs, undecidability transport, or any
analytic-Term claim in the campaign ledger.
-/

namespace Aleph.Discovery.FiberWidth

open Aleph.Obstruction
open InstitutionalReasoning
open Aleph.Discovery.FiberDescent

universe u v w t

/-! ## 1. Realized-image bridges -/

/-- The realized-report quotient is the subtype image: a realized
report is exactly a report value attained by some source case. -/
theorem realized_bijective_subtype {X : Type u} {R : Type v}
    (pi : X → R) :
    ∃ toFun : RealizedReportFiber pi → {r : R // ∃ x, pi x = r},
    ∃ invFun : {r : R // ∃ x, pi x = r} → RealizedReportFiber pi,
      Function.LeftInverse invFun toFun
        ∧ Function.RightInverse invFun toFun := by
  refine ⟨Quotient.lift (fun a => ⟨pi a, a, rfl⟩)
      (fun a b hab => Subtype.ext hab),
    fun s => Quotient.mk (ReportKernel pi) (Classical.choose s.2),
    ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ a =>
      apply Quotient.sound
      show pi (Classical.choose (⟨a, rfl⟩ : ∃ x, pi x = pi a)) = pi a
      exact Classical.choose_spec (⟨a, rfl⟩ : ∃ x, pi x = pi a)
  · intro s
    apply Subtype.ext
    show pi (Classical.choose s.2) = s.1
    exact Classical.choose_spec s.2

/-- The realized-report quotient (Quotient of the kernel setoid) is
the institutional image (Quot of the same relation). -/
theorem realized_bijective_image {X : Type u} {R : Type v}
    (pi : X → R) :
    ∃ toFun : RealizedReportFiber pi → InstitutionalReasoning.Image pi,
    ∃ invFun : InstitutionalReasoning.Image pi → RealizedReportFiber pi,
      Function.LeftInverse invFun toFun
        ∧ Function.RightInverse invFun toFun := by
  refine ⟨Quotient.lift (compress pi) (fun a b hab => Quot.sound hab),
    Quot.lift (Quotient.mk (ReportKernel pi))
      (fun a b hab => Quotient.sound hab), ?_, ?_⟩
  · intro q
    induction q using Quotient.inductionOn with
    | _ a => rfl
  · intro q
    induction q using Quot.inductionOn with
    | _ a => rfl

/-- Decoder on the realized quotient and institutional recoverability
are the same notion (both are fiber constancy, owned separately). -/
theorem recoverable_iff_realized_decode {X : Type u} {R : Type v}
    {Q : Type w} (pi : X → R) (need : X → Q) :
    Recoverable pi need ↔
      ∃ decode : RealizedReportFiber pi → Q,
        ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a := by
  rw [recoverable_iff_fiber_constant, realized_fiber_decode_iff]
  exact Iff.rfl

/-- Total decoder versus realized decoder: they coincide once a
default demand value exists for unrealized reports. -/
theorem factors_iff_recoverable_of_nonempty_demand {X : Type u}
    {R : Type v} {Q : Type w} [Nonempty Q] (pi : X → R) (need : X → Q) :
    Factors pi need ↔ Recoverable pi need := by
  rw [recoverable_iff_fiber_constant]
  exact factors_iff_fiberConstant pi need

/-- The default value can also come from the source: if `X` is
nonempty, `need x₀` inhabits `Q`, so no separate hypothesis on `Q`
is needed. Direction checked: nonempty source suffices; empty
source is exactly where it fails (next theorem). -/
theorem factors_iff_recoverable_of_nonempty_source {X : Type u}
    {R : Type v} {Q : Type w} [Nonempty X] (pi : X → R) (need : X → Q) :
    Factors pi need ↔ Recoverable pi need := by
  haveI : Nonempty Q := ⟨need (Classical.choice inferInstance)⟩
  exact factors_iff_recoverable_of_nonempty_demand pi need

/-- Boundary check: empty source, unit report, empty demand.
Recoverable holds vacuously (realized image is empty), but no total
decoder `Unit → Empty` exists. Here the report type `Unit` is
nonempty and the demand type `Empty` is empty, so the exact boundary
condition `Nonempty R → Nonempty Q` fails; some hypothesis is needed,
but `Nonempty Q` itself is only sufficient, not necessary (next
theorems). -/
theorem recoverable_not_factors_empty_demand :
    Recoverable (fun _ : Empty => ())
        (fun e : Empty => (Empty.elim e : Empty))
      ∧ ¬ Factors (fun _ : Empty => ())
        (fun e : Empty => (Empty.elim e : Empty)) := by
  constructor
  · rw [recoverable_iff_fiber_constant]
    intro a
    exact a.elim
  · rintro ⟨d, -⟩
    exact Empty.elim (d ())

/-- `Nonempty Q` is not necessary for a total decoder: with both the
report type and the demand type empty, the decoder `Empty → Empty`
exists vacuously, while `Nonempty Empty` is false. This is the case
the exact boundary below separates from
`recoverable_not_factors_empty_demand` (nonempty report, empty
demand), where no total decoder exists. -/
theorem factors_empty_report_empty_demand :
    Factors (id : Empty → Empty) id ∧ ¬ Nonempty Empty :=
  ⟨⟨id, fun e => e.elim⟩, fun ⟨e⟩ => e.elim⟩

/-- Exact total-decoder boundary (classical case split on
`Nonempty Q`): a total decoder exists iff the demand is recoverable
from the realized image and a demand value exists whenever a report
value exists at all. Forward: a total decoder restricts to the
realized image and maps any report value to a demand value.
Backward: if `Nonempty Q`, the default-value bridge applies; if not,
then `Nonempty R → Nonempty Q` forces `R` empty, so the decoder
`R → Q` exists vacuously. This subsumes the sufficient conditions
`Nonempty Q` and `Nonempty X` above and shows neither is necessary. -/
theorem factors_iff_recoverable_and_nonempty_of_nonempty_report
    {X : Type u} {R : Type v} {Q : Type w} (p : X → R) (q : X → Q) :
    Factors p q ↔ Recoverable p q ∧ (Nonempty R → Nonempty Q) := by
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨?_, fun ⟨r⟩ => ⟨d r⟩⟩
    rw [recoverable_iff_fiber_constant]
    exact fiberConstant_of_factors ⟨d, hd⟩
  · rintro ⟨hrec, hne⟩
    by_cases hQ : Nonempty Q
    · exact (factors_iff_recoverable_of_nonempty_demand p q).mpr hrec
    · refine ⟨fun r => ?_, fun a => ?_⟩
      · exact absurd (hne ⟨r⟩) hQ
      · exact absurd (hne ⟨p a⟩) hQ

/-! ## 2. Side-code width -/

/-- A side record repairs a report (realized-decoder form, no
inhabitedness hypothesis) iff it separates every pair the report
identifies but the demand distinguishes. This is the kernel form of
`side_recovery_iff`, restated for the joint report of piece 1. -/
theorem recoverable_joint_iff {X : Type u} {R : Type v} {S : Type w}
    {Q : Type t} (pi : X → R) (side : X → S) (need : X → Q) :
    Recoverable (Aleph.Refinement.Joint pi side) need ↔
      ∀ a b, pi a = pi b → side a = side b → need a = need b := by
  rw [recoverable_iff_fiber_constant]
  constructor
  · intro h a b hpi hside
    exact h a b ((Aleph.Refinement.joint_eq_iff pi side a b).mpr ⟨hpi, hside⟩)
  · intro h a b hab
    exact h a b ((Aleph.Refinement.joint_eq_iff pi side a b).mp hab).1
      ((Aleph.Refinement.joint_eq_iff pi side a b).mp hab).2

/-- Total-decoder form of the same criterion (nonempty demand). -/
theorem factors_joint_iff {X : Type u} {R : Type v} {S : Type w}
    {Q : Type t} [Nonempty Q] (pi : X → R) (side : X → S)
    (need : X → Q) :
    Factors (Aleph.Refinement.Joint pi side) need ↔
      ∀ a b, pi a = pi b → side a = side b → need a = need b := by
  rw [factors_iff_fiberConstant]
  constructor
  · intro h a b hpi hside
    exact h a b ((Aleph.Refinement.joint_eq_iff pi side a b).mpr ⟨hpi, hside⟩)
  · intro h a b hab
    exact h a b ((Aleph.Refinement.joint_eq_iff pi side a b).mp hab).1
      ((Aleph.Refinement.joint_eq_iff pi side a b).mp hab).2

/-- Local one-bit separation: one Bool side record separates any one
named collision pair. The global form (one bit repairs everything)
is false in general — piece 1's `one_bit_side_insufficient`. -/
theorem exists_bool_side_separates_pair {X : Type u} [DecidableEq X]
    {R : Type v} {Q : Type w} {pi : X → R} {need : X → Q} {a b : X}
    (h : O pi need a b) :
    ∃ side : X → Bool, side a ≠ side b
      ∧ ¬ O (Aleph.Refinement.Joint pi side) need a b := by
  have hab : a ≠ b := fun e => h.2 (congrArg need e)
  refine ⟨fun x => if x = a then true else false, ?_, ?_⟩
  · simp [Ne.symm hab]
  · rintro ⟨hjoint, -⟩
    have hside : (if a = a then true else false)
        = (if b = a then true else false) := congrArg Prod.snd hjoint
    simp [Ne.symm hab] at hside

open Aleph.Discovery.ObservationalAdequacy in
/-- Necessity counting: if a side code into `Fin k` repairs the
report, then `k` is at least the length of any listed set of source
cases lying in one fiber with pairwise distinct demand values
(`hneed`: demand is injective on the list). Equivalently: side-code
cardinality must be at least the maximum number of distinct demand
values in a fiber (listed form). -/
theorem fiber_list_length_le_of_side_fin {X : Type u} {R : Type v}
    {Q : Type w} {pi : X → R} {need : X → Q} {k : Nat}
    (side : X → Fin k)
    (hrep : ∀ a b, pi a = pi b → side a = side b → need a = need b)
    (l : List X) (r : R)
    (hfiber : ∀ a ∈ l, pi a = r)
    (hl : l.Pairwise (· ≠ ·))
    (hneed : ∀ a ∈ l, ∀ b ∈ l, need a = need b → a = b) :
    l.length ≤ k := by
  have hside_inj : ∀ a ∈ l, ∀ b ∈ l, side a = side b → a = b := by
    intro a ha b hb hside
    exact hneed a ha b hb
      (hrep a b ((hfiber a ha).trans (hfiber b hb).symm) hside)
  have hmap : (l.map side).Pairwise (· ≠ ·) := by
    rw [List.pairwise_map]
    exact hl.imp_of_mem (fun {a b} ha hb hab hside => hab (hside_inj a ha b hb hside))
  have hle := nodup_length_le_of_subset (l.map side) (List.finRange k)
    hmap (List.nodup_finRange k)
    (fun x _ => List.mem_finRange x)
  simpa using hle

/-- Constant-report width, exact: a repairing side code
`Fin m → Fin k` for the identity demand exists iff `m ≤ k` and the
empty case is matched (`m = 0 → k = 0`). The second clause is a real
boundary, found by the degenerate-case search: at `m = 0, k > 0` a
total decoder `Unit × Fin k → Fin 0` does not exist, so the naive
`m ≤ k` form is false there. Necessity of `m ≤ k` is the counting
theorem on the whole carrier (one fiber, all demand values
distinct); sufficiency is the inclusion `Fin.castLE` (with the
empty case handled separately). Sharp at `m = k > 0`; refusal at
`m = k + 1` generalizes piece 1's one-bit refusal (`m = 3`, `k = 2`). -/
theorem exists_side_fin_const_iff (m k : Nat) :
    (∃ side : Fin m → Fin k,
      Factors (Aleph.Refinement.Joint (fun _ : Fin m => ()) side) id)
      ↔ m ≤ k ∧ (m = 0 → k = 0) := by
  constructor
  · rintro ⟨side, hfac⟩
    have hfc := fiberConstant_of_factors hfac
    have hrep : ∀ a b : Fin m, side a = side b → a = b := by
      intro a b hside
      exact hfc a b ((Aleph.Refinement.joint_eq_iff _ _ a b).mpr ⟨rfl, hside⟩)
    have hcount := fiber_list_length_le_of_side_fin side
      (fun a b _ hside => hrep a b hside)
      (List.finRange m) () (fun a _ => rfl) (List.nodup_finRange m)
      (fun a _ b _ h => h)
    refine ⟨by simpa using hcount, ?_⟩
    intro hm
    subst hm
    obtain ⟨d, -⟩ := hfac
    cases k with
    | zero => rfl
    | succ k => exact (d ((), ⟨0, Nat.succ_pos k⟩)).elim0
  · rintro ⟨hmk, hempty⟩
    cases m with
    | zero =>
      have hk : k = 0 := hempty rfl
      subst hk
      exact ⟨fun e => e.elim0, fun p => p.2.elim0, fun a => a.elim0⟩
    | succ m =>
      haveI : Nonempty (Fin (m + 1)) := ⟨⟨0, Nat.succ_pos m⟩⟩
      refine ⟨Fin.castLE hmk, ?_⟩
      rw [factors_joint_iff]
      intro a b _ hside
      apply Fin.ext
      have hval := congrArg Fin.val hside
      simpa [Fin.castLE] using hval

/-- Singleton-fiber boundary: with a one-element carrier, a side
code into `Fin 1` (zero extra bits of choice) already repairs. -/
theorem side_fin_one_singleton :
    Factors (Aleph.Refinement.Joint (fun _ : Fin 1 => ()) (fun _ : Fin 1 => (0 : Fin 1))) id := by
  rw [factors_joint_iff]
  intro a b _ _
  exact Fin.ext (by omega)

/-- Empty-carrier boundary: in the `Recoverable` form a `Fin 0`
side code repairs vacuously; contrast the total-decoder form above,
where the empty case needs the matched-emptiness clause. -/
theorem recoverable_joint_empty_carrier :
    Recoverable (Aleph.Refinement.Joint (fun _e : Empty => ()) (fun e : Empty => (e.elim : Fin 0)))
      (fun e : Empty => (e.elim : Empty)) := by
  rw [recoverable_joint_iff]
  intro a
  exact a.elim

/-! ## 3. Collision counting -/

/-- Ordered obstructed pairs in a listed carrier. -/
def collisionPairs {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (pi : X → R) (need : X → Q)
    (l : List X) : Nat :=
  ((l.flatMap (fun a => l.map (Prod.mk a))).filter
    (fun p => decide (pi p.1 = pi p.2 ∧ need p.1 ≠ need p.2))).length

theorem collisionPairs_eq_zero_iff {X : Type u} {R : Type v}
    {Q : Type w} [DecidableEq R] [DecidableEq Q] {pi : X → R}
    {need : X → Q} {l : List X} :
    collisionPairs pi need l = 0 ↔
      ∀ a ∈ l, ∀ b ∈ l, ¬ O pi need a b := by
  unfold collisionPairs
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  constructor
  · intro h a ha b hb habs
    have hmem : (a, b) ∈ l.flatMap (fun x => l.map (Prod.mk x)) :=
      List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
    have := h (a, b) hmem
    simp [habs] at this
  · intro h p hp hdec
    obtain ⟨a, ha, hpa⟩ := List.mem_flatMap.mp hp
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hpa
    exact h a ha b hb (of_decide_eq_true hdec)

/-- The count is positive exactly when piece 1's checker fires. -/
theorem collisionPairs_pos_iff_obstructionIn {X : Type u} {R : Type v}
    {Q : Type w} [DecidableEq R] [DecidableEq Q] {pi : X → R}
    {need : X → Q} {l : List X} :
    0 < collisionPairs pi need l ↔ obstructionIn pi need l = true := by
  constructor
  · intro hpos
    apply Classical.byContradiction
    intro hnot
    have hfalse : obstructionIn pi need l = false := by
      cases h : obstructionIn pi need l with
      | false => rfl
      | true => exact absurd h hnot
    have hzero : collisionPairs pi need l = 0 := by
      rw [collisionPairs_eq_zero_iff]
      intro a ha b hb habs
      have := obstructionIn_complete ha hb habs
      rw [hfalse] at this
      cases this
    omega
  · intro htrue
    obtain ⟨a, ha, b, hb, habs⟩ := obstructionIn_sound htrue
    apply Classical.byContradiction
    intro hnot
    have hzero : collisionPairs pi need l = 0 := by omega
    exact (collisionPairs_eq_zero_iff.mp hzero) a ha b hb habs

theorem collisionPairs_le_sq {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (pi : X → R) (need : X → Q)
    (l : List X) :
    collisionPairs pi need l ≤ l.length * l.length := by
  unfold collisionPairs
  have hflat : (l.flatMap (fun a => l.map (Prod.mk a))).length
      = l.length * l.length := by
    rw [List.length_flatMap]
    have hsum : ∀ (l : List X) (n : Nat),
        (l.map (fun _ => n)).sum = l.length * n := by
      intro l n
      induction l with
      | nil => simp
      | cons a t ih => simp [ih, Nat.succ_mul, Nat.add_comm]
    have hmap : (l.map (fun a => (l.map (Prod.mk a)).length))
        = l.map (fun _ => l.length) := by
      apply List.map_congr_left
      intro a _
      exact List.length_map (Prod.mk a)
    rw [hmap, hsum]
  calc ((l.flatMap (fun a => l.map (Prod.mk a))).filter _).length
      ≤ (l.flatMap (fun a => l.map (Prod.mk a))).length :=
        List.length_filter_le _ _
    _ = l.length * l.length := hflat

/-- Positive detection: the constant report on `Bool` with identity
demand has exactly the two ordered obstructed pairs. -/
theorem collisionPairs_stop_bit :
    collisionPairs (fun _ : Bool => ()) id [false, true] = 2 := by
  decide

/-- Negative case: the identity report has no obstructed pairs. -/
theorem collisionPairs_identity :
    collisionPairs (id : Bool → Bool) id [false, true] = 0 := by
  decide

/-- Empty-list boundary: no listed cases, no counted pairs — the
count says nothing about unlisted cases. -/
theorem collisionPairs_nil {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq R] [DecidableEq Q] (pi : X → R) (need : X → Q) :
    collisionPairs pi need ([] : List X) = 0 := by
  rfl

/-! ## 4. Refinement order completion -/

/-- Antisymmetry up to kernel equality: reports refining each other
identify exactly the same pairs. -/
theorem kernel_eq_of_refines_antisymm {X : Type u} {R : Type v}
    {S : Type w} {p : X → R} {q : X → S}
    (hpq : Refines p q) (hqp : Refines q p) (a b : X) :
    p a = p b ↔ q a = q b :=
  ⟨hpq a b, hqp a b⟩

/-- Factoring through a report is refining it (nonempty codomain for
the total decoder; the kernel statement needs no hypothesis). -/
theorem factors_iff_refines {X : Type u} {R : Type v} {S : Type w}
    [Nonempty S] (p : X → R) (q : X → S) :
    Factors p q ↔ Refines p q :=
  factors_iff_fiberConstant p q

/-- Indexed joint report: the profile of a family of reports. -/
def jointFamily {X : Type u} {I : Type v} {R : Type w}
    (pi : I → X → R) : X → (I → R) :=
  fun x i => pi i x

theorem jointFamily_refines {X : Type u} {I : Type v} {R : Type w}
    (pi : I → X → R) (i : I) : Refines (jointFamily pi) (pi i) :=
  fun _ _ h => congrFun h i

/-- Direction check: the indexed joint is the least distinguishing
common refinement of the family — every common refinement refines
it. It is not the greatest (the identity-style report also refines
every member and is finer in general). -/
theorem refines_jointFamily_of_refines_all {X : Type u} {I : Type v}
    {R : Type w} {T : Type t} {pi : I → X → R} {r : X → T}
    (h : ∀ i, Refines r (pi i)) : Refines r (jointFamily pi) :=
  fun a b hab => funext (fun i => h i a b hab)

/-- Empty-family boundary: the joint over `Empty` identifies every
pair (kernel total, coarsest possible), so it factors only demands
that are constant — here, demands on a subsingleton-valued form.
Axiom note: the proof is `funext` over `Empty`; `funext` in Lean core
depends on `Quot.sound`, so this theorem's footprint (see the audit
block at the end of the file and `AXIOM_AUDIT.txt`) carries
`Quot.sound` even though the statement is about an empty index type.
The same applies to `refines_jointFamily_of_refines_all`. -/
theorem jointFamily_empty_kernel {X : Type u} {R : Type w}
    (pi : Empty → X → R) (a b : X) :
    jointFamily pi a = jointFamily pi b :=
  funext (fun i => i.elim)

theorem factors_jointFamily_empty_iff {X : Type u} {R : Type w}
    {Q : Type t} [Nonempty Q] (pi : Empty → X → R) (need : X → Q) :
    Factors (jointFamily pi) need ↔ ∀ a b, need a = need b := by
  rw [factors_iff_fiberConstant]
  constructor
  · intro h a b
    exact h a b (jointFamily_empty_kernel pi a b)
  · intro h a b _
    exact h a b

/-! ## 5. Four-machine stop-bit example (130)

Small mechanized instance, not a transcription of paper 130's
prose: four machine dispositions, a one-bit stop report, and the
disposition itself as demand. The stop bit identifies
completed/refused (both stopped) and cyclic/productive (both
running): two obstructed fibers. One side bit separating within
each fiber repairs it, and no report with fewer than four realized
values can be injective on this carrier. -/

/-- The four machine dispositions. -/
inductive Machine where
  | completed
  | refused
  | cyclic
  | productive
  deriving DecidableEq, Repr

/-- Stop bit: `true` iff the machine has stopped (completed or
refused); `false` while it is still running (cyclic or productive). -/
def stopBit : Machine → Bool
  | .completed => true
  | .refused => true
  | .cyclic => false
  | .productive => false

/-- Side bit separating the two dispositions inside each stop-bit
fiber. -/
def machineSideBit : Machine → Bool
  | .completed => false
  | .refused => true
  | .cyclic => false
  | .productive => true

/-- First obstructed fiber: completed and refused share the stop
bit but differ in disposition. -/
theorem stopBit_obstructed_completed_refused :
    O stopBit id Machine.completed Machine.refused :=
  ⟨rfl, by decide⟩

/-- Second obstructed fiber: cyclic and productive share the stop
bit but differ in disposition. -/
theorem stopBit_obstructed_cyclic_productive :
    O stopBit id Machine.cyclic Machine.productive :=
  ⟨rfl, by decide⟩

/-- The disposition does not factor through the stop bit. -/
theorem not_factors_stopBit_disposition :
    ¬ Factors stopBit id :=
  O_blocks_factors stopBit id stopBit_obstructed_completed_refused

/-- One side bit repairs it: the joint report `(stopBit, sideBit)`
is injective on the four dispositions. -/
theorem joint_stopBit_sideBit_injective :
    ∀ a b : Machine,
      Aleph.Refinement.Joint stopBit machineSideBit a
        = Aleph.Refinement.Joint stopBit machineSideBit b → a = b := by
  intro a b h
  cases a <;> cases b <;>
    simp_all [Aleph.Refinement.Joint, stopBit, machineSideBit]

/-- Hence the disposition factors through the joint report, with an
explicit decoder. -/
theorem factors_joint_stopBit_sideBit_disposition :
    Factors (Aleph.Refinement.Joint stopBit machineSideBit) id :=
  ⟨fun p => match p with
    | (true, false) => Machine.completed
    | (true, true) => Machine.refused
    | (false, false) => Machine.cyclic
    | (false, true) => Machine.productive,
   fun a => by cases a <;> rfl⟩

/-- Four realized values are necessary: any injective report
`Machine → Fin k` has `4 ≤ k`. Via the width counting theorem
(`fiber_list_length_le_of_side_fin`) on the whole carrier as one
fiber of the constant report, with pairwise distinct dispositions.
In particular no report into `Fin 3` (or fewer values) separates
all four dispositions -- the stop bit's two values, and even three,
do not suffice. -/
theorem machine_injective_report_fin_width_ge_four {k : Nat}
    (r : Machine → Fin k)
    (hinj : ∀ a b : Machine, r a = r b → a = b) : 4 ≤ k := by
  have h := fiber_list_length_le_of_side_fin (pi := fun _ : Machine => ())
    (need := id) r (fun a b _ hside => hinj a b hside)
    [Machine.completed, Machine.refused, Machine.cyclic,
      Machine.productive] ()
    (fun a _ => rfl) (by decide) (fun a _ b _ h => h)
  simpa using h

/-- Sharpness: four values suffice -- an explicit injective code
`Machine → Fin 4`, so the bound above is exact. -/
def machineCode : Machine → Fin 4
  | .completed => 0
  | .refused => 1
  | .cyclic => 2
  | .productive => 3

theorem machineCode_injective :
    ∀ a b : Machine, machineCode a = machineCode b → a = b := by
  intro a b h
  cases a <;> cases b <;> simp_all [machineCode]

/-! ## 6. Exact side-record width (general finite sufficiency)

Round-2 remediation: the general necessary-and-sufficient width
theorem deferred in pieces 1--2. Owner check: `FiniteReportWidth`
(`0.2.1.3.0`, `Anomalon.FiniteReports`) owns `Proper`/`Faithful`/
`MinimumReportWidth` for an edge relation, with one-edge and C5
instances; it does not state a fiber-width characterization for a
report/demand pair, and no chromatic-number owner was recovered in
the baseline, so no `χ = W` claim is asserted here (placement note
only, in PLACEMENT.md). Residue built: listed-carrier width.

Formulation: carrier given by a covering list `l` (every source
case listed; duplicates harmless), decidable equality on report
and demand values. `fiberDemandCount p q l r` = number of distinct
demand values realized in the fiber over `r` within `l`;
`sideWidth p q l` = maximum over realized report values, `0` when
`l` is empty. Recoverability is the realized-decoder form
(`Recoverable`), so no inhabitedness hypothesis: at width `0`
(empty carrier) a `Fin 0` side record repairs vacuously, while on
a nonempty carrier `W ≥ 1` (`sideWidth_pos_of_mem`), so `k = 0`
is refused there. Contrast the total-decoder constant-report
boundary in §2, where empty demand type obstructs the decoder
itself. -/

open Aleph.Discovery.ObservationalAdequacy in
/-- Distinct demand values realized in one fiber, listed form. -/
def fiberDemandCount {X : Type} {R : Type} {Q : Type}
    [DecidableEq R] [DecidableEq Q] (p : X → R) (q : X → Q)
    (l : List X) (r : R) : Nat :=
  (Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = r)).map q)).length

/-- Exact side-record width: maximum fiber demand count over
realized report values; `0` for the empty list. -/
def sideWidth {X : Type} {R : Type} {Q : Type}
    [DecidableEq R] [DecidableEq Q] (p : X → R) (q : X → Q)
    (l : List X) : Nat :=
  (l.map (fun a => fiberDemandCount p q l (p a))).foldr max 0

theorem le_foldr_max {l : List Nat} {n : Nat} (h : n ∈ l) :
    n ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.foldr_cons]
    cases List.mem_cons.mp h with
    | inl he => rw [he]; exact Nat.le_max_left _ _
    | inr ht => exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)

theorem foldr_max_le {l : List Nat} {k : Nat}
    (h : ∀ n ∈ l, n ≤ k) : l.foldr max 0 ≤ k := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h a (by simp),
      ih (fun n hn => h n (List.mem_cons_of_mem a hn))⟩

theorem fiberDemandCount_le_sideWidth {X : Type} {R : Type}
    {Q : Type} [DecidableEq R] [DecidableEq Q]
    {p : X → R} {q : X → Q} {l : List X} {a : X} (ha : a ∈ l) :
    fiberDemandCount p q l (p a) ≤ sideWidth p q l :=
  le_foldr_max (List.mem_map.mpr ⟨a, ha, rfl⟩)

/-- Empty-carrier width is `0`: no realized fibers, maximum over
the empty list. -/
theorem sideWidth_nil {X : Type} {R : Type} {Q : Type}
    [DecidableEq R] [DecidableEq Q] (p : X → R) (q : X → Q) :
    sideWidth p q ([] : List X) = 0 :=
  rfl

/-- Nonempty listed carrier has width at least `1`: the fiber over
`p a` realizes at least the demand value `q a`. So `k = 0` side
records exist only in the empty case. -/
theorem sideWidth_pos_of_mem {X : Type} {R : Type} {Q : Type}
    [DecidableEq R] [DecidableEq Q] {p : X → R} {q : X → Q}
    {l : List X} {a : X} (ha : a ∈ l) : 0 < sideWidth p q l := by
  have hmem : q a ∈ Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p a)).map q) := by
    rw [Aleph.Discovery.ObservationalAdequacy.mem_dedupList]
    exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp⟩, rfl⟩
  have hpos : 0 < fiberDemandCount p q l (p a) := by
    unfold fiberDemandCount
    cases h : Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p a)).map q) with
    | nil => rw [h] at hmem; cases hmem
    | cons b t => simp
  exact Nat.lt_of_lt_of_le hpos (fiberDemandCount_le_sideWidth ha)

/-- Index of a value in a list (first occurrence), `0` if absent.
Local construction for the sufficiency direction; no owner
recovered for list indexing in the baseline subset. -/
def idxOf {Q : Type} [DecidableEq Q] (a : Q) : List Q → Nat
  | [] => 0
  | b :: t => if a = b then 0 else idxOf a t + 1

theorem idxOf_lt_length {Q : Type} [DecidableEq Q] {a : Q} :
    ∀ {l : List Q}, a ∈ l → idxOf a l < l.length := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons b t ih =>
    intro h
    by_cases hab : a = b
    · simp [idxOf, hab]
    · have ht : a ∈ t := by
        cases List.mem_cons.mp h with
        | inl he => exact absurd he hab
        | inr ht => exact ht
      simp only [idxOf, if_neg hab, List.length_cons]
      exact Nat.succ_lt_succ (ih ht)

theorem eq_of_idxOf_eq {Q : Type} [DecidableEq Q] {a b : Q} :
    ∀ {l : List Q}, a ∈ l → b ∈ l → idxOf a l = idxOf b l → a = b := by
  intro l
  induction l with
  | nil => intro h; cases h
  | cons c t ih =>
    intro ha hb hidx
    by_cases hac : a = c
    · by_cases hbc : b = c
      · rw [hac, hbc]
      · have hbt : b ∈ t := by
          cases List.mem_cons.mp hb with
          | inl he => exact absurd he hbc
          | inr ht => exact ht
        simp only [idxOf, if_pos hac, if_neg hbc] at hidx
        cases hidx
    · by_cases hbc : b = c
      · have hat : a ∈ t := by
          cases List.mem_cons.mp ha with
          | inl he => exact absurd he hac
          | inr ht => exact ht
        simp only [idxOf, if_neg hac, if_pos hbc] at hidx
        cases hidx
      · have hat : a ∈ t := by
          cases List.mem_cons.mp ha with
          | inl he => exact absurd he hac
          | inr ht => exact ht
        have hbt : b ∈ t := by
          cases List.mem_cons.mp hb with
          | inl he => exact absurd he hbc
          | inr ht => exact ht
        simp only [idxOf, if_neg hac, if_neg hbc] at hidx
        exact ih hat hbt (Nat.succ.inj hidx)

/-- Exact side-record width theorem (listed carrier, covering
list). A side record into `Fin k` making the demand recoverable
from the joint report exists iff `sideWidth p q l ≤ k`.
Necessity: within one fiber, distinct demand values need distinct
side codes (representatives chosen classically; footprint audited
below). Sufficiency: index each case by the position of its demand
value in its fiber's demand list; codes are reused across fibers,
which is exactly why the width is a maximum, not a sum. -/
theorem exists_side_fin_recoverable_iff {X : Type} {R : Type}
    {Q : Type} [DecidableEq R] [DecidableEq Q]
    (p : X → R) (q : X → Q) (l : List X) (hcover : ∀ x, x ∈ l)
    (k : Nat) :
    (∃ side : X → Fin k,
      Recoverable (Aleph.Refinement.Joint p side) q)
      ↔ sideWidth p q l ≤ k := by
  constructor
  · rintro ⟨side, hrec⟩
    have hrep : ∀ a b, p a = p b → side a = side b → q a = q b :=
      (recoverable_joint_iff p side q).mp hrec
    apply foldr_max_le
    intro n hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hn
    -- necessity in the fiber over p a
    obtain ⟨D, hD⟩ : ∃ D : List Q, D = Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p a)).map q) := ⟨_, rfl⟩
    have hrepD : ∀ d ∈ D, ∃ x, x ∈ l ∧ p x = p a ∧ q x = d := by
      intro d hd
      rw [hD, Aleph.Discovery.ObservationalAdequacy.mem_dedupList] at hd
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
      obtain ⟨hxl, hpx⟩ := List.mem_filter.mp hx
      exact ⟨x, hxl, of_decide_eq_true hpx, rfl⟩
    have hchoice : ∀ d : Q, ∃ x : X,
        d ∈ D → x ∈ l ∧ p x = p a ∧ q x = d := by
      intro d
      by_cases hd : d ∈ D
      · obtain ⟨x, hx⟩ := hrepD d hd
        exact ⟨x, fun _ => hx⟩
      · exact ⟨a, fun h => absurd h hd⟩
    obtain ⟨rep, hrep_spec⟩ : ∃ rep : Q → X, ∀ d, d ∈ D → rep d ∈ l ∧ p (rep d) = p a ∧ q (rep d) = d :=
      ⟨fun d => Classical.choose (hchoice d), fun d => Classical.choose_spec (hchoice d)⟩
    have hmap_nodup : (D.map (fun d => side (rep d))).Pairwise (· ≠ ·) := by
      rw [List.pairwise_map]
      have hDnodup : D.Pairwise (· ≠ ·) := by
        rw [hD]
        exact Aleph.Discovery.ObservationalAdequacy.dedupList_nodup _
      refine hDnodup.imp_of_mem ?_
      intro d₁ d₂ hd₁ hd₂ hne hside
      apply hne
      have hq := hrep _ _
        ((hrep_spec d₁ hd₁).2.1.trans (hrep_spec d₂ hd₂).2.1.symm) hside
      rw [(hrep_spec d₁ hd₁).2.2, (hrep_spec d₂ hd₂).2.2] at hq
      exact hq
    have hle := Aleph.Discovery.ObservationalAdequacy.nodup_length_le_of_subset (D.map (fun d => side (rep d)))
      (List.finRange k) hmap_nodup (List.nodup_finRange k)
      (fun x _ => List.mem_finRange x)
    simpa [fiberDemandCount, hD] using hle
  · intro hW
    -- sufficiency: index within fiber, reuse codes across fibers
    have hidx_lt : ∀ x : X,
        idxOf (q x) (Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p x)).map q)) < k := by
      intro x
      have hmem : q x ∈ Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p x)).map q) := by
        rw [Aleph.Discovery.ObservationalAdequacy.mem_dedupList]
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hcover x, by simp⟩, rfl⟩
      have h1 := idxOf_lt_length hmem
      have h2 : (Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p x)).map q)).length
          ≤ k :=
        Nat.le_trans (fiberDemandCount_le_sideWidth (hcover x)) hW
      exact Nat.lt_of_lt_of_le h1 h2
    refine ⟨fun x => ⟨idxOf (q x)
      (Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p x)).map q)), hidx_lt x⟩, ?_⟩
    rw [recoverable_joint_iff]
    intro a b hpab hside
    have hval : idxOf (q a)
          (Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p a)).map q))
        = idxOf (q b)
          (Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p b)).map q)) :=
      congrArg Fin.val hside
    rw [hpab] at hval
    have hmem_a : q a ∈ Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p b)).map q) := by
      rw [Aleph.Discovery.ObservationalAdequacy.mem_dedupList]
      exact List.mem_map.mpr
        ⟨a, List.mem_filter.mpr ⟨hcover a, by simp [hpab]⟩, rfl⟩
    have hmem_b : q b ∈ Aleph.Discovery.ObservationalAdequacy.dedupList ((l.filter (fun y => p y = p b)).map q) := by
      rw [Aleph.Discovery.ObservationalAdequacy.mem_dedupList]
      exact List.mem_map.mpr
        ⟨b, List.mem_filter.mpr ⟨hcover b, by simp⟩, rfl⟩
    exact eq_of_idxOf_eq hmem_a hmem_b hval

/-- Binary form: a fixed-length `b`-bit side record (side type
`Fin (2^b)`) repairs iff `sideWidth p q l ≤ 2^b`. -/
theorem exists_side_binary_recoverable_iff {X : Type} {R : Type}
    {Q : Type} [DecidableEq R] [DecidableEq Q]
    (p : X → R) (q : X → Q) (l : List X) (hcover : ∀ x, x ∈ l)
    (b : Nat) :
    (∃ side : X → Fin (2 ^ b),
      Recoverable (Aleph.Refinement.Joint p side) q)
      ↔ sideWidth p q l ≤ 2 ^ b :=
  exists_side_fin_recoverable_iff p q l hcover (2 ^ b)

/-- Minimal bit count, positive width: for `W ≥ 2`,
`b = Nat.log2 (W - 1) + 1` satisfies `W ≤ 2^b` and no smaller
`b` does (this `b` is `⌈log₂ W⌉`). Degenerate cases separate:
`W = 0` (empty carrier) and `W = 1` (already sufficient report)
both take `b = 0`, since `2^0 = 1 ≥ W`
(`sideWidth_le_one_binary_zero`). -/
theorem binary_width_minimal {W : Nat} (hW : 2 ≤ W) :
    W ≤ 2 ^ (Nat.log2 (W - 1) + 1)
      ∧ ∀ b : Nat, W ≤ 2 ^ b → Nat.log2 (W - 1) + 1 ≤ b := by
  have hne : W - 1 ≠ 0 := by omega
  constructor
  · have hlt : W - 1 < 2 ^ (Nat.log2 (W - 1) + 1) :=
      (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
    omega
  · intro b hb
    apply Classical.byContradiction
    intro hcon
    have hb' : b ≤ Nat.log2 (W - 1) := by omega
    have hpow_le : 2 ^ Nat.log2 (W - 1) ≤ W - 1 := by
      apply Classical.byContradiction
      intro hgt
      have : W - 1 < 2 ^ Nat.log2 (W - 1) := by omega
      exact absurd ((Nat.log2_lt hne).mpr this) (Nat.lt_irrefl _)
    have hmono : 2 ^ b ≤ 2 ^ Nat.log2 (W - 1) :=
      Nat.pow_le_pow_right (by omega) hb'
    omega

/-- Degenerate binary boundary: width `0` or `1` needs zero bits. -/
theorem sideWidth_le_one_binary_zero {W : Nat} (hW : W ≤ 1) :
    W ≤ 2 ^ 0 := by
  simp
  omega

/-- Reuse-across-fibers witness (positive detection for the
maximum, not sum): two fibers each realizing two demand values
have width `2`, not `4`. Carrier `Fin 4`, report = first bit
(`x / 2`), demand = second bit (`x % 2`); every fiber realizes
both demand values, and a `Fin 2` side record (the demand itself)
repairs. -/
theorem sideWidth_reuse_across_fibers :
    sideWidth (fun x : Fin 4 => x.val / 2) (fun x : Fin 4 => x.val % 2)
        (List.finRange 4) = 2 := by
  decide


/-! ## Axiom audit (complete)

`#print axioms` for every theorem in this file (46 theorems).
Output captured in `ProjectionObstruction/AXIOM_AUDIT.txt`.
-/

#print axioms realized_bijective_subtype
#print axioms realized_bijective_image
#print axioms recoverable_iff_realized_decode
#print axioms factors_iff_recoverable_of_nonempty_demand
#print axioms factors_iff_recoverable_of_nonempty_source
#print axioms recoverable_not_factors_empty_demand
#print axioms factors_empty_report_empty_demand
#print axioms factors_iff_recoverable_and_nonempty_of_nonempty_report
#print axioms recoverable_joint_iff
#print axioms factors_joint_iff
#print axioms exists_bool_side_separates_pair
#print axioms fiber_list_length_le_of_side_fin
#print axioms exists_side_fin_const_iff
#print axioms side_fin_one_singleton
#print axioms recoverable_joint_empty_carrier
#print axioms collisionPairs_eq_zero_iff
#print axioms collisionPairs_pos_iff_obstructionIn
#print axioms collisionPairs_le_sq
#print axioms collisionPairs_stop_bit
#print axioms collisionPairs_identity
#print axioms collisionPairs_nil
#print axioms kernel_eq_of_refines_antisymm
#print axioms factors_iff_refines
#print axioms jointFamily_refines
#print axioms refines_jointFamily_of_refines_all
#print axioms jointFamily_empty_kernel
#print axioms factors_jointFamily_empty_iff
#print axioms stopBit_obstructed_completed_refused
#print axioms stopBit_obstructed_cyclic_productive
#print axioms not_factors_stopBit_disposition
#print axioms joint_stopBit_sideBit_injective
#print axioms factors_joint_stopBit_sideBit_disposition
#print axioms machine_injective_report_fin_width_ge_four
#print axioms machineCode_injective

#print axioms le_foldr_max

#print axioms foldr_max_le

#print axioms fiberDemandCount_le_sideWidth

#print axioms sideWidth_nil

#print axioms sideWidth_pos_of_mem

#print axioms idxOf_lt_length

#print axioms eq_of_idxOf_eq

#print axioms exists_side_fin_recoverable_iff

#print axioms exists_side_binary_recoverable_iff

#print axioms binary_width_minimal

#print axioms sideWidth_le_one_binary_zero

#print axioms sideWidth_reuse_across_fibers

end Aleph.Discovery.FiberWidth
