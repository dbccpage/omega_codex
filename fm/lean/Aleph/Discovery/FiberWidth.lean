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

/-! ## Axiom audit (complete)

`#print axioms` for every theorem in this file (34 theorems).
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

end Aleph.Discovery.FiberWidth
