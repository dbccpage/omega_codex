import Aleph.«0.3.0.5.0.PricedFeatureSearch»
import Aleph.«0.2.2.0.1.FiniteReportNormalForm»
import Aleph.«0.8.2.0.0.PassageCertificates»

/-!
# Task-bound replay of priced feature traces

The caller supplies the original typed task. Each event identifies an instrument in
that table. Replaying every prefix reconstructs its price, active demands and actual
readings. The mathematical checker below covers supported finite traces. The wire
checker additionally validates JSON, ordered names, a digest of the original task,
and bounded optimality claims. Its Rust implementation is tested independently.
-/

namespace Aleph.TaskBoundReplay

open PricedFeatures (Access Pair cost execute announce)

abbrev Reading := Nat × List Bool

def readings (t : Access n m) (ids : List (Fin m)) : List Reading :=
  (List.finRange n).map (execute t ids)

/-- Adding instruments preserves every previously acquired bit and the original base. -/
theorem execute_append (t : Access n m) (prior newIds : List (Fin m)) (x : Fin n) :
    execute t (prior ++ newIds) x = (t.base x, (execute t prior x).2 ++ (execute t newIds x).2) := by
  unfold execute
  rw [List.map_append]
  induction prior with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, List.cons_append, Aleph.readout]
    exact congrArg (fun r : Nat × List Bool => (t.base x, t.bit i x :: r.2)) ih

def active (t : Access n m) (ids : List (Fin m)) : List (Pair n) :=
  t.announced.filter fun e => execute t ids e.1 == execute t ids e.2

theorem mem_active {t : Access n m} {need : Fin n → Fin q}
    (original : t.announced = announce t.base need) (ids : List (Fin m)) (a b : Fin n) :
    (a,b) ∈ active t ids ↔ a < b ∧ Aleph.Obstruction.O (execute t ids) need a b := by
  simp only [active, List.mem_filter, original, PricedFeatures.mem_announce, beq_iff_eq]
  constructor
  · rintro ⟨⟨lt, _, different⟩, equal⟩
    exact ⟨lt, equal, different⟩
  · rintro ⟨lt, equal, different⟩
    exact ⟨⟨lt, congrArg Prod.fst equal, different⟩, equal⟩

/-- Number a composite reading by its first position before applying the existing
fiber normal form. All ranks and both equality tests concern this enumeration. -/
def positionRank (rows : List Reading) (i : Nat) : Nat :=
  rows.idxOf (rows[i]?.getD (0, []))

def normal (rows : List Reading) : List Nat :=
  FiniteReport.canonicalLabels (List.range rows.length) (positionRank rows)

private theorem positionRank_eq (rows : List Reading) (i j : Fin rows.length) :
    positionRank rows i = positionRank rows j ↔ rows[i] = rows[j] := by
  simp only [positionRank, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt,
    Option.getD_some]
  refine ⟨fun h => ?_, congrArg rows.idxOf⟩
  have hi := List.idxOf_lt_length_of_mem (List.getElem_mem (l := rows) i.isLt)
  have hj := List.idxOf_lt_length_of_mem (List.getElem_mem (l := rows) j.isLt)
  have same := congrArg (fun k : Nat => rows[k]?) h
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, List.getElem_idxOf] using same

theorem normal_kernel (rows : List Reading) (i j : Fin rows.length) :
    (normal rows)[i.val]? = (normal rows)[j.val]? ↔ rows[i] = rows[j] := by
  have hi : i.val < (List.range rows.length).length := by simp
  have hj : j.val < (List.range rows.length).length := by simp
  have kernel := FiniteReport.canonicalLabels_kernel (List.range rows.length) (positionRank rows)
    ⟨i.val,hi⟩ ⟨j.val,hj⟩
  rw [← positionRank_eq rows i j]
  simpa [normal] using kernel

theorem active_normal {t : Access n m} {need : Fin n → Fin q}
    (original : t.announced = announce t.base need) (ids : List (Fin m)) (a b : Fin n) :
    (a,b) ∈ active t ids ↔ a < b ∧
      (normal (readings t ids))[a.val]? = (normal (readings t ids))[b.val]? ∧ need a ≠ need b := by
  have ha : a.val < (readings t ids).length := by simp [readings]
  have hb : b.val < (readings t ids).length := by simp [readings]
  have represented : (normal (readings t ids))[a.val]? = (normal (readings t ids))[b.val]? ↔
      execute t ids a = execute t ids b := by
    simpa [readings] using normal_kernel (readings t ids) ⟨a.val,ha⟩ ⟨b.val,hb⟩
  rw [represented, mem_active original]

structure Event (n m : Nat) where
  ordinal : Fin m
  spent : Nat
  active : List (Pair n)
  deriving DecidableEq

def trace (t : Access n m) (prior : List (Fin m)) : List (Fin m) → List (Event n m)
  | [] => []
  | i :: rest =>
    let next := prior ++ [i]
    ⟨i, cost t next, active t next⟩ :: trace t next rest

structure Record (n m : Nat) where
  initial : List (Pair n)
  selected : List (Fin m)
  events : List (Event n m)
  paid : Nat
  report : List Reading
  labels : List Nat
  deriving DecidableEq

def executeRecord (t : Access n m) (ids : List (Fin m)) : Record n m :=
  let report := readings t ids
  ⟨active t [], ids, trace t [] ids, cost t ids, report, normal report⟩

inductive Claim (n : Nat) where
  | alreadyAdequate | repaired | poolRefused (witness : Pair n) | budgetRefused
  deriving DecidableEq

def supported (t : Access n m) (ids : List (Fin m)) : Claim n → Bool
  | .alreadyAdequate => ids.isEmpty && PricedFeatures.check t []
  | .repaired => !ids.isEmpty && !t.announced.isEmpty && PricedFeatures.check t ids
  | .poolRefused e => ids.isEmpty && decide (e ∈ t.announced) &&
      (List.finRange m).all fun i => t.bit i e.1 == t.bit i e.2
  | .budgetRefused => ids.isEmpty && t.announced.all (fun e =>
      (List.finRange m).any fun i => t.bit i e.1 != t.bit i e.2) && PricedFeatures.noAffordableCover t

def check (t : Access n m) (r : Record n m) (claim : Claim n) : Bool :=
  decide (n ≤ 12 ∧ m ≤ 8 ∧ ∀ i, 0 < t.price i) &&
    (decide (r = executeRecord t r.selected ∧ r.selected.Pairwise (· < ·)) && supported t r.selected claim)

theorem checked_profile {t : Access n m} {r : Record n m} {claim : Claim n} (h : check t r claim = true) :
    n ≤ 12 ∧ m ≤ 8 ∧ ∀ i, 0 < t.price i :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem checked_trace {t : Access n m} {r : Record n m} {claim : Claim n} (h : check t r claim = true) :
    r = executeRecord t r.selected ∧ r.selected.Pairwise (· < ·) ∧ supported t r.selected claim = true := by
  simpa [Bool.and_eq_true, and_assoc] using (Bool.and_eq_true_iff.mp h).2

theorem checked_repair {t : Access n m} {r : Record n m} {need : Fin n → Fin q}
    (original : t.announced = announce t.base need) (ok : check t r .repaired = true) :
    r.paid = cost t r.selected ∧ r.paid ≤ t.budget ∧
    (∀ i, (execute t r.selected i).1 = t.base i) ∧
    (∀ a b, execute t r.selected a = execute t r.selected b → need a = need b) := by
  obtain ⟨bound, _, permitted⟩ := checked_trace ok
  have accepted := (Bool.and_eq_true_iff.mp permitted).2
  have paid : r.paid = cost t r.selected := congrArg Record.paid bound
  exact ⟨paid, paid ▸ ((PricedFeatures.check_iff ..).mp accepted).2.1,
    PricedFeatures.execute_preserves t r.selected, fun _ _ h => PricedFeatures.checked_image_adequate original accepted h⟩

theorem repaired_paid_positive {t : Access n m} {r : Record n m} (h : check t r .repaired = true) :
    0 < r.paid := by
  obtain ⟨bound, _, admission⟩ := checked_trace h
  have paid : r.paid = cost t r.selected := congrArg Record.paid bound
  rw [paid]
  cases eq : r.selected with
  | nil => simp [supported, eq] at admission
  | cons i rest =>
    simp only [PricedFeatures.cost, List.map_cons, List.sum_cons]
    exact Nat.add_pos_left ((checked_profile h).2.2 i) _

theorem checked_pool_refusal {t : Access n m} {r : Record n m} {need : Fin n → Fin q} {e : Pair n}
    (original : t.announced = announce t.base need) (ok : check t r (.poolRefused e) = true)
    (ids : List (Fin m)) : Aleph.Obstruction.O (execute t ids) need e.1 e.2 := by
  have permitted := (checked_trace ok).2.2
  simp only [supported, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    beq_iff_eq, true_implies] at permitted
  have existsPair := (PricedFeatures.mem_announce (base := t.base) (need := need) e.1 e.2).mp
    (original ▸ permitted.1.2)
  exact PricedFeatures.pool_refusal existsPair.2 permitted.2 ids

theorem checked_budget_refusal {t : Access n m} {r : Record n m} (ok : check t r .budgetRefused = true) :
    ∀ mask < 2^m, PricedFeatures.check t (PricedFeatures.identifiers m mask) = false :=
  (PricedFeatures.noAffordableCover_iff t).mp (Bool.and_eq_true_iff.mp (checked_trace ok).2.2).2

/-! A fixed two-event execution of the predeclared `tied-feasible` task. The
initial calibrated passage column `[2,3]` records its base. Each of the two
one-unit instruments is an actual authorized extension of that passage. -/
namespace TiedExample

open PrimitivePassage PassageCertificates

def base (x : Fin 4) : Nat := x.val / 2

def need (x : Fin 4) : Fin 2 := ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩

def columns : List (List Nat) := [[], [1], [1,2], [0,3], [3]]

def task : Access 4 5 where
  base := base
  bit i x := (columns[i.val]?.getD []).contains x.val
  price i := if i.val == 2 || i.val == 3 then 2 else 1
  budget := 2
  announced := announce base need

def selected : List (Fin 5) := [1,4]
def receipt := executeRecord task selected

theorem accepted_and_paid : check task receipt .repaired = true ∧ receipt.paid = 2 ∧
    receipt.initial = [(0,1),(2,3)] ∧ receipt.events.map Event.active = [[(2,3)],[]] ∧
    receipt.events.map Event.spent = [1,2] ∧ receipt.labels = [0,1,2,3] := by decide

def history : List PEvent :=
  PassageReports.forwardHistory ++ [.admitOcc 2, .admitOcc 3, .assertWit 0 2, .admitWit 0 2,
    .protect 0 2, .assertWit 2 3, .admitWit 2 3, .protect 2 3, .setBudget 3, .addCol [2,3]]

theorem two_unit_passage :
    let s := replayP history genesisP
    let one := Operation.extend [1]
    let t := step s one.event
    let two := Operation.extend [3]
    let u := step t two.event
    PassageCertificates.check history s one t (0,1) 1 .projectOldReport = true ∧
    PassageCertificates.check (history ++ [one.event]) t two u (2,3) 1 .projectOldReport = true ∧
    s.budget = 2 ∧ t.budget = 1 ∧ u.budget = 0 ∧ u.obs = some [[2,3],[1],[3]] ∧
    ∀ x : Fin 4, OmegaCodex.Genesis.GenesisReadings.columnReading [[2,3],[1],[3]] x.val =
      (decide (base x = 1)) :: (execute task selected x).2 := by decide

end TiedExample

#print axioms execute_append
#print axioms normal_kernel
#print axioms mem_active
#print axioms active_normal
#print axioms checked_profile
#print axioms checked_trace
#print axioms repaired_paid_positive
#print axioms checked_repair
#print axioms checked_pool_refusal
#print axioms checked_budget_refusal
#print axioms TiedExample.accepted_and_paid
#print axioms TiedExample.two_unit_passage

end Aleph.TaskBoundReplay
