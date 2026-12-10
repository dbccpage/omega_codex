import Aleph.«0.2.2.0.1.FiniteReportNormalForm»

/-!
# Finite report certificates

A row contains a natural-number source identifier and its reported value.
The list is the supplied enumeration. Repeated source identifiers must
report the same value. A certificate contains one class label for each row.
Its meaning compares positions inside this list, including repeated rows.
-/

namespace Aleph.FiniteReport.IR

open Reasoning.ObserverResolution

abbrev Rows := List (Nat × Nat)

def domain (rows : Rows) : List Nat := rows.map Prod.fst

/-- The fallback extends the finite table to the presentation type for
`fiberIdx`. The checker verifies every lookup at a supplied source. -/
def read (rows : Rows) (x : Nat) : Nat := (rows.lookup x).getD 0

def consistent (rows : Rows) : Bool :=
  rows.all fun (x, value) => rows.lookup x == some value

def labels (rows : Rows) : List Nat := canonicalLabels (domain rows) (read rows)

def check (rows : Rows) (certificate : List Nat) : Bool :=
  consistent rows && (certificate == labels rows)

theorem check_exact (rows : Rows) (certificate : List Nat) :
    check rows certificate = true ↔
      (∀ r ∈ rows, rows.lookup r.1 = some r.2) ∧ certificate = labels rows := by
  simp [check, consistent]

theorem read_row {rows : Rows} {r : Nat × Nat} (h : consistent rows = true) (hr : r ∈ rows) :
    read rows r.1 = r.2 := by
  have lookup := (List.all_eq_true.mp h) r hr
  change (rows.lookup r.1 == some r.2) = true at lookup
  simp [read, beq_iff_eq.mp lookup]

/-- Acceptance certifies the exact number of rows and the equality relation
on their actual recorded values. -/
theorem check_sound {rows : Rows} {certificate : List Nat}
    (h : check rows certificate = true) :
    certificate.length = rows.length ∧
      ∀ i j : Fin rows.length, certificate[i.val]? = certificate[j.val]? ↔
        rows[i].2 = rows[j].2 := by
  have hc : consistent rows = true := (Bool.and_eq_true_iff.mp h).1
  obtain ⟨_, rfl⟩ := (check_exact rows certificate).mp h
  refine ⟨by simp [labels, canonicalLabels, domain], ?_⟩
  intro i j
  have hi : i.val < (domain rows).length := by simp [domain]
  have hj : j.val < (domain rows).length := by simp [domain]
  have eq := canonicalLabels_kernel (domain rows) (read rows) ⟨i.val, hi⟩ ⟨j.val, hj⟩
  simpa [labels, domain, read_row hc (List.getElem_mem i.isLt),
    read_row hc (List.getElem_mem j.isLt)] using eq

/-- Re-use the source identifiers and replace their values by the fiber indices. -/
def normalizedRows (rows : Rows) : Rows :=
  (domain rows).map fun x => (x, fiberIdx (domain rows) (read rows) x)

private theorem lookup_graph (D : List Nat) (f : Nat → Nat) {x : Nat} (hx : x ∈ D) :
    (D.map fun a => (a, f a)).lookup x = some (f x) := by
  induction D with
  | nil => cases hx
  | cons a D ih =>
    change (match x == a with
      | true => some (f a)
      | false => (D.map fun b => (b, f b)).lookup x) = some (f x)
    cases compared : x == a with
    | true =>
      exact congrArg (fun b => some (f b)) (beq_iff_eq.mp compared).symm
    | false =>
      have ht : x ∈ D := (List.mem_cons.mp hx).resolve_left (beq_eq_false_iff_ne.mp compared)
      exact ih ht

private theorem normalized_domain (rows : Rows) :
    domain (normalizedRows rows) = domain rows := by
  simp [domain, normalizedRows, List.map_map, Function.comp_def]

theorem normalizedRows_consistent (rows : Rows) : consistent (normalizedRows rows) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  exact beq_iff_eq.mpr (lookup_graph (domain rows) _ ha)

/-- The serialized label word re-embeds on the same identifiers. A complete
round trip through the finite table preserves the label word. -/
theorem normalizedRows_idempotent (rows : Rows) : labels (normalizedRows rows) = labels rows := by
  unfold labels
  rw [normalized_domain]
  apply (canonicalLabels_eq_iff _ _ _).mpr
  intro x hx y hy
  have atKey (a : Nat) (ha : a ∈ domain rows) :
      read (normalizedRows rows) a = fiberIdx (domain rows) (read rows) a := by
    simp [read, normalizedRows, lookup_graph _ _ ha]
  rw [atKey x hx, atKey y hy, fiberIdx_eq_iff _ _ hx hy]

#print axioms check_exact
#print axioms check_sound
#print axioms normalizedRows_consistent
#print axioms normalizedRows_idempotent

end Aleph.FiniteReport.IR
