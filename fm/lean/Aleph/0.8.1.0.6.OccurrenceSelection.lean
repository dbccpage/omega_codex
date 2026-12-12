import Aleph.«0.8.1.0.3.LastLiteralReportLaws»

/-! Typed selections of ordered occurrences. AuthorityEffect: None. -/

namespace Aleph.FiniteReport.IR

set_option autoImplicit false

universe u

/-- Each output occurrence names an in-bounds input occurrence.
Repeated indices and reordering are allowed. -/
abbrev OccurrenceSelection (inputSize outputSize : Nat) := Fin outputSize → Fin inputSize

namespace OccurrenceSelection

def indices {n m : Nat} (s : OccurrenceSelection n m) : List Nat :=
  List.ofFn fun i => (s i).val

def select {α : Type u} {m : Nat} (xs : List α)
    (s : OccurrenceSelection xs.length m) : List α :=
  List.ofFn fun i => xs[(s i).val]

@[simp] theorem length_select {α : Type u} {m : Nat} (xs : List α)
    (s : OccurrenceSelection xs.length m) : (s.select xs).length = m :=
  List.length_ofFn

@[simp] theorem select_id {α : Type u} (xs : List α) : select xs id = xs :=
  List.ofFn_getElem

/-- Intermediate positions have cardinality `m`. Selection along the two maps
in succession gives the same ordered occurrences as their composite. -/
theorem select_comp {α : Type u} {m k : Nat} (xs : List α)
    (s : OccurrenceSelection xs.length m) (t : OccurrenceSelection m k) :
    select (s.select xs) (fun i => Fin.cast (s.length_select xs).symm (t i)) =
      select xs (s ∘ t) := by
  unfold select
  congr 1
  funext i
  rw [List.getElem_ofFn]
  rfl

theorem selectOccs_indices {m : Nat} (xs : List Nat)
    (s : OccurrenceSelection xs.length m) :
    selectOccs xs s.indices = some (s.select xs) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [indices, select, List.ofFn_succ, List.ofFn_succ, selectOccs,
      List.getElem?_eq_getElem (s 0).isLt]
    exact congrArg (Option.map (xs[(s 0).val] :: ·)) (ih fun i => s i.succ)

private theorem bounds_of_success {xs ixs ys : List Nat}
    (h : selectOccs xs ixs = some ys) : ∀ i ∈ ixs, i < xs.length := by
  induction ixs generalizing ys with
  | nil => simp
  | cons a t ih =>
    cases ha : xs[a]? with
    | none => simp [selectOccs, ha] at h
    | some x =>
      have ha' : a < xs.length := List.getElem?_eq_some_iff.mp ha |>.1
      cases ht : selectOccs xs t with
      | none => simp [selectOccs, ha, ht] at h
      | some v =>
        intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ha'
        · exact ih ht i hi

/-- Successful partial selection is exactly selection by an in-bounds map
whose index column is the original, ordered selector list. -/
theorem selectOccs_iff {xs ixs ys : List Nat} :
    selectOccs xs ixs = some ys ↔
      ∃ s : OccurrenceSelection xs.length ixs.length, s.indices = ixs ∧ s.select xs = ys := by
  constructor
  · intro h
    let s : OccurrenceSelection xs.length ixs.length :=
      fun i => ⟨ixs[i.val], bounds_of_success h _ (List.getElem_mem i.isLt)⟩
    have hi : s.indices = ixs := List.ofFn_getElem
    exact ⟨s, hi, Option.some.inj ((selectOccs_indices xs s).symm.trans ((congrArg (selectOccs xs) hi).trans h))⟩
  · rintro ⟨s, hi, rfl⟩
    exact (congrArg (selectOccs xs) hi).symm.trans (selectOccs_indices xs s)

/-- Restricting a normalized column by a typed selector always succeeds and
returns the normalization of the selected column. -/
theorem restrictCert_indices {m : Nat} (xs : List Nat)
    (s : OccurrenceSelection xs.length m) :
    restrictCert (normalizeColumn xs) s.indices = some (normalizeColumn (s.select xs)) := by
  rw [restrict_agrees, restrictColumn, selectOccs_indices]
  rfl

end OccurrenceSelection
end Aleph.FiniteReport.IR
