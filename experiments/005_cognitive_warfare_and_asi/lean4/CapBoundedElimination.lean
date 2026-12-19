import Init.Data.List.Perm
import Init.Data.List.Find

namespace CapBoundedElimination

private def insertEverywhere (a : α) : List α → List (List α)
  | [] => [[a]]
  | b :: rest => (a :: b :: rest) :: ((insertEverywhere a rest).map (b :: ·))

private theorem insert_split (a : α) (left right : List α) :
    left ++ a :: right ∈ insertEverywhere a (left ++ right) := by
  induction left with
  | nil => cases right <;> simp [insertEverywhere]
  | cons b left ih =>
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, ih, rfl⟩)

private theorem insert_perm {a : α} {order candidate : List α}
    (mem : candidate ∈ insertEverywhere a order) : candidate.Perm (a :: order) := by
  induction order generalizing candidate with
  | nil =>
    simp [insertEverywhere] at mem
    subst candidate
    exact List.Perm.refl _
  | cons b order ih =>
    simp only [insertEverywhere, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | ⟨tail, htail, rfl⟩
    · exact List.Perm.refl _
    · exact (List.Perm.cons b (ih htail)).trans (List.Perm.swap a b order)

def orders : List α → List (List α)
  | [] => [[]]
  | a :: rest => (orders rest).flatMap (insertEverywhere a)

theorem mem_orders_iff_perm (vertices candidate : List α) :
    candidate ∈ orders vertices ↔ candidate.Perm vertices := by
  induction vertices generalizing candidate with
  | nil =>
    simp [orders]
  | cons a vertices ih =>
    simp only [orders, List.mem_flatMap]
    constructor
    · rintro ⟨tail, mem, inserted⟩
      exact (insert_perm inserted).trans (List.Perm.cons a ((ih tail).mp mem))
    · intro perm
      have occurs : a ∈ candidate := perm.mem_iff.mpr List.mem_cons_self
      obtain ⟨left, right, rfl⟩ := List.append_of_mem occurs
      have tailPerm : (left ++ right).Perm vertices :=
        (List.perm_cons a).mp (List.perm_middle.symm.trans perm)
      exact ⟨left ++ right, (ih _).mpr tailPerm, insert_split a left right⟩

def capSearch (fits : List α → Bool) (vertices : List α) : Option (List α) :=
  (orders vertices).find? fits

theorem capSearch_some {fits : List α → Bool} {vertices candidate : List α}
    (found : capSearch fits vertices = some candidate) :
    candidate.Perm vertices ∧ fits candidate = true := by
  unfold capSearch at found
  exact ⟨(mem_orders_iff_perm _ _).mp (List.mem_of_find?_eq_some found),
    List.find?_some found⟩

theorem capSearch_none_iff (fits : List α → Bool) (vertices : List α) :
    capSearch fits vertices = none ↔
      ¬ ∃ candidate, candidate.Perm vertices ∧ fits candidate = true := by
  unfold capSearch
  rw [List.find?_eq_none]
  constructor
  · rintro none ⟨candidate, perm, yes⟩
    have no := none candidate ((mem_orders_iff_perm _ _).mpr perm)
    simp [yes] at no
  · intro impossible candidate mem
    cases valid : fits candidate
    · simp
    · exact False.elim (impossible ⟨candidate, (mem_orders_iff_perm _ _).mp mem, valid⟩)

#print axioms mem_orders_iff_perm
#print axioms capSearch_some
#print axioms capSearch_none_iff

end CapBoundedElimination
