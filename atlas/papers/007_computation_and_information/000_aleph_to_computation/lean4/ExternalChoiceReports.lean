import NS1.Picks

namespace ComputationReview.ChoiceReports

variable {ι α : Type} [DecidableEq ι] [DecidableEq α]

/-- Which untouched values must agree with the requested report? -/
def Untouched (visible : Finset ι) (schedule : List ι) (initial target : ι → α) : Prop :=
  ∀ j ∈ visible, j ∉ schedule → initial j = target j

/-- An overwritten or unread write may take any listed option. The final
    write to a visible key must take the target value, including its multiplicity. -/
def factor (opts : ι → List α) (visible : Finset ι) (target : ι → α) : List ι → Nat
  | [] => 1
  | i :: tail =>
    (if i ∉ visible ∨ i ∈ tail then (opts i).length else (opts i).count (target i)) *
      factor opts visible target tail

omit [DecidableEq α] in
private theorem untouched_update (visible : Finset ι) (tail : List ι)
    (initial target : ι → α) (i : ι) (a : α) :
    Untouched visible tail (Function.update initial i a) target ↔
      Untouched visible (i :: tail) initial target ∧ (i ∉ visible ∨ i ∈ tail ∨ a = target i) := by
  constructor
  · intro h
    constructor
    · intro j hj absent
      have ne : j ≠ i := by
        intro eq
        subst j
        exact absent List.mem_cons_self
      have ht : j ∉ tail := fun m => absent (List.mem_cons_of_mem i m)
      simpa [Function.update_of_ne ne] using h j hj ht
    · by_cases hv : i ∈ visible
      · by_cases ht : i ∈ tail
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr (by simpa using h i hv ht))
      · exact Or.inl hv
  · rintro ⟨h, choice⟩ j hj absent
    by_cases eq : j = i
    · subst j
      have chosen := (choice.resolve_left (fun h => h hj)).resolve_left absent
      simpa using chosen
    · rw [Function.update_of_ne eq]
      exact h j hj (by simp [eq, absent])

omit [DecidableEq α] in
private theorem sum_branches (choices : List α) (branches : α → List β) (readout : β → Nat) :
    ((choices.flatMap branches).map readout).sum =
      (choices.map fun a => ((branches a).map readout).sum).sum := by
  induction choices with
  | nil => simp
  | cons a choices ih => simp [List.flatMap_cons, ih]

private theorem sum_hits (xs : List α) (target : α) (weight : Nat) :
    (xs.map (fun x => if x = target then weight else 0)).sum = xs.count target * weight := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    by_cases h : a = target
    · subst a
      simp [ih, Nat.succ_mul, Nat.add_comm]
    · simp [h, ih]

open Classical in
/-- Count exactly those histories of the original NS1.funs whose last writes
    give the requested report on an arbitrary finite observation domain. -/
theorem history_count (opts : ι → List α) (visible : Finset ι)
    (target initial : ι → α) (schedule : List ι) :
    ((NS1.funs opts initial schedule).map fun f =>
      if ∀ j ∈ visible, f j = target j then 1 else 0).sum =
      if Untouched visible schedule initial target then factor opts visible target schedule else 0 := by
  classical
  induction schedule generalizing initial with
  | nil => simp [NS1.funs, Untouched, factor]
  | cons i tail ih =>
    rw [NS1.funs, sum_branches]
    simp only [ih, untouched_update]
    by_cases compatible : Untouched visible (i :: tail) initial target
    · simp only [compatible, true_and, if_true, factor]
      by_cases invisible : i ∉ visible
      · simp [invisible]
      · by_cases overwritten : i ∈ tail
        · simp [overwritten]
        · simpa [invisible, overwritten] using sum_hits (opts i) (target i) (factor opts visible target tail)
    · simp [compatible]

#print axioms history_count

end ComputationReview.ChoiceReports
