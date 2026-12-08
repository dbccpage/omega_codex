import Std.Tactic

namespace PairwiseGlobalObstruction

structure Point where
  a : Bool
  b : Bool
  c : Bool

def ab (x : Point) : Prop := x.a = x.b
def bc (x : Point) : Prop := x.b = x.c
def ca (x : Point) : Prop := x.c ≠ x.a

theorem pairs_satisfiable :
    (∃ x, ab x ∧ bc x) ∧ (∃ x, bc x ∧ ca x) ∧ (∃ x, ca x ∧ ab x) := by
  exact ⟨⟨⟨false, false, false⟩, rfl, rfl⟩,
    ⟨⟨true, false, false⟩, rfl, by unfold ca; decide⟩,
    ⟨⟨false, false, true⟩, by unfold ca; decide, rfl⟩⟩

theorem singleton_projections_full (v : Bool) :
    (∃ x, ab x ∧ x.a = v ∧ x.b = v) ∧
    (∃ x, bc x ∧ x.b = v ∧ x.c = v) ∧
    (∃ x, ca x ∧ x.a = v) ∧ (∃ x, ca x ∧ x.c = v) := by
  have different : (!v) ≠ v := by cases v <;> decide
  exact ⟨⟨⟨v, v, v⟩, rfl, rfl, rfl⟩,
    ⟨⟨v, v, v⟩, rfl, rfl, rfl⟩,
    ⟨⟨v, v, !v⟩, different, rfl⟩,
    ⟨⟨!v, v, v⟩, Ne.symm different, rfl⟩⟩

theorem no_global_assignment : ¬ ∃ x, ab x ∧ bc x ∧ ca x := by
  rintro ⟨x, hab, hbc, hca⟩
  exact hca (Eq.trans hab hbc).symm

#print axioms pairs_satisfiable
#print axioms singleton_projections_full
#print axioms no_global_assignment

end PairwiseGlobalObstruction
