import Init

set_option autoImplicit false

/-!
Finite controls for the genesis reading of the GRH-compression debate.

These are Rat and Nat identities. They do not state `RiemannZetaZerosOnLine`,
`DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, or
`PrimitiveDirichletLZerosOnLine`. The coefficient bound at `2/3`, transport
onto `HeightLe`, and the compact contest score are not theorems here.
-/

namespace GRH.Genesis.FiveControls

def F (s : Rat) : Rat := (4 * s - 1) * (4 * s - 3)

theorem F_values :
    F ((1 : Rat) / 4) = 0 ∧
      F ((3 : Rat) / 4) = 0 ∧
      F ((1 : Rat) / 2) = -1 := by
  unfold F
  with_unfolding_all decide

/-- Samples of `F (1 - s) = F s`. The three required values are `F_values`. -/
theorem F_reflect_samples :
    F (1 - 0) = F 0 ∧
      F (1 - 5) = F 5 ∧
      F (1 - (1 : Rat) / 2) = F ((1 : Rat) / 2) := by
  unfold F
  with_unfolding_all decide

def G (s : Rat) : Rat := s * (s - 4)

theorem G_sym (s : Rat) : G s = G (4 - s) := by
  unfold G
  have hsub : 4 - s - 4 = -s := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc,
      Rat.add_comm (-s) (-4), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  rw [hsub]
  have hneg : -(4 - s) = s - 4 := by
    rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
  calc
    s * (s - 4) = s * -(4 - s) := by rw [hneg]
    _ = -(s * (4 - s)) := by rw [Rat.mul_neg]
    _ = -((4 - s) * s) := by rw [Rat.mul_comm]
    _ = (4 - s) * -s := by rw [← Rat.mul_neg]

theorem G_zero : G 0 = 0 := by
  unfold G
  with_unfolding_all decide

theorem G_half_ne : G ((1 : Rat) / 2) ≠ 0 := by
  unfold G
  with_unfolding_all decide

theorem G_model :
    G 0 = 0 ∧ G 4 = 0 ∧ G 2 = -4 ∧ G ((1 : Rat) / 2) = -((7 : Rat) / 4) := by
  unfold G
  with_unfolding_all decide

theorem two_plus_two_plus_two : (2 + 2 + 2 : Nat) = 3 + 3 := rfl

theorem squared_displacement_and_mean :
    (((1 : Rat) / 4) - ((1 : Rat) / 2)) ^ 2 +
        (((3 : Rat) / 4) - ((1 : Rat) / 2)) ^ 2 = (1 : Rat) / 8 ∧
      (((1 : Rat) / 4) + ((3 : Rat) / 4)) / 2 = (1 : Rat) / 2 := by
  with_unfolding_all decide

/-- Head share 3 is not the equal share of budget 4, and 5+1 fails that budget. -/
theorem unequal_shares_budget :
    ((3 : Rat) + 1 = 4) ∧
      ((3 : Rat) ≠ 4 / 2) ∧
      ¬ ((5 : Rat) + 1 ≤ 4) := by
  with_unfolding_all decide

/-- A scalar 1 added after charge 4 is not the charge. -/
theorem scalar_after_charge : (1 : Rat) + 4 ≠ 4 := by
  with_unfolding_all decide

abbrev Slot := Bool

def collides {α : Type} (report : Slot → α) : Prop :=
  report false = report true

def needsDiffer {β : Type} (need : Slot → β) : Prop :=
  need false ≠ need true

def obstructs {α β : Type} (report : Slot → α) (need : Slot → β) : Prop :=
  collides report ∧ needsDiffer need

theorem collision_obstructs_only_when_needs_differ
    {α β : Type} (report : Slot → α) (need : Slot → β) :
    (obstructs report need → needsDiffer need) ∧
      (collides report → (obstructs report need ↔ needsDiffer need)) :=
  ⟨fun h => h.2, fun hcol => ⟨fun h => h.2, fun h => ⟨hcol, h⟩⟩⟩

def reportCollide : Slot → Nat := fun _ => 0

def needDiffer : Slot → Nat
  | false => 0
  | true => 1

def needAgree : Slot → Nat := fun _ => 0

theorem finite_collision :
    (collides reportCollide ∧ obstructs reportCollide needDiffer) ∧
      (collides reportCollide ∧ ¬ obstructs reportCollide needAgree) := by
  unfold obstructs needsDiffer collides reportCollide needDiffer needAgree
  decide

end GRH.Genesis.FiveControls

#print axioms GRH.Genesis.FiveControls.F_values
#print axioms GRH.Genesis.FiveControls.F_reflect_samples
#print axioms GRH.Genesis.FiveControls.G_sym
#print axioms GRH.Genesis.FiveControls.G_zero
#print axioms GRH.Genesis.FiveControls.G_half_ne
#print axioms GRH.Genesis.FiveControls.G_model
#print axioms GRH.Genesis.FiveControls.two_plus_two_plus_two
#print axioms GRH.Genesis.FiveControls.squared_displacement_and_mean
#print axioms GRH.Genesis.FiveControls.unequal_shares_budget
#print axioms GRH.Genesis.FiveControls.scalar_after_charge
#print axioms GRH.Genesis.FiveControls.collision_obstructs_only_when_needs_differ
#print axioms GRH.Genesis.FiveControls.finite_collision
