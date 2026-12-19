/-!
# ANA-001 carrier and symmetry boundary

These are conditional facts about supplied relation carriers and a fixed Boolean
model. They do not construct an S(n) stage sequence or derive a carrier from `<>`.
The directed edge and the symmetric link retain different symmetry. Invariance
of a classifier is stated explicitly and is distinct from general equivariance.

Adapted from the supplied SnTower.lean. The duplicate SnTower_legacy.lean adds
no mathematics and is omitted. Proof bodies are retained.
-/

namespace Anomalon.ANA001.CarrierBoundary

/-- A supplied irreflexive relation witness separates its endpoints. -/
theorem irrefl_witness_ne {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b := by
  intro h
  subst h
  exact hirr a hab

/-- A supplied subsingleton carrier admits no irreflexive relation witness. -/
theorem no_witness_on_subsingleton {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    (hsub : ∀ x y : α, x = y) (a b : α) : ¬ r a b := by
  intro hab
  have h : a = b := hsub a b
  subst h
  exact hirr a hab

/-- The directed cut `D₂` on `Bool`: the single oriented, irreflexive arc `false → true`. -/
def D2 (x y : Bool) : Prop := x = false ∧ y = true

/-- Every endomap of `Bool` preserving and reflecting
`D₂` is the identity: the directed irreflexive cut breaks all permutation symmetry. -/
theorem oriented_rigid (g : Bool → Bool)
    (h : ∀ x y, D2 x y ↔ D2 (g x) (g y)) : ∀ x, g x = x := by
  have hft : D2 (g false) (g true) := (h false true).mp ⟨rfl, rfl⟩
  intro x
  cases x with
  | false => exact hft.1
  | true => exact hft.2

/-- The symmetric link `S₂` on `Bool`: the transposition-invariant distinction `x ≠ y`. -/
def S2 (x y : Bool) : Prop := x ≠ y

/-- Boolean negation is an automorphism of the symmetric link `S₂`. -/
theorem swap_is_S2_automorphism : ∀ x y, S2 x y ↔ S2 (!x) (!y) := by
  intro x y
  cases x <;> cases y <;> simp [S2]

/-- A swap-invariant classifier has equal values on the two endpoints.
This does not exclude nonconstant equivariant maps into a target that also swaps. -/
theorem swapInvariant_classifier_cannot_separate (f : Bool → Bool)
    (hinv : ∀ x, f (!x) = f x) : f false = f true := by
  simpa using (hinv false).symm

end Anomalon.ANA001.CarrierBoundary
