import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

def IsRiemannGenus (k F : Type) [Field k] [Field F] [Algebra k F] (γ : ℤ) : Prop :=
  (∀ D : Dv k F, deg D + 1 - γ ≤ dm k (LL D)) ∧ ∃ D : Dv k F, deg D + 1 - γ = dm k (LL D)

variable (k F) in
def AA : Submodule k (Place k F → F) where
  carrier := {α | {V : Place k F | α V ∉ V.1}.Finite}
  zero_mem' := by simp
  add_mem' := fun {α β} ha hb => (Set.Finite.union ha hb).subset fun V hV => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hV (add_mem h.1 h.2)
  smul_mem' := fun c α ha => ha.subset fun V hV h => hV (by
    rw [Pi.smul_apply, Algebra.smul_def]; exact mul_mem (V.2.1 c) h)

def WeilFormsOfDivisor (D : Dv k F) : Submodule k (AA k F →ₗ[k] k) where
  carrier := {ω | (∀ α : AA k F, (∀ V : Place k F, α.1 V = 0 ∨ -D V ≤ ord V (α.1 V)) → ω α = 0) ∧
    ∀ (α : AA k F) (f : F), (∀ V : Place k F, α.1 V = f) → ω α = 0}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨fun α h => by simp [ha.1 α h, hb.1 α h], fun α f h => by simp [ha.2 α f h, hb.2 α f h]⟩
  smul_mem' := fun c a ha => ⟨fun α h => by simp [ha.1 α h], fun α f h => by simp [ha.2 α f h]⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
