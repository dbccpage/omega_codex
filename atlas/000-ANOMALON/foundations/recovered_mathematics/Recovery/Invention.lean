import «002_ObstructionAndRepair»

/-! FL005, FL020, F240 and F366 from the GLM recovery. The closure is `Gen` and
every exclusion is an instance of `gen_sub_invariant`. -/
namespace Recovered.Invention
open ObstructionAndRepair

abbrev Point := Nat × Nat × Nat

inductive Op | add | mul | zero | one | half

/-- Componentwise operations. `half` acts on even points and is the identity elsewhere. -/
def ops (o : Op) (a : Fin 2 → Point) : Point :=
  let u := a 0
  let v := a 1
  match o with
  | .add => (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)
  | .mul => (u.1 * v.1, u.2.1 * v.2.1, u.2.2 * v.2.2)
  | .zero => (0, 0, 0)
  | .one => (1, 1, 1)
  | .half => if u.1 % 2 = 0 ∧ u.2.1 % 2 = 0 ∧ u.2.2 % 2 = 0
      then (u.1 / 2, u.2.1 / 2, u.2.2 / 2) else u

def Seeds (v : Point) := v = (2, 0, 0) ∨ v = (0, 2, 0) ∨ v = (0, 0, 2)

/-- FL005. Ring operations keep the coordinates equal mod 2, so (0,1,0) needs
the new operation. -/
theorem halving_needed :
    ¬ Gen (ar := fun _ : {o : Op // o ≠ .half} => 2) (fun o => ops o.1) Seeds (0, 1, 0) ∧
      Gen (ar := fun _ => 2) ops Seeds (0, 1, 0) := by
  constructor
  · intro h
    have := gen_sub_invariant _ _ (fun u : Point => u.1 % 2 = u.2.1 % 2)
      (by rintro _ (rfl | rfl | rfl) <;> rfl) ?_ _ h
    · exact absurd this (by decide)
    · rintro ⟨o, ne⟩ a i
      have h0 := i 0
      have h1 := i 1
      cases o with
      | add => simp only [ops]; omega
      | mul => simp only [ops]; rw [Nat.mul_mod, h0, h1, ← Nat.mul_mod]
      | zero => rfl
      | one => rfl
      | half => exact absurd rfl ne
  · exact Gen.app (ar := fun _ => 2) (ω := ops) Op.half (fun _ => (0, 2, 0))
      fun _ => .base (.inr (.inl rfl))

/-- FL020. `g` breaks the invariant {0} but 2 stays unreachable. -/
theorem breaking_is_not_reaching :
    let g : Fin 3 → Fin 3 := fun x => if x = 0 then 1 else x
    g 0 ≠ 0 ∧ ¬ Gen (ar := fun _ : Unit => 1) (fun _ a => g (a 0)) (· = 0) 2 := by
  intro g
  refine ⟨by decide, fun h => ?_⟩
  exact gen_sub_invariant _ _ (· ≠ 2) (by rintro _ rfl; decide)
    (fun _ a i => by have := i 0; revert this; generalize a 0 = x; revert x; decide) _ h rfl

/-- F366. The closure stays inside P although `g` does not preserve P. Filtering
operations by preservation would discard this solution. -/
theorem reachable_protection :
    let g : Fin 4 → Fin 4 := fun x => if x ≤ 1 then 1 else 3
    let P := fun x : Fin 4 => x ≤ 2
    let G := Gen (ar := fun _ : Unit => 1) (fun _ a => g (a 0)) (· = 0)
    G 1 ∧ (∀ x, G x → P x) ∧ ¬ ∀ x, P x → P (g x) := by
  intro g P G
  refine ⟨.app () (fun _ => 0) fun _ => .base rfl, fun x h => ?_, by decide⟩
  have : x ≤ 1 := gen_sub_invariant _ _ (· ≤ 1) (by rintro _ rfl; decide)
    (fun _ a i => by have := i 0; revert this; generalize a 0 = x; revert x; decide) _ h
  exact Nat.le_trans this (by decide)

/-- F240 for every arity. Constants, projections, AND and OR generate only
monotone functions, so no negated projection. -/
theorem no_negation {I : Type} (i : I) :
    ¬ Gen (ar := fun _ : Bool => 2)
      (fun o (a : Fin 2 → (I → Bool) → Bool) x => cond o (a 0 x && a 1 x) (a 0 x || a 1 x))
      (fun f => (∃ b, f = fun _ => b) ∨ ∃ j, f = fun x => x j) (fun x => !x i) := by
  intro h
  have := gen_sub_invariant _ _
    (fun f => f (fun _ => false) = true → f (fun _ => true) = true) ?_ ?_ _ h rfl
  · exact Bool.noConfusion this
  · rintro _ (⟨b, rfl⟩ | ⟨j, rfl⟩)
    · exact id
    · exact fun _ => rfl
  · intro o a k
    have h0 := k 0
    have h1 := k 1
    cases o
    · simp only [cond, Bool.or_eq_true]; exact Or.imp h0 h1
    · simp only [cond, Bool.and_eq_true]; exact And.imp h0 h1

end Recovered.Invention
