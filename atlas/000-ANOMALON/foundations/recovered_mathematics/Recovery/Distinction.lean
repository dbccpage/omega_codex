import «001_RepresentationAndDemand»

/-! D1a, D1b, FL001, FL002, FL015 and FL021 from the GLM recovery. -/
namespace Recovered.Distinction
open RepresentationAndDemand

/-- Not being apart is an equivalence when apartness is cotransitive. -/
theorem indist_equiv {α : Type u} {apart : Rel α} (irr : ∀ x, ¬ apart x x)
    (symm : ∀ x y, apart x y → apart y x)
    (cot : ∀ x y z, apart x z → apart x y ∨ apart y z) :
    IsEquivRel (fun x y => ¬ apart x y) :=
  ⟨irr, fun _ _ h k => h (symm _ _ k), fun _ _ _ h k l => (cot _ _ _ l).elim h k⟩

/-- Without cotransitivity it can fail to be transitive, and it does not
preserve a predicate added later. -/
theorem tolerance :
    let apart := fun x y : Fin 3 => (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
    (∀ x, ¬ apart x x) ∧ (∀ x y, apart x y → apart y x) ∧
      ¬ apart 0 1 ∧ ¬ apart 1 2 ∧ apart 0 2 ∧ ∃ p : Fin 3 → Bool, p 0 ≠ p 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, (· == 0), by decide⟩

/-- A label agrees across every step exactly when it factors through the quotient
by the generated equivalence. -/
theorem invariant_iff_factors {α : Type u} {β : Type v} (R : α → α → Prop) (d : α → β) :
    (∀ x y, R x y → d x = d y) ↔ ∃ f : Quot R → β, ∀ x, f (Quot.mk R x) = d x :=
  ⟨fun h => ⟨Quot.lift d h, fun _ => rfl⟩,
   fun ⟨f, h⟩ x y r => (h x).symm.trans ((congrArg f (Quot.sound r)).trans (h y))⟩

/-- The orbit case, for iterates of one map. -/
theorem orbit_label {X : Type u} {β : Type v} (L : X → β) (σ : X → X)
    (h : ∀ x, L (σ x) = L x) (x : X) (n : Nat) : L (n.repeat σ x) = L x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (h _).trans ih

theorem kernel_pair {X : Type u} {P : Type v} {D : Type w} (p : X → P) (d : X → D) (x y : X) :
    (p x, d x) = (p y, d y) ↔ p x = p y ∧ d x = d y := Prod.mk.injEq .. ▸ .rfl

/-- One XOR share fits either bit. Both shares determine it. -/
theorem xor_shares :
    (∀ v x : Bool, ∃ r, (x ^^ r) = v) ∧ ∀ r x : Bool, (r ^^ (x ^^ r)) = x := by decide

theorem change_without_response :
    ∃ (step out : Bool → Bool), step ≠ id ∧ ∀ s, out (step s) = out s :=
  ⟨not, fun _ => true, fun h => Bool.noConfusion (congrFun h true), fun _ => rfl⟩

/-- A fixed table is right on every input under one warrant and wrong on every
input under the other. -/
theorem table_without_retention :
    let demand := fun w x y : Bool => (x == y) ^^ w
    (∀ x y, (x == y) = demand false x y) ∧ ∀ x y, (x == y) ≠ demand true x y := by decide

end Recovered.Distinction
