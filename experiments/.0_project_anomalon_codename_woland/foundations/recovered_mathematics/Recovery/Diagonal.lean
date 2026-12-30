import «002_ObstructionAndRepair»

/-! F308, FL043 and FL047 from the GLM recovery. `W` is the polar. -/
namespace Recovered.Diagonal
open ObstructionAndRepair

/-- The row that meets the diagonal gives the fixed point, with no choice. -/
theorem fixed_point {A : Type u} {Y : Type v} (e : A → A → Y) (t : Y → Y)
    (h : ∃ a, ∀ b, e a b = t (e b b)) : ∃ y, t y = y :=
  h.elim fun a ha => ⟨e a a, (ha a).symm⟩

theorem not_a_row {A : Type u} {Y : Type v} (e : A → A → Y) (t : Y → Y)
    (h : ∀ y, t y ≠ y) : ¬ ∃ a, ∀ b, e a b = t (e b b) :=
  fun k => (fixed_point e t k).elim h

/-- The converse fails among monotone maps. Every monotone map of the two-point
chain has a fixed point but one row cannot list both constants. -/
theorem converse_fails :
    (∀ t : Bool → Bool, (t false → t true) → ∃ y, t y = y) ∧
      ¬ ∃ e : Unit → Unit → Bool, ∀ f : Unit → Bool, ∃ a, ∀ b, e a b = f b := by
  constructor
  · intro t h
    cases k : t true
    · exact ⟨false, by cases j : t false <;> simp_all⟩
    · exact ⟨true, k⟩
  · rintro ⟨e, h⟩
    obtain ⟨_, p⟩ := h fun _ => true
    obtain ⟨_, q⟩ := h fun _ => false
    exact Bool.noConfusion ((p ()).symm.trans (q ()))

variable {I : Type u} {Y : Type v} (A : I → Y → Prop)

theorem galois (S : I → Prop) (T : Y → Prop) :
    (∀ y, T y → W A S y) ↔ ∀ i, S i → W (fun y i => A i y) T i :=
  ⟨fun h i s y t => h y t i s, fun h y t i s => h i s y t⟩

theorem polar_triple (S : I → Prop) (y : Y) :
    W A (W (fun y i => A i y) (W A S)) y ↔ W A S y :=
  ⟨fun h i s => h i fun _ k => k i s, fun h _ k => k y h⟩

end Recovered.Diagonal
