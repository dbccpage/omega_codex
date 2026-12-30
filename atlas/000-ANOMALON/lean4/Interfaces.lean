/-! FL065, FL066, FL076. Use V = I ⊕ J for row and column ports.
Positive and negative evidence are independent relations, so contradictory logs are legal inputs. -/
namespace Recovered.Interfaces
variable {V T : Type} (pos neg : V → V → Prop)

inductive Linked : V → V → Prop where
  | edge {x y} : pos x y → Linked x y
  | refl (x) : Linked x x
  | symm {x y} : Linked x y → Linked y x
  | trans {x y z} : Linked x y → Linked y z → Linked x z

def components : Setoid V :=
  ⟨Linked pos, ⟨.refl, .symm, .trans⟩⟩

def Realizes (f : V → T) :=
  (∀ x y, pos x y → f x = f y) ∧ ∀ x y, neg x y → f x ≠ f y

theorem constant {f : V → T} (h : ∀ x y, pos x y → f x = f y) {x y}
    (p : Linked pos x y) : f x = f y := by
  induction p with
  | edge e => exact h _ _ e
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

theorem feasible :
    (∃ (T : Type) (f : V → T), Realizes pos neg f) ↔
      ∀ x y, neg x y → ¬ Linked pos x y := by
  constructor
  · rintro ⟨_, _, h⟩ x y e l
    exact h.2 x y e (constant pos h.1 l)
  · exact fun h => ⟨_, Quotient.mk (components pos),
      fun _ _ e => Quotient.sound (Linked.edge e),
      fun x y e eq => h x y e (Quotient.exact eq)⟩

def Adj (a b : Quotient (components pos)) :=
  ∃ x y, neg x y ∧ Quotient.mk _ x = a ∧ Quotient.mk _ y = b

def Colorable (k : Nat) :=
  ∃ c : Quotient (components pos) → Fin k, ∀ a b, Adj pos neg a b → c a ≠ c b

/-- Equality for every palette, including k = 0, identifies the two minima. -/
theorem types_iff_colors (k : Nat) :
    (∃ f : V → Fin k, Realizes pos neg f) ↔ Colorable pos neg k := by
  constructor
  · rintro ⟨f, h⟩
    refine ⟨Quotient.lift f (fun _ _ => constant pos h.1), ?_⟩
    rintro _ _ ⟨x, y, e, rfl, rfl⟩
    exact h.2 x y e
  · rintro ⟨c, h⟩
    exact ⟨fun x => c (Quotient.mk _ x),
      fun _ _ e => congrArg c (Quotient.sound (Linked.edge e)),
      fun x y e => h _ _ ⟨x, y, e, rfl, rfl⟩⟩

/-- Any proposed union-find output can be checked using its component invariant. -/
theorem check_roots (root : V → V)
    (inv : ∀ x y, root x = root y ↔ Linked pos x y) :
    Realizes pos neg root ↔ ∃ (T : Type) (f : V → T), Realizes pos neg f := by
  rw [feasible]
  exact ⟨fun h x y n l => h.2 x y n ((inv x y).mpr l),
    fun h => ⟨fun x y e => (inv x y).mpr (.edge e),
      fun x y n eq => h x y n ((inv x y).mp eq)⟩⟩


section Merge
variable [DecidableEq V]

/-- Simple reference implementation. The old component of y takes x's label.
No rank or path compression complexity claim. -/
def roots : List (V × V) → V → V
  | [] => id
  | (x,y) :: es =>
    let old := roots es
    fun z => if old z = old y then old x else old z

theorem roots_correct (es : List (V × V)) (x y : V) :
    roots es x = roots es y ↔ Linked (fun a b => (a,b) ∈ es) x y := by
  have invariant (es : List (V × V)) :
      (∀ a b, (a,b) ∈ es → roots es a = roots es b) ∧
      (∀ (T : Type) (f : V → T), (∀ a b, (a,b) ∈ es → f a = f b) →
        ∀ a, f (roots es a) = f a) := by
    induction es with
    | nil => simp [roots]
    | cons e es ih =>
      obtain ⟨i,j⟩ := e
      constructor
      · intro a b ab
        rw [roots]
        rcases List.mem_cons.mp ab with eq | h
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          simp
        · simp [ih.1 a b h]
      · intro T f h a
        have old := ih.2 T f (fun u v uv => h u v (by simp [uv]))
        rw [roots]
        dsimp only
        split
        · rename_i eq
          exact (old i).trans ((h i j (by simp)).trans
            ((old j).symm.trans ((congrArg f eq.symm).trans (old a))))
        · exact old a
  let rel := fun a b => (a,b) ∈ es
  have same := (invariant es).2 _ (Quotient.mk (components rel))
    (fun _ _ h => Quotient.sound (Linked.edge h))
  refine ⟨fun eq => Quotient.exact (s := components rel) (a := x) (b := y) ?_, constant _ (invariant es).1⟩
  exact (same x).symm.trans ((congrArg (Quotient.mk (components rel)) eq).trans (same y))

def consistent (yes no : List (V × V)) :=
  no.all fun e => roots yes e.1 != roots yes e.2

theorem consistent_iff (yes no : List (V × V)) :
    consistent yes no = true ↔
    ∃ (T : Type) (f : V → T), Realizes (fun x y => (x,y) ∈ yes) (fun x y => (x,y) ∈ no) f := by
  simp only [consistent, List.all_eq_true, bne_iff_ne, ne_eq, roots_correct, feasible]
  exact ⟨fun h x y => h (x,y), fun h ⟨x,y⟩ => h x y⟩

theorem log_controls :
    consistent [(0,1),(2,1),(2,3)] [(0,3)] = false ∧
    consistent [(0,1),(0,1)] [(0,1)] = false ∧
    consistent [(0,1),(0,1)] [(0,3)] = true := by decide

end Merge
end Recovered.Interfaces
