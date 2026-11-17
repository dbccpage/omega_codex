/-!
First BQNF slice for the Atlas.

Oriented finite graphs, integer cochains, and one grouped integer SUM.
The coboundary identity is not a hypothesis of the SUM theorem.
AuthorityEffect: None.
-/

namespace Atlas.Bqnf

structure Edge (V : Type) where
  src : V
  tgt : V

def d0 {V : Type} (α : V → Int) (e : Edge V) : Int :=
  α e.tgt - α e.src

def residual {V : Type} (α : V → Int) (ω : Edge V → Int) (e : Edge V) : Int :=
  ω e - d0 α e

/-- A supplied potential with `ω = d₀α` leaves a zero repair residual on every edge. -/
theorem residual_zero_of_exact {V : Type} (α : V → Int) (e : Edge V) :
    residual α (d0 α) e = 0 := by
  simp [residual, d0]

inductive V3 where
  | a
  | b
  | c
  deriving DecidableEq

def circulation (ω : Edge V3 → Int) : Int :=
  ω ⟨.a, .b⟩ + ω ⟨.b, .c⟩ + ω ⟨.c, .a⟩

theorem circulation_of_coboundary (α : V3 → Int) :
    circulation (d0 α) = 0 := by
  simp [circulation, d0]
  omega

/-- A 3-cycle whose circulation is nonzero admits no potential with `ω = d₀α` on every edge. -/
theorem nonzero_circulation_rules_out_potential
    (ω : Edge V3 → Int) (h : circulation ω ≠ 0) (α : V3 → Int) :
    ¬ (∀ e : Edge V3, residual α ω e = 0) := by
  intro hall
  have edge_eq : ∀ e : Edge V3, ω e = d0 α e := by
    intro e
    have hres := hall e
    simp [residual] at hres
    omega
  have hcirc : circulation ω = circulation (d0 α) := by
    simp [circulation, edge_eq]
  rw [circulation_of_coboundary] at hcirc
  exact h hcirc

structure Tri (V : Type) where
  e01 : Edge V
  e12 : Edge V
  e20 : Edge V

def d1 {V : Type} (ω : Edge V → Int) (t : Tri V) : Int :=
  ω t.e01 + ω t.e12 + ω t.e20

/-- Where a face is declared as a closed oriented boundary, `d₁ ∘ d₀ = 0`. -/
theorem d1_d0_of_declared_face {V : Type} (α : V → Int) (t : Tri V)
    (h01 : t.e01.tgt = t.e12.src) (h12 : t.e12.tgt = t.e20.src)
    (h20 : t.e20.tgt = t.e01.src) :
    d1 (d0 α) t = 0 := by
  simp [d1, d0, h01, h12, h20]
  omega

abbrev Row := String × Int

def groupSum : List Row → String → Int
  | [], _ => 0
  | (g, amount) :: rest, region =>
      (if g = region then amount else 0) + groupSum rest region

theorem groupSum_append (xs ys : List Row) (region : String) :
    groupSum (xs ++ ys) region = groupSum xs region + groupSum ys region := by
  induction xs with
  | nil => simp [groupSum]
  | cons head tail ih =>
    cases head with
    | mk g amount =>
      simp [groupSum, ih]
      split <;> omega

/-- Appending one integer row agrees with recomputing that group's SUM from the resulting list.

This statement does not mention `d1` or `d0`. -/
theorem insert_agrees_with_recomputed_group_sum
    (rows : List Row) (region : String) (amount : Int) :
    groupSum (rows ++ [(region, amount)]) region = groupSum rows region + amount := by
  rw [groupSum_append]
  simp [groupSum]

/-- The same chained face and potential allow two sales lists with unequal group sums. -/
theorem d1_d0_does_not_determine_group_sum
    (α : V3 → Int) (t : Tri V3)
    (h01 : t.e01.tgt = t.e12.src) (h12 : t.e12.tgt = t.e20.src)
    (h20 : t.e20.tgt = t.e01.src) :
    d1 (d0 α) t = 0 ∧
      groupSum [("North", 0)] "North" ≠ groupSum [("North", 1)] "North" := by
  exact ⟨d1_d0_of_declared_face α t h01 h12 h20, by decide⟩

end Atlas.Bqnf
