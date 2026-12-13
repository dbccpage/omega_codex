/-
Moonshine.lean — graded-dimension projection is many-to-one.

Two graded products on triples `(a, b, c)` (degree 0, degree 2, degree 4
components respectively) share the identical dimension sequence
`1, 0, 1, 0, 1, 0, …` but differ as products: with parameter `k`, the
degree-2 generator `ε = (0,1,0)` satisfies `ε² = (0,0,k)`, so `k = 0`
and `k = 1` give different multiplications, and no graded multiplicative
map (in the exact sense stated) carries one to the other. The
dimension/coefficient sequence — the forgetful projection — therefore
does not determine the product.

holds_on Terms: core `Rat` arithmetic; hypotheses stated per theorem.
Domain/codomain: carrier `Rat × Rat × Rat`, dimension sequences
`Nat → Nat`.
Does NOT establish: anything about the actual `j`-function, graded
dimensions of any Monster module, or character theory. The arithmetic
`196884 = 196883 + 1` below is labelled arithmetic sanity only: it
checks bookkeeping, it constructs nothing. Cf. LiftForget.lean: this is
projection loss with graded data in place of `Bool → Unit`.
-/

import AlephMonster.Rivals

namespace AlephMonster.Moonshine

/-- Graded product with parameter `k`: degree adds
(0+0→0, 0+2→2, 0+4→4, 2+2→4 via the `k` term; products landing in
degree > 4 are truncated to zero components, as there is no such
component in the carrier). -/
def mulGraded (k : Rat) (x y : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (x.1 * y.1,
   x.1 * y.2.1 + x.2.1 * y.1,
   x.1 * y.2.2 + x.2.2 * y.1 + k * x.2.1 * y.2.1)

/-- The shared dimension sequence: one dimension in each of degrees
0, 2, 4, zero elsewhere. This is the forgetful projection output. -/
def dimSeq : Nat → Nat := fun n =>
  if n = 0 then 1 else if n = 2 then 1 else if n = 4 then 1 else 0

/-- A graded datum: a dimension sequence together with a product.
The projection to `dim` forgets `mul`. -/
structure GradedDatum where
  dim : Nat → Nat
  mul : (Rat × Rat × Rat) → (Rat × Rat × Rat) → (Rat × Rat × Rat)

def datumZero : GradedDatum := ⟨dimSeq, mulGraded 0⟩
def datumOne : GradedDatum := ⟨dimSeq, mulGraded 1⟩

/-- The degree-2 generator squares to `(0,0,k)`: the product remembers
`k` even though the dimension sequence does not. -/
theorem epsilon_sq (k : Rat) :
    mulGraded k (0, 1, 0) (0, 1, 0) = (0, 0, k) := by
  simp [mulGraded, Rat.add_zero, Rat.zero_add]

/-- Both graded products are unital with unit `(1,0,0)` (degree-0
component), for every parameter `k`.

holds_on Terms: core `Rat` arithmetic.
Does NOT establish: associativity or commutativity claims beyond what
is stated here (both hold, but are not needed for projection loss and
are not packaged). -/
theorem mulGraded_one_mul (k : Rat) (x : Rat × Rat × Rat) :
    mulGraded k (1, 0, 0) x = x := by
  obtain ⟨a, b, c⟩ := x
  simp [mulGraded, Rat.add_zero]

theorem mulGraded_mul_one (k : Rat) (x : Rat × Rat × Rat) :
    mulGraded k x (1, 0, 0) = x := by
  obtain ⟨a, b, c⟩ := x
  simp [mulGraded, Rat.add_zero, Rat.zero_add]

/-- Projection loss, packaged: the two graded data have equal dimension
sequences but different products. The coefficient/dimension map is
many-to-one; it loses the product.

holds_on Terms: definitions above; product distinction witnessed at
`ε = (0,1,0)` via `epsilon_sq`.
Does NOT establish: that the two products are non-isomorphic as
ungraded algebras (a separate, stronger claim not made here), or
anything about actual moonshine coefficients. -/
theorem dimension_projection_loses_product :
    datumZero.dim = datumOne.dim ∧ datumZero.mul ≠ datumOne.mul := by
  constructor
  · rfl
  · intro h
    have h1 := congrFun (congrFun h (0, 1, 0)) (0, 1, 0)
    simp only [datumZero, datumOne] at h1
    rw [epsilon_sq 0, epsilon_sq 1] at h1
    have h2 : (0 : Rat) = 1 := congrArg (fun x : Rat × Rat × Rat => x.2.2) h1
    exact (by decide : (0 : Rat) ≠ 1) h2

/-- Stronger graded statement: no multiplicative map from the `k = 1`
product to the `k = 0` product that respects the grading in the exact
sense that `ε` maps into the degree-2 piece and the degree-4 generator
maps to a nonzero degree-4 element. Exact hypotheses are stated;
nothing vaguer is claimed.

holds_on Terms: `mul_pres`, `hε`, `hδ`, `hs` as hypotheses.
Does NOT establish: non-existence of ungraded or grading-violating
maps. -/
theorem no_graded_mul_map_one_to_zero (φ : Rat × Rat × Rat → Rat × Rat × Rat)
    (mul_pres : ∀ x y, φ (mulGraded 1 x y) = mulGraded 0 (φ x) (φ y))
    (t s : Rat)
    (hε : φ (0, 1, 0) = (0, t, 0))
    (hδ : φ (0, 0, 1) = (0, 0, s))
    (hs : s ≠ 0) : False := by
  have h1 : φ (mulGraded 1 (0, 1, 0) (0, 1, 0)) = (0, 0, s) := by
    rw [epsilon_sq 1]
    exact hδ
  rw [mul_pres, hε] at h1
  have h2 : mulGraded 0 (0, t, 0) (0, t, 0) = (0, 0, 0) := by
    simp [mulGraded, Rat.add_zero]
  rw [h2] at h1
  apply hs
  have := congrArg (fun x : Rat × Rat × Rat => x.2.2) h1
  simpa using this.symm

/-! ## Arithmetic sanity (labelled as such; not a construction) -/

/-- Arithmetic sanity only: `196884 = 196883 + 1`. This checks
coefficient bookkeeping; it does not construct a representation, a
graded module, or any part of the Monster. -/
theorem arithmetic_sanity_196884 : 196884 = 196883 + 1 := rfl

/-- Arithmetic sanity only: `196884 - 1 = 196883`. -/
theorem arithmetic_sanity_196883 : 196884 - 1 = 196883 := rfl

end AlephMonster.Moonshine
