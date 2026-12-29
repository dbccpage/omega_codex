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

Cycle 3-4 rewire: the dimension projection is named `forgetToDimSeq`
and read through the Engine interface — `datumZero`/`datumOne` are a
residual pair, the product datum does not factor through the dimension
sequence (`Engine.collision_blocks_factors`), and adjoining the product
(`Engine.refineForget`) separates them.  `no_graded_mul_map_one_to_zero`
is *not* a corollary of the collision theorem (a graded map between the
two products is not a factorization of a datum through the projection);
it is retained with its direct proof and labelled as the stronger,
separate statement.  An equivariant refinement is added: finite
`Z/2`-graded modules (scalar `±1` action per graded piece) with
identical graded dimensions and identical identity traces but distinct
nontrivial-element traces, so the trace datum does not factor through
graded dimensions, while `(dims, trace)` strictly refines `dims`.
-/

import AlephMonster.Rivals
import AlephMonster.Engine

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


/-! ## Engine rewire: `forgetToDimSeq` and its residual fiber -/

/-- The dimension-sequence projection, as an Engine forgetful map.
It retains `dim` exactly and forgets `mul` entirely. -/
def forgetToDimSeq (d : GradedDatum) : Nat → Nat := d.dim

theorem datumZero_ne_datumOne : datumZero ≠ datumOne := by
  intro h
  exact dimension_projection_loses_product.2 (congrArg GradedDatum.mul h)

/-- The two graded data form a residual pair for `forgetToDimSeq`. -/
theorem residual_datumZero_datumOne :
    Engine.Residual forgetToDimSeq datumZero datumOne :=
  ⟨rfl, datumZero_ne_datumOne⟩

/-- The product does not factor through the dimension sequence: no
function of the coefficient/dimension sequence recovers the product.
Engine collision theorem applied to the residual pair above. -/
theorem mul_not_factors_forgetToDimSeq :
    ¬ Engine.Factors forgetToDimSeq (fun d : GradedDatum => d.mul) :=
  Engine.collision_blocks_factors (a := datumZero) (b := datumOne) rfl
    dimension_projection_loses_product.2

/-- Projection loss in Engine form, packaged with the original
statement: equal dimension sequences, different products, residual
pair, and no factorization of the product through the projection. -/
theorem dimension_projection_loses_product_engine :
    datumZero.dim = datumOne.dim ∧ datumZero.mul ≠ datumOne.mul ∧
    Engine.Residual forgetToDimSeq datumZero datumOne ∧
    ¬ Engine.Factors forgetToDimSeq (fun d : GradedDatum => d.mul) :=
  ⟨dimension_projection_loses_product.1,
   dimension_projection_loses_product.2,
   residual_datumZero_datumOne,
   mul_not_factors_forgetToDimSeq⟩

/-- Adjoining the product (Engine refinement) separates the pair:
strict shrinkage of the residual at this collision. -/
theorem refinement_strict_datumZero_datumOne :
    Engine.Residual forgetToDimSeq datumZero datumOne ∧
    ¬ Engine.Residual
        (Engine.refineForget forgetToDimSeq
          (fun d : GradedDatum => d.mul))
        datumZero datumOne :=
  Engine.refinement_strict_at_collision residual_datumZero_datumOne
    dimension_projection_loses_product.2

/-! ## Equivariant trace refinement (`G = Z/2`)

A finite `Z/2`-graded module in the scalar-action sense: graded
dimensions `dim n`, and the nontrivial group element acting on the
degree-`n` piece as the scalar `sign n`, with the priced relation
`sign n * sign n = 1` (i.e. `g² = 1`).  For scalar action the trace is
exactly `Tr_g|_n = sign n * dim n`, and `Tr_1|_n = dim n`.

holds_on Terms: `sign_sq` is the priced `g² = 1` relation; traces are
defined by the displayed formulas.
Does NOT establish: anything about matrix actions on
higher-dimensional pieces beyond scalar `±I`, character theory, or any
Monster module.  The examples have `dim n ≤ 1`, but the structure and
trace formula are stated for arbitrary `dim` under scalar action. -/

structure Z2GradedModule where
  dim : Nat → Nat
  sign : Nat → Rat
  sign_sq : ∀ n, sign n * sign n = 1

/-- Forget to graded dimensions only. -/
def forgetDims (m : Z2GradedModule) : Nat → Nat := m.dim

/-- Identity-element trace per degree: `Tr_1|_n = dim n`. -/
def traceId (m : Z2GradedModule) (n : Nat) : Rat := (m.dim n : Rat)

/-- Nontrivial-element trace per degree: `Tr_g|_n = sign n * dim n`. -/
def traceNontrivial (m : Z2GradedModule) (n : Nat) : Rat :=
  m.sign n * (m.dim n : Rat)

/-- Trivial action everywhere (`g` acts as `+1` on every piece). -/
def modPlus : Z2GradedModule where
  dim := dimSeq
  sign := fun _ => 1
  sign_sq := fun _ => by grind

/-- Sign action at degree 2 (`g` acts as `-1` there, `+1` elsewhere),
same graded dimensions as `modPlus`. -/
def modSignFlip : Z2GradedModule where
  dim := dimSeq
  sign := fun n => if n = 2 then -1 else 1
  sign_sq := by
    intro n
    by_cases h : n = 2 <;> simp only [h, ite_true, ite_false] <;> grind

theorem modPlus_ne_modSignFlip : modPlus ≠ modSignFlip := by
  intro h
  have h2 : modPlus.sign 2 = modSignFlip.sign 2 :=
    congrFun (congrArg Z2GradedModule.sign h) 2
  simp only [modPlus, modSignFlip] at h2
  grind

/-- Identical graded dimensions: the pair is residual for `forgetDims`. -/
theorem residual_modPlus_modSignFlip :
    Engine.Residual forgetDims modPlus modSignFlip :=
  ⟨rfl, modPlus_ne_modSignFlip⟩

theorem forgetDims_modPlus_eq_modSignFlip :
    forgetDims modPlus = forgetDims modSignFlip := rfl

/-- Identical identity traces (both are the dimension sequence). -/
theorem traceId_modPlus_eq_modSignFlip :
    traceId modPlus = traceId modSignFlip := rfl

theorem traceNontrivial_modPlus_two :
    traceNontrivial modPlus 2 = 1 := by
  simp only [traceNontrivial, modPlus, dimSeq]
  grind

theorem traceNontrivial_modSignFlip_two :
    traceNontrivial modSignFlip 2 = -1 := by
  simp only [traceNontrivial, modSignFlip, dimSeq]
  grind

/-- Distinct nontrivial traces: `Tr_g` at degree 2 is `1` vs `-1`,
although graded dimensions and `Tr_1` agree everywhere. -/
theorem traceNontrivial_modPlus_ne_modSignFlip :
    traceNontrivial modPlus ≠ traceNontrivial modSignFlip := by
  intro h
  have h2 := congrFun h 2
  rw [traceNontrivial_modPlus_two, traceNontrivial_modSignFlip_two] at h2
  grind

/-- The equivariant trace datum does not factor through graded
dimensions.  Engine collision theorem. -/
theorem trace_not_factors_forgetDims :
    ¬ Engine.Factors forgetDims traceNontrivial :=
  Engine.collision_blocks_factors (a := modPlus) (b := modSignFlip) rfl
    traceNontrivial_modPlus_ne_modSignFlip

/-- Refined forget: graded dimensions together with the nontrivial
trace — literally the Engine refinement of `forgetDims` by
`traceNontrivial`. -/
def forgetDimsRefined (m : Z2GradedModule) :
    (Nat → Nat) × (Nat → Rat) :=
  (forgetDims m, traceNontrivial m)

theorem forgetDimsRefined_eq_refineForget :
    forgetDimsRefined = Engine.refineForget forgetDims traceNontrivial :=
  rfl

theorem forgetDims_factors_forgetDimsRefined :
    Engine.Factors forgetDimsRefined forgetDims :=
  ⟨Prod.fst, fun _ => rfl⟩

theorem trace_factors_forgetDimsRefined :
    Engine.Factors forgetDimsRefined traceNontrivial :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- The refinement separates the pair, strictly: residual for
`forgetDims`, not residual for `(dims, Tr_g)`. -/
theorem refinement_strict_modPlus_modSignFlip :
    Engine.Residual forgetDims modPlus modSignFlip ∧
    ¬ Engine.Residual forgetDimsRefined modPlus modSignFlip :=
  ⟨residual_modPlus_modSignFlip, fun h =>
    traceNontrivial_modPlus_ne_modSignFlip (congrArg Prod.snd h.1)⟩

/-- Equivariant refinement, packaged: same graded dims, same `Tr_1`,
different `Tr_g`, trace does not factor through dims, refined forget
separates.  Strict separation of the equivariant report over the
dimension report. -/
theorem equivariant_trace_refinement_strict :
    forgetDims modPlus = forgetDims modSignFlip ∧
    traceId modPlus = traceId modSignFlip ∧
    traceNontrivial modPlus ≠ traceNontrivial modSignFlip ∧
    ¬ Engine.Factors forgetDims traceNontrivial ∧
    forgetDimsRefined modPlus ≠ forgetDimsRefined modSignFlip :=
  ⟨rfl, rfl, traceNontrivial_modPlus_ne_modSignFlip,
   trace_not_factors_forgetDims,
   fun h => traceNontrivial_modPlus_ne_modSignFlip (congrArg Prod.snd h)⟩


/-! ## Arithmetic sanity (labelled as such; not a construction) -/

/-- Arithmetic sanity only: `196884 = 196883 + 1`. This checks
coefficient bookkeeping; it does not construct a representation, a
graded module, or any part of the Monster. -/
theorem arithmetic_sanity_196884 : 196884 = 196883 + 1 := rfl

/-- Arithmetic sanity only: `196884 - 1 = 196883`. -/
theorem arithmetic_sanity_196883 : 196884 - 1 = 196883 := rfl

end AlephMonster.Moonshine
