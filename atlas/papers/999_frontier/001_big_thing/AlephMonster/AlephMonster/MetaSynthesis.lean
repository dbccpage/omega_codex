/-
MetaSynthesis.lean — stage registry and two-sided verdict (Cycle 4).

Positive side: the concrete instances built in Cycles 1–4 (Engine
residual/factoring, `forgetMul` and its refinement, toy Griess vs the
associative rival, graded-dimension projection, equivariant trace
refinement) all factor through / are obstructed by the single Engine
interface — stated as theorems referencing the actual instances, and
collected in `stageRegistry`, whose entries carry their claims *and*
proofs, so the registry cannot drift from the mathematics.

Negative side: a lossy forget with a collision admits no unique
inverse and no factorization of any datum that separates the collision,
unless a fiber-separating invariant is adjoined (refinement).  This is
`collision_no_unique_inverse` / `separating_datum_not_factors`, proved
via `Engine.collision_blocks_factors`.  (Engine.lean as landed has no
`collision_blocks_uf`; the unique-factorization/inverse form is proved
locally here and recorded as an OPEN registry row for Engine.)

CONDITIONAL fence — "no bare lift/forget generates from an empty
signature without priced Terms" is formalized only in the following
sharp feasible forms, which are weaker than the prose slogan:
  (i)   any forget into `Unit` (empty report) on a type with two
        distinct elements has no inverse lift
        (`forget_to_unit_no_inverse`);
  (ii)  the empty carrier carries no unital algebra at all
        (`UnitalAlgebra.empty_carrier_no_unital_algebra`, referenced);
  (iii) bare closure (no seed clause) from the empty generating set
        generates the empty predicate, zero-seeded closure generates
        exactly `{zero}`, and unital closure generates exactly the
        scalar line — the differences are precisely the priced seed
        Terms (`empty_signature_no_bare_generation`).
No general operad/signature generation theorem is claimed.  Likewise
the registry's OPEN rows (`openStages`) name the missing priced Terms
(Euler/analytic data, a Griess/Monster selection package, full
`Aut(G_toy)` classification, Arithmetic/EulerCore instances not
referenced here) rather than papering over them.

holds_on Terms: the referenced instance theorems; no new axioms.
Does NOT establish: selection of the Monster or of any Griess algebra,
analytic Euler identity, or generation from an empty signature in any
sense beyond (i)–(iii) above.
-/

import AlephMonster.Engine
import AlephMonster.Unit
import AlephMonster.ToyGriess
import AlephMonster.Rivals
import AlephMonster.Moonshine

namespace AlephMonster.MetaSynthesis

open AlephMonster

/-! ## Negative engine lemmas: collision blocks unique inverse -/

/-- A datum separating a collision does not factor through the forget:
any invariant that separates a fiber must be adjoined (refinement),
it cannot be recovered from the forgotten image.  Direct restatement
of `Engine.collision_blocks_factors` in residual language. -/
theorem separating_datum_not_factors {U B Q : Type} {forget : U → B}
    {D : U → Q} {a b : U} (hres : Engine.Residual forget a b)
    (hD : D a ≠ D b) : ¬ Engine.Factors forget D :=
  Engine.collision_blocks_factors hres.1 hD

/-- Conversely, anything factoring through `forget` is constant on the
collision pair: factoring data cannot separate fibers. -/
theorem factors_constant_on_residual {U B Q : Type} {forget : U → B}
    {D : U → Q} (h : Engine.Factors forget D) {a b : U}
    (hres : Engine.Residual forget a b) : D a = D b :=
  Engine.fiberConstant_of_factors h a b hres.1

/-- Unique-inverse form (`collision_blocks_uf`, absent from Engine as
landed; proved here via `collision_blocks_factors` at `D = id`):
a lossy forget with a collision admits no lift inverting it on all of
`U`.  A section may exist (choosing one representative per fiber);
a two-sided inverse cannot. -/
theorem collision_no_unique_inverse {U B : Type} {forget : U → B}
    {a b : U} (h : forget a = forget b) (hab : a ≠ b) :
    ¬ ∃ lift : B → U, ∀ u, lift (forget u) = u := by
  rintro ⟨lift, hlift⟩
  exact Engine.collision_blocks_factors (D := fun u : U => u) h hab
    ⟨lift, fun u => (hlift u).symm⟩

theorem residual_no_unique_inverse {U B : Type} {forget : U → B}
    {a b : U} (hres : Engine.Residual forget a b) :
    ¬ ∃ lift : B → U, ∀ u, lift (forget u) = u :=
  collision_no_unique_inverse hres.1 hres.2

/-- Empty report: any forget into `Unit` on a type with two distinct
elements has no inverse lift.  CONDITIONAL form (i) of the
empty-signature slogan; see file header. -/
theorem forget_to_unit_no_inverse {U : Type} (forget : U → Unit)
    {a b : U} (hab : a ≠ b) :
    ¬ ∃ lift : Unit → U, ∀ u, lift (forget u) = u := by
  apply collision_no_unique_inverse _ hab
  cases forget a
  cases forget b
  rfl

/-- Empty signature, packaged in its three formalized forms
(CONDITIONAL; see header): empty carrier admits no unital algebra;
bare closure from nothing is nothing; zero-seeded closure from
nothing is `{zero}`; unital closure from nothing is exactly the
scalar line.  Each step up is a priced seed Term, not generation
from nothing. -/
theorem empty_signature_no_bare_generation :
    (¬ Nonempty (UnitalAlgebra Empty)) ∧
    (∀ {A : Type} (alg : UnitalAlgebra A) (x : A),
      ¬ UnitalAlgebra.GeneratedBare alg (fun _ => False) x) ∧
    (∀ {A : Type} (alg : UnitalAlgebra A) (x : A),
      UnitalAlgebra.GeneratedZeroSeeded alg (fun _ => False) x ↔
        x = alg.zero) ∧
    (∀ {A : Type} (alg : UnitalAlgebra A) (x : A),
      UnitalAlgebra.Generated alg (fun _ => False) x ↔
        ∃ a : Rat, x = alg.smul a alg.one) :=
  ⟨UnitalAlgebra.empty_carrier_no_unital_algebra,
   fun alg x => UnitalAlgebra.generatedBare_empty alg x,
   fun alg x => UnitalAlgebra.generatedZeroSeeded_empty alg x,
   fun alg x => UnitalAlgebra.generated_empty alg x⟩

/-! ## Two-sided verdict -/

/-- Positive side: retained data factors through the forgetful maps,
and every refined forget factors back to its coarse forget while also
carrying the separating invariant.  Each conjunct references an actual
instance theorem. -/
def PositiveVerdict : Prop :=
  Engine.Factors (Rivals.forgetMul (A := Rat × Rat))
      (fun alg => alg.one) ∧
  Engine.Factors (Rivals.forgetMul (A := Rat × Rat))
      (fun alg => fun a : Rat => alg.smul a alg.one) ∧
  Engine.Factors (Rivals.forgetRefined (A := Rat × Rat))
      (Rivals.forgetMul (A := Rat × Rat)) ∧
  Engine.Factors (Rivals.forgetRefined (A := Rat × Rat))
      (Rivals.nilpotentInvariant (A := Rat × Rat)) ∧
  Engine.Factors (Rivals.forgetRefined (A := ToyGriess.Toy))
      (Rivals.forgetMul (A := ToyGriess.Toy)) ∧
  Engine.Factors (Rivals.forgetRefined (A := ToyGriess.Toy))
      (Rivals.associatorVanishes (A := ToyGriess.Toy)) ∧
  Engine.Factors Moonshine.forgetDimsRefined Moonshine.forgetDims ∧
  Engine.Factors Moonshine.forgetDimsRefined
      Moonshine.traceNontrivial ∧
  Engine.Factors
      (Engine.refineForget Moonshine.forgetToDimSeq
        (fun d : Moonshine.GradedDatum => d.mul))
      Moonshine.forgetToDimSeq

theorem positive_verdict : PositiveVerdict :=
  ⟨Rivals.one_factors_forgetMul,
   Rivals.scalarLine_factors_forgetMul,
   Rivals.forgetMul_factors_forgetRefined,
   Rivals.nilpotent_factors_forgetRefined,
   Rivals.forgetMul_factors_forgetRefined,
   Rivals.associator_factors_forgetRefined,
   Moonshine.forgetDims_factors_forgetDimsRefined,
   Moonshine.trace_factors_forgetDimsRefined,
   ⟨Prod.fst, fun _ => rfl⟩⟩

/-- Negative side: separating invariants do not factor through the
coarse forgets, and the coarse forgets admit no unique inverse lift.
Each conjunct is a collision obstruction at a concrete residual pair. -/
def NegativeVerdict : Prop :=
  (¬ Engine.Factors (Rivals.forgetMul (A := Rat × Rat))
      (Rivals.nilpotentInvariant (A := Rat × Rat))) ∧
  (¬ Engine.Factors (Rivals.forgetMul (A := ToyGriess.Toy))
      (Rivals.associatorVanishes (A := ToyGriess.Toy))) ∧
  (¬ Engine.Factors Moonshine.forgetToDimSeq
      (fun d : Moonshine.GradedDatum => d.mul)) ∧
  (¬ Engine.Factors Moonshine.forgetDims
      Moonshine.traceNontrivial) ∧
  (¬ ∃ lift : Rivals.MulForgetData (Rat × Rat) →
        UnitalAlgebra (Rat × Rat),
      ∀ alg, lift (Rivals.forgetMul alg) = alg) ∧
  (¬ ∃ lift : Rivals.MulForgetData ToyGriess.Toy →
        UnitalAlgebra ToyGriess.Toy,
      ∀ alg, lift (Rivals.forgetMul alg) = alg) ∧
  (¬ ∃ lift : (Nat → Nat) → Moonshine.GradedDatum,
      ∀ d, lift (Moonshine.forgetToDimSeq d) = d) ∧
  (¬ ∃ lift : (Nat → Nat) → Moonshine.Z2GradedModule,
      ∀ m, lift (Moonshine.forgetDims m) = m)

theorem negative_verdict : NegativeVerdict :=
  ⟨Rivals.not_factors_forgetMul_nilpotent,
   Rivals.not_factors_forgetMul_associator,
   Moonshine.mul_not_factors_forgetToDimSeq,
   Moonshine.trace_not_factors_forgetDims,
   residual_no_unique_inverse Rivals.residual_split_dual,
   residual_no_unique_inverse Rivals.residual_toy_assoc3,
   residual_no_unique_inverse Moonshine.residual_datumZero_datumOne,
   residual_no_unique_inverse Moonshine.residual_modPlus_modSignFlip⟩

/-- The two-sided verdict, with the CONDITIONAL empty-signature
statement as third component (see header for exact scope). -/
theorem two_sided_verdict :
    PositiveVerdict ∧ NegativeVerdict ∧
    (¬ Nonempty (UnitalAlgebra Empty)) ∧
    (∀ {A : Type} (alg : UnitalAlgebra A) (x : A),
      ¬ UnitalAlgebra.GeneratedBare alg (fun _ => False) x) :=
  ⟨positive_verdict, negative_verdict,
   empty_signature_no_bare_generation.1,
   empty_signature_no_bare_generation.2.1⟩

/-! ## Stage registry

Entries carry claim and proof together; `stageRegistry_all_proved`
is then by construction, and the content is in *which* claims are
registered (each references the actual instance).  Stages 1–6 as
built in Cycles 1–4; anything not built is in `openStages`, not here. -/

structure StageEntry where
  label : String
  claim : Prop
  proof : claim

def stageRegistry : List StageEntry :=
  [⟨"Stage 1 - Engine residual (Bool to Unit)",
     Engine.Residual Engine.forgetBoolUnit true false,
     Engine.forgetBoolUnit_residual⟩,
   ⟨"Stage 2 - Unit/scalar line factors through forgetMul",
     Engine.Factors (Rivals.forgetMul (A := Rat × Rat))
       (fun alg => fun a : Rat => alg.smul a alg.one),
     Rivals.scalarLine_factors_forgetMul⟩,
   ⟨"Stage 3 - Rivals split/dual: residual, nilpotent blocked, refined separates",
     Engine.Residual Rivals.forgetMul Rivals.algSplit Rivals.algDual ∧
     (¬ Engine.Factors (Rivals.forgetMul (A := Rat × Rat))
        (Rivals.nilpotentInvariant (A := Rat × Rat))) ∧
     Rivals.forgetRefined Rivals.algSplit ≠
       Rivals.forgetRefined Rivals.algDual,
     ⟨Rivals.residual_split_dual,
      Rivals.not_factors_forgetMul_nilpotent,
      Rivals.forgetRefined_separates_split_dual⟩⟩,
   ⟨"Stage 4 - ToyGriess vs associative rival: residual, associator blocked, refined separates",
     Engine.Residual Rivals.forgetMul ToyGriess.algToy
       Rivals.algAssoc3 ∧
     (¬ Engine.Factors (Rivals.forgetMul (A := ToyGriess.Toy))
        (Rivals.associatorVanishes (A := ToyGriess.Toy))) ∧
     Rivals.forgetRefined ToyGriess.algToy ≠
       Rivals.forgetRefined Rivals.algAssoc3,
     ⟨Rivals.residual_toy_assoc3,
      Rivals.not_factors_forgetMul_associator,
      Rivals.forgetRefined_separates_toy_assoc3⟩⟩,
   ⟨"Stage 5 - Moonshine: dimension projection residual, product blocked",
     Engine.Residual Moonshine.forgetToDimSeq Moonshine.datumZero
       Moonshine.datumOne ∧
     (¬ Engine.Factors Moonshine.forgetToDimSeq
        (fun d : Moonshine.GradedDatum => d.mul)),
     ⟨Moonshine.residual_datumZero_datumOne,
      Moonshine.mul_not_factors_forgetToDimSeq⟩⟩,
   ⟨"Stage 6 - Equivariant Z/2 trace refinement strict",
     Moonshine.forgetDims Moonshine.modPlus =
       Moonshine.forgetDims Moonshine.modSignFlip ∧
     Moonshine.traceId Moonshine.modPlus =
       Moonshine.traceId Moonshine.modSignFlip ∧
     Moonshine.traceNontrivial Moonshine.modPlus ≠
       Moonshine.traceNontrivial Moonshine.modSignFlip ∧
     (¬ Engine.Factors Moonshine.forgetDims
        Moonshine.traceNontrivial) ∧
     Moonshine.forgetDimsRefined Moonshine.modPlus ≠
       Moonshine.forgetDimsRefined Moonshine.modSignFlip,
     Moonshine.equivariant_trace_refinement_strict⟩]

theorem stageRegistry_length : stageRegistry.length = 6 := rfl

theorem stageRegistry_all_proved :
    ∀ e ∈ stageRegistry, e.claim :=
  fun e _ => e.proof

/-- Engine Tier-2/3 reference rows: Galois closure and free-lift
universal property, referenced as theorems (not re-proved here).
Registered separately because they are interface theorems, not
concrete stage instances. -/
theorem engine_tier2_tier3_reference :
    (∀ {α : Type} (C : Engine.ClosureOp α),
      ∃ _ : Engine.GaloisPair (α → Prop)
          {S : α → Prop // C.IsClosed S}, True) ∧
    (∀ {B U U' : Type} (F : Engine.FreeLift B U)
        (F' : Engine.FreeLift B U'),
      Engine.ExistsUnique (fun φ : U → U' =>
        (∀ b, φ (F.η b) = F'.η b) ∧
        ∃ ψ : U' → U, (∀ b, ψ (F'.η b) = F.η b) ∧
          (∀ u, ψ (φ u) = u) ∧ ∀ u', φ (ψ u') = u')) :=
  ⟨fun C => ⟨C.toGaloisPair, trivial⟩,
   fun F F' => F.unique_iso F'⟩

/-! ## OPEN rows: missing priced Terms, named not hidden -/

structure OpenEntry where
  label : String
  missingTerm : String

def openStages : List OpenEntry :=
  [⟨"Euler / analytic exponential",
     "EulerTerm (expS, iPi, exp_iPi) must be supplied; analytic exp, complex numbers and pi are not derived. EulerCore.EulerTerm.euler_transport is conditional transport only."⟩,
   ⟨"Griess / Monster selection",
     "A specific Griess/Majorana/VOA/Golay-Leech package plus an identification theorem. Toy S3 fixed-line and dimension 196884 arithmetic sanity do not select anything."⟩,
   ⟨"Full Aut(G_toy) classification",
     "Only the six labelled S3 permutation maps are proved automorphisms (ToyGriess.perms_aut); exhaustiveness is not proved."⟩,
   ⟨"Arithmetic / EulerCore stage instances",
     "Not referenced in this registry: signatures were not part of the contract given to this builder. Rows stay OPEN until instances land and are referenced."⟩,
   ⟨"Engine collision_blocks_uf",
     "Absent from Engine.lean as landed. Local form proved here as collision_no_unique_inverse via collision_blocks_factors; coordinator may promote it into Engine."⟩,
   ⟨"Empty-signature generation (general form)",
     "CONDITIONAL: only forms (i) forget-to-Unit, (ii) empty carrier, (iii) bare/zero-seeded/unital closure are formalized. No general operad signature generation theorem."⟩]

theorem openStages_length : openStages.length = 6 := rfl

end AlephMonster.MetaSynthesis
