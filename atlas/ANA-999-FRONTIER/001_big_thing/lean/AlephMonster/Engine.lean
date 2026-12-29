/-
Engine.lean — ALEPH-LIFT-FORGET Cycles 1–2: the lift/forget engine.

Orientation everywhere: `forget : Upper → Base`, `lift : Base → Upper`.
The residual of a forgetful map is what it collapses; a datum `D` on the
upper level factors through the base exactly when it is constant on
fibers; a collision (same base image, different datum) blocks factoring.
Adjoining the datum to the forgetful map strictly shrinks the residual
(Residual-to-Refinement). Tier 2 is the Galois/closure form of the same
asymmetry; Tier 3 is the universal (free) lift.

holds_on Terms: none beyond Lean core logic and the hypotheses stated
per declaration. Where a proof uses classical choice or function
extensionality, the declaration's doc says so; the constructive forms
(section-supplied factoring, predicate-level closure) are stated
separately and use neither.
Domain/codomain: arbitrary types `U` (upper), `B` (base), `Q` (datum
values), plus explicit finite countermodels on `Bool`/`Unit`.
Does NOT establish: that any particular lift/forget pair in the paper
satisfies or fails these laws, any algebra, or any selection result. It
fixes exactly what each law buys and what it does not. Cf. the Aleph
Projection Obstruction and TransformationDescent owners (cited, not
imported): this file is the standalone minimal interface those results
would be compared against.

This module replaces the Pass-1 `LiftForget.lean` (absorbed below:
section/retraction, mutual-inverse criterion, finite countermodels) and
adds the residual/factoring/refinement/Galois/free-lift tiers.
AuthorityEffect: None.
-/

namespace AlephMonster.Engine

/-- Unique existence, restated (the `∃!` notation is not in Lean
core): a witness exists and every witness equals it.

holds_on Terms: none; definition. -/
def ExistsUnique {α : Type} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

/-! ## Tier 1: residual, factoring, fiber-constancy -/

/-- The residual of `forget : U → B`: pairs the forgetful map identifies
but which are not already equal. `Residual forget a b` is the precise
sense in which `forget` loses the distinction between `a` and `b`.

holds_on Terms: none; this is a definition.
Does NOT establish: that any residual pair exists for a given `forget`
(that is the priced input), nor any structure on the residual. -/
def Residual {U B : Type} (forget : U → B) : U → U → Prop :=
  fun a b => forget a = forget b ∧ a ≠ b

/-- A datum `D : U → Q` factors through `forget` when it is already
determined at the base level: some `d : B → Q` with `D = d ∘ forget`
pointwise.

holds_on Terms: none; this is a definition.
Does NOT establish: uniqueness of `d` off the image of `forget`
(see `factors_unique_on_image`). -/
def Factors {U B Q : Type} (forget : U → B) (D : U → Q) : Prop :=
  ∃ d : B → Q, ∀ u, D u = d (forget u)

/-- `D` is constant on the fibers of `forget`: equal base images force
equal data. This is the checkable form of factoring.

holds_on Terms: none; this is a definition. -/
def FiberConstant {U B Q : Type} (forget : U → B) (D : U → Q) : Prop :=
  ∀ a b, forget a = forget b → D a = D b

/-- No element is residual against itself: the residual is irreflexive
by construction.

holds_on Terms: none.
Does NOT establish: symmetry/transitivity of anything (symmetry is
`residual_symm`; transitivity fails in general because of the `a ≠ b`
clause). -/
theorem residual_irrefl {U B : Type} (forget : U → B) (a : U) :
    ¬ Residual forget a a :=
  fun h => h.2 rfl

/-- The residual relation is symmetric.

holds_on Terms: none. -/
theorem residual_symm {U B : Type} {forget : U → B} {a b : U}
    (h : Residual forget a b) : Residual forget b a :=
  ⟨h.1.symm, fun hba => h.2 hba.symm⟩

/-- `forget` is injective iff its residual is empty: no loss exactly
when nothing distinct is collapsed.

holds_on Terms: none.
Does NOT establish: surjectivity, or existence of a lift. -/
theorem injective_iff_no_residual {U B : Type} (forget : U → B) :
    Function.Injective forget ↔ ∀ a b, ¬ Residual forget a b := by
  constructor
  · intro hinj a b h
    exact h.2 (hinj h.1)
  · intro h a b hab
    by_cases hne : a = b
    · exact hne
    · exact absurd ⟨hab, hne⟩ (h a b)

/-- A collision blocks factoring: if `forget` identifies `a` and `b`
but `D` separates them, `D` is not determined at the base level. This
is the obstruction form of the engine: one residual pair carrying
different data refutes every candidate factorization.

holds_on Terms: the collision `forget a = forget b` and the separation
`D a ≠ D b`, both supplied.
Does NOT establish: that adjoining `D` (refinement, below) is the only
repair, or anything about other data. -/
theorem collision_blocks_factors {U B Q : Type} {forget : U → B}
    {D : U → Q} {a b : U} (h : forget a = forget b) (hD : D a ≠ D b) :
    ¬ Factors forget D := by
  rintro ⟨d, hd⟩
  apply hD
  rw [hd a, hd b, h]

/-- Factoring implies fiber-constancy, unconditionally and
constructively.

holds_on Terms: the factorization witness.
Does NOT establish: the converse (which needs a priced input: a
section, a default value plus choice, or surjectivity plus choice). -/
theorem fiberConstant_of_factors {U B Q : Type} {forget : U → B}
    {D : U → Q} (h : Factors forget D) : FiberConstant forget D := by
  obtain ⟨d, hd⟩ := h
  intro a b hab
  rw [hd a, hd b, hab]

/-- The factor `d`, when it exists, is unique on the image of
`forget`. Off the image it is unconstrained; that freedom is exactly
what the nonempty/choice Terms in the converse pay for.

holds_on Terms: two factorization witnesses.
Does NOT establish: uniqueness on all of `B` (false in general when
`forget` is not surjective). -/
theorem factors_unique_on_image {U B Q : Type} {forget : U → B}
    {D : U → Q} {d₁ d₂ : B → Q}
    (h₁ : ∀ u, D u = d₁ (forget u)) (h₂ : ∀ u, D u = d₂ (forget u))
    (u : U) : d₁ (forget u) = d₂ (forget u) := by
  rw [← h₁ u, ← h₂ u]

/-! ### Section/retraction (absorbed from Pass-1 LiftForget)

A section `lift` of `forget` is the one-sided law
`forget ∘ lift = id`. It buys injectivity of `lift` and surjectivity of
`forget`, and nothing about `lift ∘ forget`; the finite countermodel
below shows the other composite need not be the identity. The gap
between the two composites is precisely the residual. -/

/-- A section/retraction pair: `lift` is a section of `forget`
(equivalently `forget` is a retraction of `lift`), stated pointwise.
This is a one-sided law; the other composite is not assumed.

holds_on Terms: the field `forget_lift` is the priced Term.
Does NOT establish: `lift (forget u) = u` for any `u` off the image
of `lift` (see `uf_compose_iff` and the countermodel). -/
structure SectionRetraction {U B : Type} (forget : U → B) (lift : B → U) :
    Prop where
  forget_lift : ∀ b, forget (lift b) = b

/-- Bijectivity, restated from core `Function.Injective`/`Surjective`
(`Function.Bijective` is not in Lean core, so it is not imported). -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-- A section is injective: the one-sided law already forbids `lift`
collapsing two base elements. Equivalently the residual of `lift`
itself is empty.

holds_on Terms: `SectionRetraction forget lift`.
Does NOT establish: surjectivity of `lift`, or `lift ∘ forget = id`. -/
theorem injective_of_section {U B : Type} {forget : U → B} {lift : B → U}
    (h : SectionRetraction forget lift) : Function.Injective lift := by
  intro x y hxy
  have := congrArg forget hxy
  rw [h.forget_lift x, h.forget_lift y] at this
  exact this

/-- A retraction is surjective: every base element is the forgetful
image of its own lift.

holds_on Terms: `SectionRetraction forget lift`.
Does NOT establish: injectivity of `forget`, or `lift ∘ forget = id`. -/
theorem surjective_of_retraction {U B : Type} {forget : U → B}
    {lift : B → U} (h : SectionRetraction forget lift) :
    Function.Surjective forget :=
  fun b => ⟨lift b, h.forget_lift b⟩

/-- Exact reconstruction criterion: both one-sided laws together give
bijectivity of both maps. One law alone does not (countermodel
below); the second law is precisely the extra priced Term.

holds_on Terms: `∀ b, forget (lift b) = b` and `∀ u, lift (forget u) = u`.
Does NOT establish: either law from the other. -/
theorem bijective_of_mutual_inverse {U B : Type} {forget : U → B}
    {lift : B → U} (hFL : ∀ b, forget (lift b) = b)
    (hLF : ∀ u, lift (forget u) = u) :
    IsBijective lift ∧ IsBijective forget := by
  constructor
  · exact ⟨injective_of_section ⟨hFL⟩, fun u => ⟨forget u, hLF u⟩⟩
  · exact ⟨fun x y hxy => by
        have := congrArg lift hxy
        rw [hLF x, hLF y] at this
        exact this,
      surjective_of_retraction ⟨hFL⟩⟩

/-- The other composite, under a section/retraction pair, is the
identity on all of `U` iff the residual of `forget` is empty. So the
failure of `lift ∘ forget = id` and the existence of residual pairs
are the same obstruction, stated two ways.

holds_on Terms: `SectionRetraction forget lift`.
Does NOT establish: either side; both are equivalent to `forget`
being injective, which is extra data. -/
theorem uf_compose_iff {U B : Type} {forget : U → B} {lift : B → U}
    (h : SectionRetraction forget lift) :
    (∀ u, lift (forget u) = u) ↔ ∀ a b, ¬ Residual forget a b := by
  constructor
  · intro hLF a b hab
    apply hab.2
    calc a = lift (forget a) := (hLF a).symm
      _ = lift (forget b) := by rw [hab.1]
      _ = b := hLF b
  · intro hres u
    by_cases heq : lift (forget u) = u
    · exact heq
    · exact absurd ⟨by rw [h.forget_lift], heq⟩ (hres (lift (forget u)) u)

/-- Residual idempotence on the image of `lift`: the round trip
`e u = lift (forget u)` is a projection onto the image — applying it
twice is applying it once, and `e u` has the same base image as `u`.
Hence whenever `e u ≠ u`, the pair `(u, e u)` is residual: the round
trip moves `u` inside its own fiber.

holds_on Terms: `SectionRetraction forget lift`.
Does NOT establish: `e u = u` (that is the second law, priced
separately in `uf_compose_iff`). -/
theorem roundtrip_idempotent {U B : Type} {forget : U → B} {lift : B → U}
    (h : SectionRetraction forget lift) (u : U) :
    lift (forget (lift (forget u))) = lift (forget u) := by
  rw [h.forget_lift]

theorem roundtrip_residual_or_eq {U B : Type} {forget : U → B}
    {lift : B → U} (h : SectionRetraction forget lift) (u : U) :
    Residual forget u (lift (forget u)) ∨ lift (forget u) = u := by
  by_cases heq : lift (forget u) = u
  · exact Or.inr heq
  · exact Or.inl ⟨(h.forget_lift (forget u)).symm,
      fun hu => heq hu.symm⟩

/-- Fiber-constant data factors through a section, constructively:
`d := D ∘ lift`. No choice, no default value: the section is the
priced Term that makes the converse of `fiberConstant_of_factors`
constructive.

holds_on Terms: `SectionRetraction forget lift` and
`FiberConstant forget D`.
Does NOT establish: factoring without a section (see the choice
variants below), or uniqueness of `d` off the image. -/
theorem factors_of_fiberConstant_of_section {U B Q : Type}
    {forget : U → B} {lift : B → U} {D : U → Q}
    (h : SectionRetraction forget lift) (hD : FiberConstant forget D) :
    Factors forget D :=
  ⟨D ∘ lift, fun u => hD u (lift (forget u)) (h.forget_lift (forget u)).symm⟩

/-- Factoring iff fiber-constancy, given a default value in `Q`.
The forward direction is constructive; the reverse chooses, for each
base element in the image, a preimage, and uses the default off the
image.

holds_on Terms: `[Nonempty Q]` (the default value). The reverse
direction's proof uses classical choice (`Classical.choice`,
`Classical.propDecidable`); the section variant above avoids both at
the price of a section.
Does NOT establish: a canonical factor `d`, or factoring when `Q` is
empty and `forget` is not surjective (then no `d : B → Q` exists at
all, whatever `D` does). -/
theorem factors_iff_fiberConstant_of_nonempty {U B Q : Type}
    [Nonempty Q] {forget : U → B} {D : U → Q} :
    Factors forget D ↔ FiberConstant forget D := by
  constructor
  · exact fiberConstant_of_factors
  · intro hD
    classical
    refine ⟨fun b => if hb : ∃ u, forget u = b then D hb.choose
      else Classical.choice inferInstance, fun u => ?_⟩
    have hex : ∃ u', forget u' = forget u := ⟨u, rfl⟩
    dsimp only
    rw [dif_pos hex] -- dif_pos: portable across 4.33.0/4.35.0 (dite_eq_left is 4.35-only)
    exact hD u _ hex.choose_spec.symm

/-- Factoring iff fiber-constancy when `forget` is surjective: no
default value is needed because every base element has a preimage,
but choosing preimages is still classical.

holds_on Terms: surjectivity of `forget`. The reverse direction uses
classical choice.
Does NOT establish: a canonical or computable factor. -/
theorem factors_iff_fiberConstant_of_surjective {U B Q : Type}
    {forget : U → B} {D : U → Q} (hsurj : Function.Surjective forget) :
    Factors forget D ↔ FiberConstant forget D := by
  constructor
  · exact fiberConstant_of_factors
  · intro hD
    classical
    refine ⟨fun b => D (hsurj b).choose, fun u => ?_⟩
    exact hD u _ (hsurj (forget u)).choose_spec.symm

/-! ### Residual-to-Refinement

When a collision blocks factoring, adjoining the datum to the
forgetful map repairs it: the refined forgetful map
`u ↦ (forget u, D u)` has a smaller residual, and the offending
collision is no longer residual for it. This is the engine's repair
move: refine the report until the reports differ. -/

/-- The refined forgetful map obtained by adjoining datum `D` to
`forget`.

holds_on Terms: none; definition. -/
def refineForget {U B Q : Type} (forget : U → B) (D : U → Q) : U → B × Q :=
  fun u => (forget u, D u)

/-- Refinement shrinks the residual: every residual pair of the
refined map was already residual for the original.

holds_on Terms: none.
Does NOT establish: strict shrinkage in general (if `D` already
factors through `forget`, the residuals are equal; see
`residual_refine_eq_of_factors`). -/
theorem residual_refine_subset {U B Q : Type} {forget : U → B}
    {D : U → Q} {a b : U}
    (h : Residual (refineForget forget D) a b) : Residual forget a b :=
  ⟨congrArg Prod.fst h.1, h.2⟩

/-- A collision separated by `D` is not residual for the refined map:
adjoining `D` separates exactly the pairs `D` separates.

holds_on Terms: `D a ≠ D b`.
Does NOT establish: that the refined residual is empty (other pairs
may still collide on both coordinates). -/
theorem residual_refine_separated {U B Q : Type} {forget : U → B}
    {D : U → Q} {a b : U} (hD : D a ≠ D b) :
    ¬ Residual (refineForget forget D) a b :=
  fun h => hD (congrArg Prod.snd h.1)

/-- The repair move, packaged: a residual pair carrying different
data is residual before refinement and not residual after. The
shrinkage is strict at that pair.

holds_on Terms: `Residual forget a b` and `D a ≠ D b`.
Does NOT establish: termination of iterated refinement, or that one
datum suffices to empty the residual. -/
theorem refinement_strict_at_collision {U B Q : Type} {forget : U → B}
    {D : U → Q} {a b : U} (hres : Residual forget a b)
    (hD : D a ≠ D b) :
    Residual forget a b ∧ ¬ Residual (refineForget forget D) a b :=
  ⟨hres, residual_refine_separated hD⟩

/-- If `D` already factors through `forget`, refinement buys nothing:
the residuals coincide. Strict shrinkage therefore certifies that `D`
carried genuinely new information.

holds_on Terms: `Factors forget D`.
Does NOT establish: the converse direction as stated (it is
`factors_iff_no_separated_residual` below, via fiber-constancy). -/
theorem residual_refine_eq_of_factors {U B Q : Type} {forget : U → B}
    {D : U → Q} (h : Factors forget D) (a b : U) :
    Residual (refineForget forget D) a b ↔ Residual forget a b := by
  constructor
  · exact residual_refine_subset
  · intro hres
    refine ⟨?_, hres.2⟩
    have hD : D a = D b := fiberConstant_of_factors h a b hres.1
    exact Prod.ext hres.1 hD

/-- Factoring, restated in residual language: `D` factors through
`forget` (given a default value) iff no residual pair is separated by
`D`. The obstruction to factoring is exactly a separated residual
pair.

holds_on Terms: `[Nonempty Q]`; reverse direction uses classical
choice, as in `factors_iff_fiberConstant_of_nonempty`.
Does NOT establish: factoring without the default/choice Terms. -/
theorem factors_iff_no_separated_residual {U B Q : Type} [Nonempty Q]
    {forget : U → B} {D : U → Q} :
    Factors forget D ↔ ∀ a b, Residual forget a b → D a = D b := by
  rw [factors_iff_fiberConstant_of_nonempty]
  constructor
  · intro hD a b hres
    exact hD a b hres.1
  · intro h a b hab
    by_cases hne : a = b
    · rw [hne]
    · exact h a b ⟨hab, hne⟩

/-! ### Finite countermodel: `forget ∘ lift = id` does not imply
`lift ∘ forget = id` (absorbed from Pass-1 LiftForget) -/

/-- Lift the unique element of `Unit` to `false : Bool`. -/
def liftUnitBool : Unit → Bool := fun _ => false

/-- Forget a `Bool` to `Unit`. -/
def forgetBoolUnit : Bool → Unit := fun _ => ()

/-- The one-sided law holds for the countermodel pair: it is a
section/retraction pair. -/
theorem forgetBoolUnit_section :
    SectionRetraction forgetBoolUnit liftUnitBool :=
  ⟨fun x => by cases x; rfl⟩

/-- The other composite is not the identity: `true` is not recovered.
Hence `forget ∘ lift = id` does not imply `lift ∘ forget = id` in
general; the second law is a genuine extra Term.

holds_on Terms: none; explicit finite countermodel.
Does NOT establish: failure for any other specific pair; it refutes
the general implication only. -/
theorem lift_after_forget_not_id :
    ¬ ∀ y : Bool, liftUnitBool (forgetBoolUnit y) = y := by
  intro h
  have h1 := h true
  simp [liftUnitBool] at h1

/-- Projection loss as a residual pair: `true` and `false` are
residual for `forgetBoolUnit`, so by `collision_blocks_factors` any
datum separating them fails to factor through `Unit`.

holds_on Terms: none; explicit finite countermodel.
Does NOT establish: how much information any richer projection
loses; that must be priced per projection. -/
theorem forgetBoolUnit_residual : Residual forgetBoolUnit true false :=
  ⟨rfl, by decide⟩

/-- The same loss for a product projection: first-coordinate
projection identifies points differing in the second coordinate, and
the second-coordinate datum therefore does not factor through the
first projection.

holds_on Terms: none; explicit finite countermodel, via
`collision_blocks_factors`.
Does NOT establish: anything about projections that retain more. -/
theorem snd_not_factors_fst :
    ¬ Factors (Prod.fst : Bool × Bool → Bool) Prod.snd :=
  collision_blocks_factors (a := (true, true)) (b := (true, false)) rfl
    (by decide)

/-! ## Tier 2: Galois pairs and closure operators

The order-theoretic form of the same asymmetry. A Galois pair is a
lift/forget adjunction between preorders; `forget ∘ lift` is then a
closure (inflationary, monotone, idempotent) on the base and
`lift ∘ forget` an interior operator (deflationary, monotone,
idempotent) on the upper level. Idempotence is stated as mutual `≤`
because preorders need not be antisymmetric; with antisymmetry as an
extra priced Term it becomes equality. The predicate-level
`ClosureOp` is the form the generated-subalgebra closure in Unit.lean
instantiates, and it connects to closed subobjects by a Galois pair. -/

/-- A Galois pair: preorders on base `B` and upper `U` (relations
`leB`, `leU` with reflexivity and transitivity as priced fields),
`lift : B → U`, `forget : U → B`, and the adjunction law
`lift b ≤ u ↔ b ≤ forget u`.

holds_on Terms: all fields; in particular no antisymmetry is assumed.
Does NOT establish: that `lift`/`forget` are inverse in any sense;
that is the Tier-1 section law, a different (stronger, discrete)
condition. -/
structure GaloisPair (B U : Type) where
  leB : B → B → Prop
  leU : U → U → Prop
  leB_refl : ∀ b, leB b b
  leB_trans : ∀ {x y z}, leB x y → leB y z → leB x z
  leU_refl : ∀ u, leU u u
  leU_trans : ∀ {x y z}, leU x y → leU y z → leU x z
  lift : B → U
  forget : U → B
  adj : ∀ b u, leU (lift b) u ↔ leB b (forget u)

namespace GaloisPair

variable {B U : Type} (G : GaloisPair B U)

/-- `lift` is monotone.

holds_on Terms: the adjunction and preorder laws.
Does NOT establish: injectivity or surjectivity of `lift`. -/
theorem lift_monotone {b₁ b₂ : B} (h : G.leB b₁ b₂) :
    G.leU (G.lift b₁) (G.lift b₂) := by
  rw [G.adj]
  exact G.leB_trans h (by rw [← G.adj]; exact G.leU_refl _)

/-- `forget` is monotone.

holds_on Terms: the adjunction and preorder laws.
Does NOT establish: injectivity or surjectivity of `forget`. -/
theorem forget_monotone {u₁ u₂ : U} (h : G.leU u₁ u₂) :
    G.leB (G.forget u₁) (G.forget u₂) := by
  rw [← G.adj]
  exact G.leU_trans (by rw [G.adj]; exact G.leB_refl _) h

/-- `forget ∘ lift` is inflationary on the base: `b ≤ forget (lift b)`.
Lifting then forgetting can only add base-level information (the
closure direction).

holds_on Terms: the adjunction.
Does NOT establish: equality (that would be the Tier-1 section law,
strictly stronger). -/
theorem forget_lift_inflationary (b : B) : G.leB b (G.forget (G.lift b)) := by
  rw [← G.adj]
  exact G.leU_refl _

/-- `lift ∘ forget` is deflationary on the upper level:
`lift (forget u) ≤ u`. Forgetting then lifting can only lose
upper-level information (the interior direction).

holds_on Terms: the adjunction.
Does NOT establish: equality (the Tier-1 second law). -/
theorem lift_forget_deflationary (u : U) : G.leU (G.lift (G.forget u)) u := by
  rw [G.adj]
  exact G.leB_refl _

/-- `forget ∘ lift` is monotone, as a composite of monotones.

holds_on Terms: the adjunction and preorder laws. -/
theorem forget_lift_monotone {b₁ b₂ : B} (h : G.leB b₁ b₂) :
    G.leB (G.forget (G.lift b₁)) (G.forget (G.lift b₂)) :=
  G.forget_monotone (G.lift_monotone h)

/-- `lift ∘ forget` is monotone, as a composite of monotones.

holds_on Terms: the adjunction and preorder laws. -/
theorem lift_forget_monotone {u₁ u₂ : U} (h : G.leU u₁ u₂) :
    G.leU (G.lift (G.forget u₁)) (G.lift (G.forget u₂)) :=
  G.lift_monotone (G.forget_monotone h)

/-- `forget ∘ lift` is idempotent up to mutual `≤`: closing twice
adds nothing the first closure did not. The `≤` direction is the
content; the reverse is inflationarity at `forget (lift b)`.

holds_on Terms: the adjunction and preorder laws; no antisymmetry.
Does NOT establish: equality of the two closures (that needs
antisymmetry, priced in `forget_lift_idempotent_of_antisymm`). -/
theorem forget_lift_idempotent_le (b : B) :
    G.leB (G.forget (G.lift (G.forget (G.lift b)))) (G.forget (G.lift b)) :=
  G.forget_monotone (G.lift_forget_deflationary _)

/-- `lift ∘ forget` is idempotent up to mutual `≤`: interior twice
removes nothing the first interior did not.

holds_on Terms: the adjunction and preorder laws; no antisymmetry.
Does NOT establish: equality without antisymmetry. -/
theorem lift_forget_idempotent_le (u : U) :
    G.leU (G.lift (G.forget u)) (G.lift (G.forget (G.lift (G.forget u)))) :=
  G.lift_monotone (G.forget_lift_inflationary _)

/-- With antisymmetry on the base as an extra priced Term,
`forget ∘ lift` is idempotent as an equality.

holds_on Terms: the Galois pair plus `antisymm`.
Does NOT establish: antisymmetry itself, or the section law. -/
theorem forget_lift_idempotent_of_antisymm
    (antisymm : ∀ {x y : B}, G.leB x y → G.leB y x → x = y) (b : B) :
    G.forget (G.lift (G.forget (G.lift b))) = G.forget (G.lift b) :=
  antisymm (G.forget_lift_idempotent_le b)
    (G.forget_lift_inflationary _)

/-- With antisymmetry on the upper level as an extra priced Term,
`lift ∘ forget` is idempotent as an equality.

holds_on Terms: the Galois pair plus `antisymm`.
Does NOT establish: antisymmetry itself, or the second Tier-1 law. -/
theorem lift_forget_idempotent_of_antisymm
    (antisymm : ∀ {x y : U}, G.leU x y → G.leU y x → x = y) (u : U) :
    G.lift (G.forget (G.lift (G.forget u))) = G.lift (G.forget u) :=
  antisymm (G.lift_forget_deflationary _)
    (G.lift_forget_idempotent_le u)

end GaloisPair

/-- A closure operator on predicates over `α`: inflationary,
monotone, idempotent (membership-wise, so no function extensionality
is needed). This is the Tier-2 form instantiated by generated
subalgebras in Unit.lean.

holds_on Terms: the three fields are the priced Terms.
Does NOT establish: that closed predicates form a lattice, or any
algebraic closure properties beyond the three laws. -/
structure ClosureOp (α : Type) where
  cl : (α → Prop) → (α → Prop)
  inflationary : ∀ (S : α → Prop) (x : α), S x → cl S x
  monotone : ∀ {S T : α → Prop}, (∀ x, S x → T x) → ∀ x, cl S x → cl T x
  idempotent : ∀ (S : α → Prop) (x : α), cl (cl S) x ↔ cl S x

/-- A predicate is closed for `C` when closing it adds nothing. -/
def ClosureOp.IsClosed {α : Type} (C : ClosureOp α) (S : α → Prop) : Prop :=
  ∀ x, C.cl S x → S x

/-- The closure of any predicate is closed: idempotence restated.

holds_on Terms: `C.idempotent`.
Does NOT establish: that `cl S` is the least closed predicate
containing `S` (that is `closure_least_closed`). -/
theorem ClosureOp.cl_isClosed {α : Type} (C : ClosureOp α)
    (S : α → Prop) : C.IsClosed (C.cl S) :=
  fun x hx => (C.idempotent S x).mp hx

/-- `cl S` is the least closed predicate containing `S`: any closed
`T ⊇ S` contains `cl S`. This is the universal property of closure,
and the adjunction below in predicate form.

holds_on Terms: monotonicity of `C` and closedness of `T`.
Does NOT establish: existence of meets/joins of closed predicates. -/
theorem ClosureOp.closure_least_closed {α : Type} (C : ClosureOp α)
    {S T : α → Prop} (hST : ∀ x, S x → T x) (hT : C.IsClosed T) :
    ∀ x, C.cl S x → T x :=
  fun x hx => hT x (C.monotone hST x hx)

/-- Every closure operator is a Galois pair between predicates
(base) and closed predicates (upper): `lift` closes, `forget`
includes, and `cl S ⊆ T ↔ S ⊆ T` for closed `T`.

holds_on Terms: the `ClosureOp` laws. Antisymmetry is not assumed, so
no function extensionality or propositional extensionality is used.
Does NOT establish: that every Galois pair arises this way. -/
def ClosureOp.toGaloisPair {α : Type} (C : ClosureOp α) :
    GaloisPair (α → Prop) {S : α → Prop // C.IsClosed S} where
  leB S T := ∀ x, S x → T x
  leU S T := ∀ x, S.1 x → T.1 x
  leB_refl _ _ hx := hx
  leB_trans h₁ h₂ _ hx := h₂ _ (h₁ _ hx)
  leU_refl _ _ hx := hx
  leU_trans h₁ h₂ _ hx := h₂ _ (h₁ _ hx)
  lift S := ⟨C.cl S, C.cl_isClosed S⟩
  forget T := T.1
  adj S T := by
    constructor
    · intro h x hx
      exact h x (C.inflationary S x hx)
    · intro h
      exact C.closure_least_closed h T.2

/-! ## Tier 3: the universal free lift — and why this interface collapses

The free lift of a base `B` is an upper type `U` with a unit
`η : B → U` such that every map out of `B` extends uniquely along
`η`. The forgetful map back to `B` is then forced (it is the unique
extension of the identity), `η` is a section of it, endomorphisms
fixing `η` are rigid, and any two free lifts are uniquely isomorphic.
Existence of a free lift for a given `B` is not asserted here; it is
the priced input each construction must supply.

LIMITATION (proved below, `FreeLift.freeLift_unit_bijective`): as
stated, this universal property quantifies over ALL types `V` and ALL
functions `f : B → V`, with no structure on the target and no
lawfulness condition on the maps. That unrestricted quantification
forces `η` to be bijective: the forced retraction `r : U → B` is a
two-sided inverse, both residuals are empty, and nothing is genuinely
adjoined. The collapse is a limitation of this unrestricted
interface, NOT of free constructions: a genuine free/completion
construction (group completion `Nat → Int`, localization
`Int → Rat`, adjoining `i`) is universal only relative to structured
carriers and lawful morphisms, and its unit is typically not
surjective. That typed interface is `UniversalExtension` in
`AlephMonster/UniversalLift.lean`; `FreeLift` here is retained as the
degenerate, structure-free special case and as the record of exactly
what the unrestricted statement buys (an isomorphism, nothing more). -/

/-- A free lift of `B` to `U`: unit `η` with the universal property
that every `f : B → V` factors uniquely through `η`.

holds_on Terms: the `universal` field is the priced Term.
Does NOT establish: existence of such a `U` for any particular `B`,
or any algebraic structure on `U` beyond the universal property.
Warning: because `universal` ranges over all types and all
functions, it forces `η` bijective
(`FreeLift.freeLift_unit_bijective`); this is the collapse of the
unrestricted interface, not a property of free constructions
relative to lawful morphisms (see the Tier-3 header). -/
structure FreeLift (B U : Type) where
  η : B → U
  universal : ∀ {V : Type} (f : B → V),
    ExistsUnique (fun g : U → V => ∀ b, g (η b) = f b)

namespace FreeLift

variable {B U : Type} (F : AlephMonster.Engine.FreeLift B U)

/-- The counit/forgetful map of a free lift is forced: there is a
unique `forget : U → B` with `forget (η b) = b`, i.e. `η` is a
section and `forget` its retraction. The map is obtained from the
universal property, not assumed.

holds_on Terms: `F.universal` at `f = id`.
Does NOT establish: a chosen `forget` as data (only existence and
uniqueness). It DOES, together with `universal` at `f = η`, force
`η (forget u) = u` for every `u`
(`forget_twoSided_inverse` below): the retraction is two-sided,
which is precisely the collapse of the unrestricted interface. -/
theorem existsUnique_forget :
    ExistsUnique (fun forget : U → B => ∀ b, forget (F.η b) = b) :=
  F.universal id

/-- The unit of a free lift is injective: the forced forgetful map is
a retraction of it.

holds_on Terms: `F.universal`.
Does NOT establish: injectivity alone is not the whole story — for
THIS unrestricted interface surjectivity also holds and is forced
(`freeLift_unit_bijective` below). Non-surjective units occur only
for universal properties relativized to structured carriers and
lawful morphisms (e.g. `Nat → Int` for group completion), which
`FreeLift` does not express; see `UniversalLift.lean`. -/
theorem η_injective : Function.Injective F.η := by
  obtain ⟨forget, hforget, -⟩ := F.existsUnique_forget
  exact injective_of_section ⟨hforget⟩

/-- Rigidity: an endomorphism of a free lift fixing the unit
pointwise is the identity. There is no nontrivial automorphism of a
free lift over the base.

holds_on Terms: `F.universal` (uniqueness at `f = η`).
Does NOT establish: rigidity of non-free lifts. -/
theorem endo_eq_id {g : U → U} (hg : ∀ b, g (F.η b) = F.η b) :
    ∀ u, g u = u := by
  obtain ⟨g₀, hg₀, huniq⟩ := F.universal F.η
  have h1 : g = g₀ := huniq g hg
  have h2 : id = g₀ := huniq id (fun _ => rfl)
  intro u
  rw [h1, ← h2]
  rfl

/-- Any retraction of `η` is also a section of `η`: if
`r (η b) = b` for all `b`, then `η (r u) = u` for all `u`. Proof:
`η ∘ r` is an endomorphism fixing `η` pointwise, hence the identity
by rigidity (`endo_eq_id`, i.e. uniqueness at `f = η`). This is the
step the unrestricted quantification forces and a lawful-morphism
universal property does not: there `η ∘ r` need not even be a lawful
endomorphism, and `r` itself need not exist.

holds_on Terms: `F.universal` (via `endo_eq_id`) and the supplied
retraction law `hr`.
Does NOT establish: existence of a retraction for a relativized
universal property (in general there is none). -/
theorem η_forget_eq_id {r : U → B} (hr : ∀ b, r (F.η b) = b)
    (u : U) : F.η (r u) = u :=
  F.endo_eq_id (g := F.η ∘ r) (fun b => by
    show F.η (r (F.η b)) = F.η b
    rw [hr b]) u

/-- The forced retraction is a two-sided inverse, and it is the
unique map with either law: there is a unique `r : U → B` with
`r ∘ η = id` pointwise, and that same `r` satisfies `η ∘ r = id`
pointwise. So the "forgetful map" of an unrestricted free lift
forgets nothing.

holds_on Terms: `F.universal` at `f = id` and at `f = η`.
Does NOT establish: any such retraction for completions relative to
lawful morphisms; there the unit adjoins genuinely new elements and
no retraction exists (witnesses in `Arithmetic.lean` /
`EulerCore.lean`). -/
theorem forget_twoSided_inverse :
    ExistsUnique (fun r : U → B =>
      (∀ b, r (F.η b) = b) ∧ ∀ u, F.η (r u) = u) := by
  obtain ⟨r, hr, huniq⟩ := F.existsUnique_forget
  exact ⟨r, ⟨hr, F.η_forget_eq_id hr⟩,
    fun r' hr' => huniq r' hr'.1⟩

/-- COLLAPSE THEOREM for the unrestricted interface: the unit of a
`FreeLift` is bijective — injective AND surjective. Surjectivity is
forced because `universal` at `f = id` supplies a retraction `r` and
uniqueness at `f = η` then forces `η ∘ r = id`, so every `u` is
`η (r u)`. Hence an unrestricted free lift adjoins nothing: `U` is
isomorphic to `B` over `B`. This is a limitation of quantifying over
all types and all functions, not of free constructions: relativized
to structured targets and lawful morphisms, the unit of a completion
is typically not surjective (`Nat → Int` misses `-1`, `Int → Rat`
misses `1/2`, `Rat → QGauss` misses `i`; see `UniversalLift.lean`
and its instances).

holds_on Terms: `F.universal`.
Does NOT establish: bijectivity of any relativized completion unit,
or existence of a `FreeLift` with `U` not isomorphic to `B` (the
theorem says there is none). -/
theorem freeLift_unit_bijective :
    Function.Injective F.η ∧ Function.Surjective F.η := by
  obtain ⟨r, hr, -⟩ := F.existsUnique_forget
  exact ⟨F.η_injective,
    fun u => ⟨r u, F.η_forget_eq_id hr u⟩⟩

/-- `freeLift_unit_bijective` in the `IsBijective` packaging. -/
theorem η_isBijective : IsBijective F.η :=
  F.freeLift_unit_bijective

/-- No residual for the unit: `η` collapses no distinction
(injectivity restated via `injective_iff_no_residual`). -/
theorem no_residual_η (a b : B) : ¬ Residual F.η a b :=
  (injective_iff_no_residual F.η).mp F.η_injective a b

/-- No residual for any retraction `r` of `η` either: since
`η (r u) = u`, `r a = r b` forces `a = b`. The forced forgetful map
of an unrestricted free lift loses no distinction — the exact
opposite of a genuine forgetful map with nonempty residual, and the
quantitative form of the collapse.

holds_on Terms: `F.universal` and the retraction law `hr`.
Does NOT establish: empty residual for forgetful maps in general
(`forgetBoolUnit_residual` is a counterexample), or for relativized
completions, where no retraction need exist at all. -/
theorem no_residual_forget {r : U → B} (hr : ∀ b, r (F.η b) = b)
    (a b : U) : ¬ Residual r a b := by
  intro h
  apply h.2
  calc a = F.η (r a) := (F.η_forget_eq_id hr a).symm
    _ = F.η (r b) := by rw [h.1]
    _ = b := F.η_forget_eq_id hr b

/-- The counit toward a competing pointed type: for any `ηV : B → V`
there is a unique comparison map `U → V` sending unit to unit. When
`V` carries structure and `ηV` is its unit, this is the counit of the
free/forgetful adjunction at `V`, stated without category machinery.

holds_on Terms: `F.universal`.
Does NOT establish: that the comparison map preserves any structure
on `V` (that must be checked per structure), or that it is an
isomorphism. -/
theorem existsUnique_counit {V : Type} (ηV : B → V) :
    ExistsUnique (fun ε : U → V => ∀ b, ε (F.η b) = ηV b) :=
  F.universal ηV

/-- Two free lifts of the same base are uniquely isomorphic over the
base: the comparison maps are mutually inverse. Uniqueness of the
free lift is therefore up to unique isomorphism, not on the nose.

holds_on Terms: both universal properties.
Does NOT establish: equality of the carriers, or existence. -/
theorem unique_iso {U' : Type} (F' : AlephMonster.Engine.FreeLift B U') :
    ExistsUnique (fun φ : U → U' => (∀ b, φ (F.η b) = F'.η b) ∧
      ∃ ψ : U' → U, (∀ b, ψ (F'.η b) = F.η b) ∧
        (∀ u, ψ (φ u) = u) ∧ ∀ u', φ (ψ u') = u') := by
  obtain ⟨φ, hφ, hφuniq⟩ := F.existsUnique_counit F'.η
  obtain ⟨ψ, hψ, -⟩ := F'.existsUnique_counit F.η
  refine ⟨φ, ⟨hφ, ψ, hψ, ?_, ?_⟩, fun φ' hφ' => hφuniq φ' hφ'.1⟩
  · apply F.endo_eq_id
    intro b
    rw [hφ b, hψ b]
  · apply F'.endo_eq_id
    intro b
    rw [hψ b, hφ b]

end FreeLift

end AlephMonster.Engine
