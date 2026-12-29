import Aleph.«0.0.0.0.2.Relation»

/-!
# Criterion-relative retention and recovery

AuthorityEffect: None.

This is the analysis-free interface suggested by the Hilbert-space tower
construction. It separates exact recovery of an element from recovery judged
by a selected criterion. The file does not mention norms, inner products,
closedness, limits, or invariant subspaces; those remain obligations of the
analytic development.

`RetainsAt` says that a map transports one selected comparison judgment.
`JudgedRecovery` says that an up/down pair recovers each source point under a
selected judgment. Neither definition supplies diagonal, symmetry, or
transitivity laws. The composition theorems therefore price those explicit
hypotheses (`retainsAt_comp`, `judgedRecovery_comp`, and
`judgedRecovery_comp_judged`).

Terms: the supplied carriers, comparisons, criteria, and up/down maps.
-/

set_option autoImplicit false

namespace Aleph.Relation

universe u v w x y

/-- Exact recovery of points by a supplied up/down pair. -/
def ExactRecovery {X : Type u} {Y : Type v} (up : X → Y) (down : Y → X) : Prop :=
  ∀ x, down (up x) = x

/-- Recovery judged by one criterion of one comparison. -/
def JudgedRecovery {X : Type u} {Y : Type v} {R : Type w} {A : Type x}
    (compare : X → X → R) (judge : A → R → Prop) (criterion : A)
    (up : X → Y) (down : Y → X) : Prop :=
  ∀ x, SameAt compare judge criterion (down (up x)) x

/-- A map retains a selected comparison judgment. -/
def RetainsAt {X : Type u} {Y : Type v} {R : Type w} {A : Type x}
    (sourceCompare : X → X → R) (targetCompare : Y → Y → R)
    (judge : A → R → Prop) (criterion : A) (up : X → Y) : Prop :=
  ∀ a b, SameAt sourceCompare judge criterion a b →
    SameAt targetCompare judge criterion (up a) (up b)

theorem retainsAt_iff_preserves {X : Type u} {Y : Type v} {R : Type w} {A : Type x}
    (sourceCompare : X → X → R) (targetCompare : Y → Y → R)
    (judge : A → R → Prop) (criterion : A) (up : X → Y) :
    RetainsAt sourceCompare targetCompare judge criterion up ↔
      Preserves (SameAt sourceCompare judge criterion)
        (SameAt targetCompare judge criterion) up := Iff.rfl

/-- Criterion-relative commutation of two supplied transformations. -/
def JudgedCommutation {X : Type u} {Y : Type v} {R : Type w} {A : Type x}
    (compare : Y → Y → R) (judge : A → R → Prop) (criterion : A)
    (up : X → Y) (sourceOp : X → X) (targetOp : Y → Y) : Prop :=
  ∀ a, SameAt compare judge criterion (targetOp (up a)) (up (sourceOp a))

def RecoveredDynamics {X : Type u} {Y : Type v}
    (up : X → Y) (down : Y → X) (sourceOp : X → X) (targetOp : Y → Y) : Prop :=
  ∀ a, down (targetOp (up a)) = sourceOp a

theorem exactRecovery_does_not_force_commutation :
    ∃ (up : Bool → Bool × Bool) (down : Bool × Bool → Bool)
      (sourceOp : Bool → Bool) (targetOp : Bool × Bool → Bool × Bool),
      ExactRecovery up down ∧
      RecoveredDynamics up down sourceOp targetOp ∧
      ¬ JudgedCommutation (fun x y : Bool × Bool => x = y)
        (fun _ r => r) () up sourceOp targetOp := by
  refine ⟨(fun x => (x, false)), Prod.fst, (fun _ => false),
    (fun p => (false, p.1)), ?_, ?_, ?_⟩
  · intro x; rfl
  · intro x; rfl
  · intro h
    have h1 := h true
    exact Bool.noConfusion (congrArg Prod.snd h1)

theorem exactRecovery_implies_judgedRecovery
    {X : Type u} {Y : Type v} {R : Type w} {A : Type x}
    {compare : X → X → R} {judge : A → R → Prop} {criterion : A}
    {up : X → Y} {down : Y → X}
    (diagonal : ∀ x, SameAt compare judge criterion x x)
    (exact : ExactRecovery up down) :
    JudgedRecovery compare judge criterion up down := by
  intro x
  rw [exact x]
  exact diagonal x

theorem retainsAt_comp
    {X : Type u} {Y : Type v} {Z : Type w} {R : Type x} {A : Type y}
    {sourceCompare : X → X → R} {middleCompare : Y → Y → R}
    {targetCompare : Z → Z → R} {judge : A → R → Prop} {criterion : A}
    {upXY : X → Y} {upYZ : Y → Z}
    (hXY : RetainsAt sourceCompare middleCompare judge criterion upXY)
    (hYZ : RetainsAt middleCompare targetCompare judge criterion upYZ) :
    RetainsAt sourceCompare targetCompare judge criterion (fun x => upYZ (upXY x)) := by
  intro a b hab
  exact hYZ (upXY a) (upXY b) (hXY a b hab)

theorem judgedRecovery_comp
    {X : Type u} {Y : Type v} {Z : Type w} {R : Type x} {A : Type y}
    {sourceCompare : X → X → R}
    {judge : A → R → Prop} {criterion : A}
    {upXY : X → Y} {downYX : Y → X} {upYZ : Y → Z} {downZY : Z → Y}
    (hXY : JudgedRecovery sourceCompare judge criterion upXY downYX)
    (middle_exact : ExactRecovery upYZ downZY) :
    JudgedRecovery sourceCompare judge criterion
      (fun x => upYZ (upXY x)) (fun z => downYX (downZY z)) := by
  intro x
  dsimp
  rw [middle_exact]
  exact hXY x

/-- Two judged recoveries compose when the downward map preserves
the middle judgment and the source judgment is transitive. -/
theorem judgedRecovery_comp_of_retains
    {X : Type u} {Y : Type v} {Z : Type w} {R : Type x} {A : Type y}
    {sourceCompare : X → X → R} {middleCompare : Y → Y → R}
    {judge : A → R → Prop} {criterion : A}
    {upXY : X → Y} {downYX : Y → X} {upYZ : Y → Z} {downZY : Z → Y}
    (hXY : JudgedRecovery sourceCompare judge criterion upXY downYX)
    (hYZ : JudgedRecovery middleCompare judge criterion upYZ downZY)
    (keep : RetainsAt middleCompare sourceCompare judge criterion downYX)
    (trans : ∀ {a b c}, SameAt sourceCompare judge criterion a b →
      SameAt sourceCompare judge criterion b c → SameAt sourceCompare judge criterion a c) :
    JudgedRecovery sourceCompare judge criterion
      (fun x => upYZ (upXY x)) (fun z => downYX (downZY z)) :=
  fun x => trans (keep _ _ (hYZ (upXY x))) (hXY x)

/-- The first-coordinate judgment distinguishes two classes while allowing
recovery to change the second coordinate inside either class. -/
theorem judgedRecovery_does_not_force_exact :
    ∃ (up : Bool × Bool → Bool) (down : Bool → Bool × Bool),
      JudgedRecovery (fun x y => (x.1, y.1)) (fun _ p => p.1 = p.2) () up down ∧
      ¬ ExactRecovery up down := by
  refine ⟨Prod.fst, fun b => (b, false), fun _ => rfl, ?_⟩
  exact fun h => Bool.false_ne_true (congrArg Prod.snd (h (false, true)))

/-- Stronger counterexample using a nontrivial equivalence relation (agreement
on the first coordinate of `Bool × Bool`). -/
theorem judgedRecovery_nontrivial_not_exact :
    ∃ (compare : (Bool × Bool) → (Bool × Bool) → (Bool × Bool))
      (judge : Unit → (Bool × Bool) → Prop)
      (up : Bool × Bool → Bool × Bool) (down : Bool × Bool → Bool × Bool),
      Equivalence (SameAt compare judge ()) ∧
      (¬ SameAt compare judge () (false, false) (true, false)) ∧
      JudgedRecovery compare judge () up down ∧
      ¬ ExactRecovery up down := by
  let compare (p q : Bool × Bool) : Bool × Bool := (p.1, q.1)
  let judge (_ : Unit) (r : Bool × Bool) : Prop := r.1 = r.2
  refine ⟨compare, judge, (fun p => (p.1, false)), id, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
  · intro h; cases h
  · intro _; rfl
  · intro h
    have bad := h (false, true)
    cases bad

/-- A split monomorphism (`ExactRecovery`) is injective. -/
theorem exactRecovery_injective {X : Type u} {Y : Type v}
    {up : X → Y} {down : Y → X} (h : ExactRecovery up down) :
    Function.Injective up :=
  fun x y hxy => (h x).symm.trans ((congrArg down hxy).trans (h y))

/-- A retraction (`down` in `ExactRecovery`) is surjective. -/
theorem exactRecovery_surjective {X : Type u} {Y : Type v}
    {up : X → Y} {down : Y → X} (h : ExactRecovery up down) :
    Function.Surjective down :=
  fun x => ⟨up x, h x⟩

/-- The induced operator `up ∘ down` on `Y` is idempotent. -/
theorem exactRecovery_idempotent {X : Type u} {Y : Type v}
    {up : X → Y} {down : Y → X} (h : ExactRecovery up down) (y : Y) :
    up (down (up (down y))) = up (down y) :=
  congrArg up (h (down y))

/-- Split monomorphisms (section–retraction pairs) compose. -/
theorem exactRecovery_comp {X : Type u} {Y : Type v} {Z : Type w}
    {upXY : X → Y} {downYX : Y → X} {upYZ : Y → Z} {downZY : Z → Y}
    (hXY : ExactRecovery upXY downYX) (hYZ : ExactRecovery upYZ downZY) :
    ExactRecovery (fun x => upYZ (upXY x)) (fun z => downYX (downZY z)) := by
  intro x
  dsimp only
  rw [hYZ (upXY x), hXY x]

/-- Exact semiconjugacy (`targetOp ∘ up = up ∘ sourceOp`) together with a
retraction yields recovered dynamics (contrasts with `exactRecovery_does_not_force_commutation`). -/
theorem semiconjugacy_implies_recoveredDynamics {X : Type u} {Y : Type v}
    {up : X → Y} {down : Y → X} {sourceOp : X → X} {targetOp : Y → Y}
    (exact : ExactRecovery up down)
    (comm : ∀ a, targetOp (up a) = up (sourceOp a)) :
    RecoveredDynamics up down sourceOp targetOp := by
  intro a
  rw [comm a, exact (sourceOp a)]

#print axioms exactRecovery_implies_judgedRecovery
#print axioms retainsAt_comp
#print axioms judgedRecovery_comp
#print axioms judgedRecovery_comp_of_retains
#print axioms judgedRecovery_does_not_force_exact
#print axioms judgedRecovery_nontrivial_not_exact
#print axioms retainsAt_iff_preserves
#print axioms exactRecovery_does_not_force_commutation
#print axioms exactRecovery_injective
#print axioms exactRecovery_surjective
#print axioms exactRecovery_idempotent
#print axioms exactRecovery_comp
#print axioms semiconjugacy_implies_recoveredDynamics

end Aleph.Relation

