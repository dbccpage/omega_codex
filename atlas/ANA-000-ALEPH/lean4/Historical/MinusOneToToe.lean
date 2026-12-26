import Init

/-!
Minus One to TOE • Historical consolidation
Source revision dbccpage/omega_codex 62ffb7738c6aba56a12df6ef33000fb9eb080625.
The four originals are in the paper's archive_historical directory.

MinusOne.md supplies the early cut sketch and its polarized replacement.
MinusOneToToe.md supplies the constructive synthesis and its original controls.
minus_one_to_toe_further_research.md motivates the independent audits below.
minus_one_to_toe_further_research_targets_v001.md supplies the graph and CHSH
developments and motivates the factoring, contract and cochain results.

The outer namespace keeps both historical versions separate from the One library.
The theorem statements specify the terms of each result. The original numerical
TOE example records a score only. Target 5 tests its realizability separately.
-/

set_option autoImplicit false

namespace Historical

/-! Early sketch. Inc is vacuous and GluePath follows directed edges.
The later LocusEq adds symmetry and the verdict distinguishes hits from misses. -/

namespace MissingPrimitive

/-- A cut token has two ordered roles: admitted and demanded. -/
inductive Port (Cut : Type) : Type
  | adm (c : Cut)
  | dem (c : Cut)

/-- Raw primitive: cut tokens and optional port gluing.
    There are no axioms on the gluing relation. -/
structure CutSystem where
  Cut : Type
  Glue : Port Cut → Port Cut → Prop

/-- A cut token is inhabited as an oriented incidence of its two ports. -/
def CutSystem.Inc (S : CutSystem) (_c : S.Cut) : Prop := True

/-- Connected-component endpoint recovery: reflexive-transitive closure
    of a declared symmetric gluing relation. This is an optional layer. -/
inductive GluePath {C : Type} (g : Port C → Port C → Prop) :
    Port C → Port C → Prop
  | nil (p : Port C) : GluePath g p p
  | step {p q r : Port C} :
      g p q → GluePath g q r → GluePath g p r

/-- A single oriented witness: one token, no reverse token. -/
inductive Two | ff | tt deriving DecidableEq

def singleCut (c : Two) (p : Port Two) : Prop :=
  match c, p with
  | _, Port.adm _ => True
  | _, Port.dem _ => True

/-- The explicit Boolean witness has only ff → tt. -/
def R : Two → Two → Prop
  | Two.ff, Two.tt => True
  | _, _ => False

example : R Two.ff Two.tt ∧ ¬ R Two.tt Two.ff := by
  exact ⟨True.intro, fun h => h⟩

/-- g3 nontransitivity: D 10 11 = false, D 11 12 = false,
    D 10 12 = true. -/
def D3 : Fin 3 → Fin 3 → Prop
  | i, j => i = 0 ∧ j = 2

example :
    ¬ D3 0 1 ∧ ¬ D3 1 2 ∧ D3 0 2 := by
  unfold D3
  decide

/-- Scope obstruction: two states agree on contentOnly and differ on scopeOf.
    Decoder impossibility is the absence of a total function Bool → Nat
    constant on the shared report profile and yielding both 0 and 1. -/
structure ScopeState where
  scopeOf : Nat
  contentOnly : Bool

def scopeObstruction : Prop :=
  ∃ s t : ScopeState,
    s.contentOnly = t.contentOnly ∧
    s.scopeOf ≠ t.scopeOf

example : scopeObstruction := by
  refine ⟨⟨0, false⟩, ⟨1, false⟩, ?_, ?_⟩
  · decide
  · decide

end MissingPrimitive

/-! Polarized confrontations, separation of obstructions and local tests. -/

namespace MinusOne

universe u v

/-! ## Section 1: The MinusOne Primitive (Port-Linked Polarized Confrontation) -/

/-- The two irreducible, static, oriented roles of a confrontation token.
    No temporal before/after order is presupposed. -/
inductive Role where
  | adm
  | dem
  deriving DecidableEq, Repr

/-- A port occurrence belongs strictly to a token and carries one of the two roles.
    No pre-existing global carrier of individuals is assumed. -/
structure Port (Tok : Type u) where
  tok  : Tok
  role : Role
  deriving DecidableEq, Repr

/-- Exhibited confrontation polarity: `hit` (separation/incidence realized) vs
    `miss` (exhibited confrontation with non-separation). Unconfronted pairs
    simply have no token (open-world; no negation-by-failure). -/
inductive Polarity where
  | hit
  | miss
  deriving DecidableEq, Repr

/-- The canonical fixed-point-free polarity twist. -/
def Polarity.flip : Polarity → Polarity
  | .hit  => .miss
  | .miss => .hit

theorem Polarity.flip_fpf (p : Polarity) : p.flip ≠ p := by
  cases p <;> intro h <;> cases h

theorem Polarity.flip_involutive (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Raw MinusOne primitive: exhibited polarized confrontation tokens plus an
    explicitly declared port-gluing relation `Glue`.
    Zero axioms on `Tok`, `verdict`, or `Glue`. -/
structure Confrontation where
  Tok     : Type u
  verdict : Tok → Polarity
  Glue    : Port Tok → Port Tok → Prop

/-- Explicitly priced endpoint recovery: reflexive-symmetric-transitive closure
    of the declared `Glue` relation on ports. Recovers locus identity (wiring),
    NOT observational equivalence. -/
inductive LocusEq {T : Type u} (g : Port T → Port T → Prop) :
    Port T → Port T → Prop where
  | refl  (p : Port T) : LocusEq g p p
  | fwd   {p q : Port T} : g p q → LocusEq g p q
  | bwd   {p q : Port T} : g p q → LocusEq g q p
  | trans {p q r : Port T} : LocusEq g p q → LocusEq g q r → LocusEq g p r

theorem LocusEq.symm {T : Type u} {g : Port T → Port T → Prop}
    {p q : Port T} (h : LocusEq g p q) : LocusEq g q p := by
  induction h with
  | refl p => exact .refl p
  | fwd hpq => exact .bwd hpq
  | bwd hpq => exact .fwd hpq
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

/-- Constructive invariant principle for separating recovered loci without axioms. -/
theorem locusEq_invariant {T : Type u} {I : Type v}
    (g : Port T → Port T → Prop) (inv : Port T → I)
    (hinv : ∀ p q, g p q → inv p = inv q)
    {p q : Port T} (h : LocusEq g p q) : inv p = inv q := by
  induction h with
  | refl _ => rfl
  | fwd hpq => exact hinv _ _ hpq
  | bwd hpq => exact (hinv _ _ hpq).symm
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-! ### Priced Structural Contracts (None Built Into `Confrontation`) -/

/-- Tier 0: No port gluing at all (isolated tokens). -/
def Unlinked (S : Confrontation) : Prop :=
  ∀ p q : Port S.Tok, ¬ S.Glue p q

/-- Tier 1: Gluing only links ports of the same role (strict bipartite separation). -/
def RolePreserving (S : Confrontation) : Prop :=
  ∀ p q : Port S.Tok, S.Glue p q → p.role = q.role

/-- Tier 2 contract: No `hit` token has its `adm` and `dem` ports glued into one locus. -/
def IrreflHit (S : Confrontation) : Prop :=
  ∀ t : S.Tok, S.verdict t = .hit → ¬ LocusEq S.Glue ⟨t, .adm⟩ ⟨t, .dem⟩

/-- K1 Outcome-Determinacy contract: Glued port-pairs cannot exhibit opposite verdicts. -/
def Coherent (S : Confrontation) : Prop :=
  ∀ t₁ t₂ : S.Tok,
    LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ →
    LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩ →
    S.verdict t₁ = S.verdict t₂

theorem unlinked_locusEq_iff {S : Confrontation} (hu : Unlinked S)
    (p q : Port S.Tok) : LocusEq S.Glue p q ↔ p = q := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | fwd hpq => exact False.elim (hu _ _ hpq)
    | bwd hpq => exact False.elim (hu _ _ hpq)
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
  · intro h
    cases h
    exact .refl _

theorem rolePreserving_preserves_role {S : Confrontation} (hrp : RolePreserving S)
    {p q : Port S.Tok} (h : LocusEq S.Glue p q) : p.role = q.role :=
  locusEq_invariant S.Glue (fun x => x.role) hrp h

/-- Role preservation derives irreflexivity (`Δ_support = 2` for every token)
    with zero irreflexivity axiom. -/
theorem rolePreserving_implies_irreflHit {S : Confrontation} (hrp : RolePreserving S) :
    IrreflHit S := by
  intro t _ hEq
  have hr : Role.adm = Role.dem := rolePreserving_preserves_role hrp hEq
  cases hr

/-- Under outcome-determinacy, opposite verdicts on a shared demanded locus
    derive distinct admitted loci without assuming an ambient equality relation. -/
theorem coherent_opposite_verdict_separates_adm {S : Confrontation} (hCoh : Coherent S)
    {t₁ t₂ : S.Tok}
    (hdem : LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩)
    (hne : S.verdict t₁ ≠ S.verdict t₂) :
    ¬ LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ := by
  intro hadm
  exact hne (hCoh t₁ t₂ hadm hdem)

/-! ### Primitive Incidence, Collision, Projection Obstruction, and Missing Image -/

/-- A `hit` confrontation linking recovered locus `a` (admitted) to locus `d` (demanded). -/
def HasHit (S : Confrontation) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .hit ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

/-- A `miss` confrontation linking recovered locus `a` (admitted) to locus `d` (demanded). -/
def HasMiss (S : Confrontation) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .miss ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

/-- Candidate 1 refutation inside MinusOne: any irreflexive-hit system forbids
    every self-hit `HasHit S a a`, blocking Lawvere diagonal self-confrontation. -/
theorem irreflHit_forbids_self_hit {S : Confrontation} (hirr : IrreflHit S)
    (a : Port S.Tok) : ¬ HasHit S a a := by
  intro h
  cases h with
  | intro t ht =>
    cases ht with
    | intro hv hports =>
      exact hirr t hv (.trans hports.1 hports.2.symm)

/-- Two admitted loci collide on a declared report scope `Rep` when they induce
    identical `hit` and `miss` incidence profiles across every port in `Rep`. -/
def ProfileCollision (S : Confrontation) (Rep : Port S.Tok → Prop)
    (a₁ a₂ : Port S.Tok) : Prop :=
  ∀ r : Port S.Tok, Rep r →
    (HasHit S a₁ r ↔ HasHit S a₂ r) ∧ (HasMiss S a₁ r ↔ HasMiss S a₂ r)

/-- Primitive Projection Obstruction (pre-map, pre-equality): two admitted loci
    share an identical report profile on `Rep` yet split (`hit` vs `miss`) on demand `q`. -/
def PrimitiveProjectionObstruction (S : Confrontation)
    (Rep : Port S.Tok → Prop) (q : Port S.Tok) : Prop :=
  ∃ a₁ a₂ : Port S.Tok,
    ProfileCollision S Rep a₁ a₂ ∧ HasHit S a₁ q ∧ HasMiss S a₂ q

/-! ## Section 2: Native Testbed Witnesses & Refutation of Rival Candidates -/

/-! ### 2.1 Testbed 1: `single_oriented_witness_consistent` & Refutation of Symmetric Apartness -/

/-- One token, `hit` verdict, empty gluing (`Unlinked`). -/
def singleWitness : Confrontation where
  Tok     := Unit
  verdict := fun _ => .hit
  Glue    := fun _ _ => False

theorem singleWitness_unlinked : Unlinked singleWitness :=
  fun _ _ h => h

theorem singleWitness_rolePreserving : RolePreserving singleWitness :=
  fun _ _ h => False.elim h

theorem singleWitness_irrefl : IrreflHit singleWitness :=
  rolePreserving_implies_irreflHit singleWitness_rolePreserving

/-- Minimal support (`Δ_support = 2`): the single `hit` token forces two distinct
    recovered endpoints (`adm` ≠ `dem`) with 1 forward witness and 0 reverse witnesses. -/
theorem single_oriented_witness_consistent :
    (¬ LocusEq singleWitness.Glue ⟨(), .adm⟩ ⟨(), .dem⟩) ∧
    HasHit singleWitness ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
    (¬ HasHit singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩) := by
  refine ⟨singleWitness_irrefl () rfl, ⟨(), rfl, .refl _, .refl _⟩, ?_⟩
  intro h
  cases h with
  | intro t ht =>
    have hEq : Port.mk t .adm = Port.mk () .dem :=
      (unlinked_locusEq_iff singleWitness_unlinked _ _).mp ht.2.1
    cases hEq

/-- Refutation of Candidate 2 (Symmetric Apartness): no symmetric relation can coincide
    with `HasHit singleWitness`. -/
theorem symmetric_apartness_refuted_by_single_witness :
    ¬ ∃ Sym : Port Unit → Port Unit → Prop,
      (∀ p q, Sym p q → Sym q p) ∧
      (∀ p q, Sym p q ↔ HasHit singleWitness p q) := by
  intro h
  cases h with
  | intro Sym hSym =>
    have hfwd : Sym ⟨(), .adm⟩ ⟨(), .dem⟩ :=
      (hSym.2 _ _).mpr single_oriented_witness_consistent.2.1
    have hrev : HasHit singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩ :=
      (hSym.2 _ _).mp (hSym.1 _ _ hfwd)
    exact single_oriented_witness_consistent.2.2 hrev

/-! ### 2.2 Testbed 2: `g3_not_transitive` (No Isolated Marker Hack) -/

inductive Idx3 where
  | i0 | i1 | i2
  deriving DecidableEq, Repr

inductive G3Tok where
  | t01 | t12 | t02
  deriving DecidableEq, Repr

def g3Verdict : G3Tok → Polarity
  | .t01 => .miss
  | .t12 => .miss
  | .t02 => .hit

/-- Explicit port gluing for `g3`:
    - `share10` binds locus `10` (`t01.adm` ↔ `t02.adm`)
    - `share11` binds locus `11` (`t01.dem` ↔ `t12.adm`) — recovered purely from the two `miss` tokens!
    - `share12` binds locus `12` (`t12.dem` ↔ `t02.dem`) -/
inductive G3Glue : Port G3Tok → Port G3Tok → Prop where
  | share10 : G3Glue ⟨.t01, .adm⟩ ⟨.t02, .adm⟩
  | share11 : G3Glue ⟨.t01, .dem⟩ ⟨.t12, .adm⟩
  | share12 : G3Glue ⟨.t12, .dem⟩ ⟨.t02, .dem⟩

def g3System : Confrontation where
  Tok     := G3Tok
  verdict := g3Verdict
  Glue    := G3Glue

def g3Locus : Port G3Tok → Idx3
  | ⟨.t01, .adm⟩ => .i0
  | ⟨.t01, .dem⟩ => .i1
  | ⟨.t12, .adm⟩ => .i1
  | ⟨.t12, .dem⟩ => .i2
  | ⟨.t02, .adm⟩ => .i0
  | ⟨.t02, .dem⟩ => .i2

theorem g3Glue_respects_locus (p q : Port G3Tok) (h : G3Glue p q) :
    g3Locus p = g3Locus q := by
  cases h <;> rfl

theorem g3_irrefl : IrreflHit g3System := by
  intro t hv hEq
  have hi := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus hEq
  cases t <;> cases hv <;> cases hi

theorem g3_coherent : Coherent g3System := by
  intro t₁ t₂ ha hd
  have ha' := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ha
  have hd' := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus hd
  cases t₁ <;> cases t₂ <;> first | rfl | (cases ha'; done) | (cases hd'; done)

/-- Chaining `10 → 11 → 12` requires cross-role gluing (`dem ↔ adm`), strictly placing
    `g3` in Tier 2 above `RolePreserving` while still obeying `IrreflHit`. -/
theorem g3_not_rolePreserving : ¬ RolePreserving g3System := by
  intro hrp
  have hr : Role.dem = Role.adm := hrp _ _ .share11
  cases hr

def g3Loc10 : Port G3Tok := ⟨.t01, .adm⟩
def g3Loc11 : Port G3Tok := ⟨.t01, .dem⟩
def g3Loc12 : Port G3Tok := ⟨.t12, .dem⟩

/-- `g3_not_transitive` natively on `g3System`:
    `10–11` is `miss` (no `hit`), `11–12` is `miss` (no `hit`), yet `10–12` is `hit` (no `miss`).
    Refutes free cotransitivity and automatic transitivity of bare non-apartness. -/
theorem g3_not_transitive :
    HasMiss g3System g3Loc10 g3Loc11 ∧ (¬ HasHit g3System g3Loc10 g3Loc11) ∧
    HasMiss g3System g3Loc11 g3Loc12 ∧ (¬ HasHit g3System g3Loc11 g3Loc12) ∧
    HasHit  g3System g3Loc10 g3Loc12 ∧ (¬ HasMiss g3System g3Loc10 g3Loc12) := by
  refine ⟨⟨.t01, rfl, .refl _, .refl _⟩, ?_,
          ⟨.t12, rfl, .bwd .share11, .refl _⟩, ?_,
          ⟨.t02, rfl, .bwd .share10, .bwd .share12⟩, ?_⟩
  · intro h
    cases h with
    | intro t ht =>
      have hd := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.2
      cases t with
      | t01 => cases ht.1
      | t12 => cases ht.1
      | t02 => cases hd
  · intro h
    cases h with
    | intro t ht =>
      have ha := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.1
      cases t with
      | t01 => cases ht.1
      | t12 => cases ht.1
      | t02 => cases ha
  · intro h
    cases h with
    | intro t ht =>
      have ha := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.1
      have hd := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ht.2.2
      cases t with
      | t01 => cases hd
      | t12 => cases ha
      | t02 => cases ht.1

/-! ### 2.3 Testbed 3: `scope_obstruction` (Native `Confrontation` + Functional `AlephCore.Kernel`) -/

inductive ScopeTok where
  | s0_content | s1_content | s0_scope | s1_scope
  deriving DecidableEq, Repr

def scopeVerdict : ScopeTok → Polarity
  | .s0_content => .miss
  | .s1_content => .miss
  | .s0_scope   => .miss
  | .s1_scope   => .hit

inductive ScopeGlue : Port ScopeTok → Port ScopeTok → Prop where
  | shareS0      : ScopeGlue ⟨.s0_content, .adm⟩ ⟨.s0_scope, .adm⟩
  | shareS1      : ScopeGlue ⟨.s1_content, .adm⟩ ⟨.s1_scope, .adm⟩
  | shareContent : ScopeGlue ⟨.s0_content, .dem⟩ ⟨.s1_content, .dem⟩
  | shareScope   : ScopeGlue ⟨.s0_scope, .dem⟩ ⟨.s1_scope, .dem⟩

def scopeSystem : Confrontation where
  Tok     := ScopeTok
  verdict := scopeVerdict
  Glue    := ScopeGlue

inductive ScopeLocus where
  | st0 | st1 | repContent | demScope
  deriving DecidableEq, Repr

def scopeLocus : Port ScopeTok → ScopeLocus
  | ⟨.s0_content, .adm⟩ => .st0
  | ⟨.s0_scope,   .adm⟩ => .st0
  | ⟨.s1_content, .adm⟩ => .st1
  | ⟨.s1_scope,   .adm⟩ => .st1
  | ⟨.s0_content, .dem⟩ => .repContent
  | ⟨.s1_content, .dem⟩ => .repContent
  | ⟨.s0_scope,   .dem⟩ => .demScope
  | ⟨.s1_scope,   .dem⟩ => .demScope

theorem scopeSystem_rolePreserving : RolePreserving scopeSystem := by
  intro p q h
  cases h <;> rfl

theorem scopeGlue_respects_locus (p q : Port ScopeTok) (h : ScopeGlue p q) :
    scopeLocus p = scopeLocus q := by
  cases h <;> rfl

theorem scopeSystem_coherent : Coherent scopeSystem := by
  intro t₁ t₂ ha hd
  have ha' := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus ha
  have hd' := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus hd
  cases t₁ <;> cases t₂ <;> first | rfl | (cases ha'; done) | (cases hd'; done)

def ScopeRep (p : Port ScopeTok) : Prop :=
  scopeLocus p = .repContent

private theorem scope_rep_glued_s0 (r : Port ScopeTok) (hr : ScopeRep r) :
    LocusEq ScopeGlue ⟨.s0_content, .dem⟩ r := by
  cases r with
  | mk tok role =>
    cases tok <;> cases role <;> first | exact .refl _ | exact .fwd .shareContent | cases hr

private theorem scope_rep_glued_s1 (r : Port ScopeTok) (hr : ScopeRep r) :
    LocusEq ScopeGlue ⟨.s1_content, .dem⟩ r := by
  cases r with
  | mk tok role =>
    cases tok <;> cases role <;> first | exact .refl _ | exact .bwd .shareContent | cases hr

/-- Native MinusOne witness of `scope_obstruction` at Tier 1 (`RolePreserving`):
    no cross-role gluing, no diagonal, no maps, no equality assumed. -/
theorem scope_primitive_obstruction :
    PrimitiveProjectionObstruction scopeSystem ScopeRep ⟨.s1_scope, .dem⟩ := by
  refine ⟨⟨.s1_scope, .adm⟩, ⟨.s0_scope, .adm⟩, ?_,
          ⟨.s1_scope, rfl, .refl _, .refl _⟩,
          ⟨.s0_scope, rfl, .refl _, .fwd .shareScope⟩⟩
  intro r hr
  constructor
  · constructor
    · intro h
      cases h with
      | intro t ht =>
        have hd := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus ht.2.2
        cases t with
        | s0_content => cases ht.1
        | s1_content => cases ht.1
        | s0_scope   => cases ht.1
        | s1_scope   =>
          have hbad : ScopeLocus.demScope = ScopeLocus.repContent := Eq.trans hd hr
          cases hbad
    · intro h
      cases h with
      | intro t ht =>
        have hd := locusEq_invariant ScopeGlue scopeLocus scopeGlue_respects_locus ht.2.2
        cases t with
        | s0_content => cases ht.1
        | s1_content => cases ht.1
        | s0_scope   => cases ht.1
        | s1_scope   =>
          have hbad : ScopeLocus.demScope = ScopeLocus.repContent := Eq.trans hd hr
          cases hbad
  · constructor
    · intro _
      exact ⟨.s0_content, rfl, .fwd .shareS0, scope_rep_glued_s0 r hr⟩
    · intro _
      exact ⟨.s1_content, rfl, .fwd .shareS1, scope_rep_glued_s1 r hr⟩

/-- Functional `AlephCore.Kernel` obstruction and decoder impossibility (`O_blocks_factors`). -/
def KernelO {X R Q : Type} (report : X → R) (demand : X → Q) (a b : X) : Prop :=
  report a = report b ∧ demand a ≠ demand b

def Factors {X R Q : Type} (report : X → R) (demand : X → Q) : Prop :=
  ∃ decode : R → Q, ∀ x : X, decode (report x) = demand x

theorem O_blocks_factors {X R Q : Type} {report : X → R} {demand : X → Q} {a b : X}
    (h : KernelO report demand a b) : ¬ Factors report demand := by
  intro hf
  cases hf with
  | intro decode hdec =>
    exact h.2 (Eq.trans (hdec a).symm (Eq.trans (congrArg decode h.1) (hdec b)))

def contentOnly (s : Nat × Bool) : Bool := s.2
def scopeOf (s : Nat × Bool) : Nat := s.1

theorem scope_obstruction : KernelO contentOnly scopeOf (0, false) (1, false) :=
  ⟨rfl, fun h => by cases h⟩

theorem scope_not_decodable : ¬ Factors contentOnly scopeOf :=
  O_blocks_factors scope_obstruction

/-! ## Section 3: Unification & Separation of Lawvere and Projection Obstruction -/

/-! ### 3.1 Native Confrontation Lawvere Theorem (Tier 3: Explicit Self-Pairing Cost) -/

/-- Tier-3 diagonal cost: an explicit self-pairing supplying, for every locus `a` in
    `Rows`, a confrontation token whose `adm` and `dem` ports are BOTH glued to `a`. -/
structure SelfPairing (S : Confrontation) (Rows : Port S.Tok → Prop) where
  diagTok : (a : Port S.Tok) → Rows a → S.Tok
  adm_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .adm⟩ a
  dem_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .dem⟩ a

def diagSpec {S : Confrontation} {Rows : Port S.Tok → Prop}
    (P : SelfPairing S Rows) (a : Port S.Tok) (ha : Rows a) : Polarity :=
  (S.verdict (P.diagTok a ha)).flip

/-- Native MinusOne Lawvere Theorem (no maps, no sets, no classical negation):
    Outcome-determinacy (`Coherent S`) + explicit diagonal self-pairing (`SelfPairing`)
    + polarity twist (`Polarity.flip`) obstructs full row representation. -/
theorem confrontation_lawvere_missing_image
    (S : Confrontation) (hCoh : Coherent S)
    (Rows : Port S.Tok → Prop) (P : SelfPairing S Rows) :
    ¬ ∃ a : Port S.Tok, ∃ _ha : Rows a,
      ∀ c : Port S.Tok, ∀ hc : Rows c,
        (diagSpec P c hc = .hit  → HasHit  S a c) ∧
        (diagSpec P c hc = .miss → HasMiss S a c) := by
  intro h
  cases h with
  | intro a haRest =>
    cases haRest with
    | intro ha hrep =>
      have hdiag := hrep a ha
      cases hv : S.verdict (P.diagTok a ha) with
      | hit =>
        have hspec : diagSpec P a ha = .miss := by
          unfold diagSpec
          rw [hv]
          rfl
        cases hdiag.2 hspec with
        | intro t ht =>
          have hadm : LocusEq S.Glue ⟨t, .adm⟩ ⟨P.diagTok a ha, .adm⟩ :=
            .trans ht.2.1 (P.adm_eq a ha).symm
          have hdem : LocusEq S.Glue ⟨t, .dem⟩ ⟨P.diagTok a ha, .dem⟩ :=
            .trans ht.2.2 (P.dem_eq a ha).symm
          have hveq : S.verdict t = S.verdict (P.diagTok a ha) :=
            hCoh t (P.diagTok a ha) hadm hdem
          have hbad : Polarity.miss = Polarity.hit :=
            Eq.trans ht.1.symm (Eq.trans hveq hv)
          cases hbad
      | miss =>
        have hspec : diagSpec P a ha = .hit := by
          unfold diagSpec
          rw [hv]
          rfl
        cases hdiag.1 hspec with
        | intro t ht =>
          have hadm : LocusEq S.Glue ⟨t, .adm⟩ ⟨P.diagTok a ha, .adm⟩ :=
            .trans ht.2.1 (P.adm_eq a ha).symm
          have hdem : LocusEq S.Glue ⟨t, .dem⟩ ⟨P.diagTok a ha, .dem⟩ :=
            .trans ht.2.2 (P.dem_eq a ha).symm
          have hveq : S.verdict t = S.verdict (P.diagTok a ha) :=
            hCoh t (P.diagTok a ha) hadm hdem
          have hbad : Polarity.hit = Polarity.miss :=
            Eq.trans ht.1.symm (Eq.trans hveq hv)
          cases hbad

/-! ### 3.2 Bipartite Escape (Dropping Diagonal Self-Pairing Restores Full Cover) -/

inductive Row4 where | r0 | r1 | r2 | r3 deriving DecidableEq, Repr
inductive Col2 where | c0 | c1 deriving DecidableEq, Repr

def bipartiteTable : Row4 → Col2 → Polarity
  | .r0, .c0 => .miss
  | .r0, .c1 => .miss
  | .r1, .c0 => .miss
  | .r1, .c1 => .hit
  | .r2, .c0 => .hit
  | .r2, .c1 => .miss
  | .r3, .c0 => .hit
  | .r3, .c1 => .hit

/-- Separating admitted rows from demanded columns removes diagonal self-pairing,
    allowing 100% surjective cover alongside fixed-point-free `Polarity.flip`. -/
theorem bipartite_full_cover_without_diagonal_reuse :
    ∀ g : Col2 → Polarity, ∃ r : Row4, ∀ c : Col2, bipartiteTable r c = g c := by
  intro g
  cases h0 : g .c0 with
  | miss =>
    cases h1 : g .c1 with
    | miss =>
      refine ⟨.r0, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm
    | hit =>
      refine ⟨.r1, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm
  | hit =>
    cases h1 : g .c1 with
    | miss =>
      refine ⟨.r2, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm
    | hit =>
      refine ⟨.r3, fun c => ?_⟩
      cases c
      · exact h0.symm
      · exact h1.symm

/-! ### 3.3 Functional Specialization: Separation Countermodels & Exact Bridge Theorem -/

def MissingImage {A Y : Type} (E : A → A → Y) (g : A → Y) : Prop :=
  ¬ (∃ a : A, ∀ x : A, E a x = g x)

def ProjectionObstruction {X R Z : Type} (π : X → R) (q : X → Z) : Prop :=
  ∃ x y : X, π x = π y ∧ q x ≠ q y

theorem diagonal_not_represented {A Y : Type} (E : A → A → Y) (t : Y → Y)
    (free : ∀ y : Y, t y ≠ y) :
    MissingImage E (fun x => t (E x x)) := by
  intro h
  cases h with
  | intro a ha =>
    exact free (E a a) (ha a).symm

/-- Countermodel 1: Missing diagonal representation with ZERO projection obstruction
    under the lossless report `π = id`. -/
theorem missing_image_without_projection_obstruction :
    let E : Bool → Bool → Bool := fun _ _ => false
    let d : Bool → Bool := fun x => !(E x x)
    MissingImage E d ∧
      ¬ ProjectionObstruction (fun g : Bool → Bool => g) (fun g => g false) := by
  refine ⟨diagonal_not_represented (fun _ _ => false) (fun b => !b)
            (fun b => by cases b <;> intro h <;> cases h), ?_⟩
  intro h
  cases h with
  | intro x h1 =>
    cases h1 with
    | intro y h2 =>
      exact h2.2 (congrArg (fun g => g false) h2.1)

/-- Countermodel 2: Nontrivial projection obstruction with ZERO missing image
    (on `Y = Unit`, every `Bool → Unit` is represented). -/
theorem projection_obstruction_without_missing_image :
    let E : Bool → Bool → Unit := fun _ _ => ()
    (∀ g : Bool → Unit, ¬ MissingImage E g) ∧
      ProjectionObstruction (fun _ : Bool => ()) (fun b : Bool => b) := by
  refine ⟨?_, ⟨false, true, rfl, fun h => by cases h⟩⟩
  intro g hmiss
  exact hmiss ⟨false, fun x => by cases g x; rfl⟩

/-- General Bridge (Sufficiency): Missing image becomes a projection obstruction
    precisely when a represented row collides with the missing diagonal under `π`
    and separates from it under demand `q`. -/
theorem missing_image_collision_induces_projection_obstruction
    {A Y R Z : Type} (E : A → A → Y) (t : Y → Y)
    (π : (A → Y) → R) (q : (A → Y) → Z) (a₀ : A)
    (hcoll : π (E a₀) = π (fun x => t (E x x)))
    (hsep  : q (E a₀) ≠ q (fun x => t (E x x))) :
    ProjectionObstruction π q :=
  ⟨E a₀, (fun x => t (E x x)), hcoll, hsep⟩

/-- Exact Constructive Bridge (Biconditional): For any decidable representability
    demand `repBool`, `ProjectionObstruction π repBool` holds IF AND ONLY IF some
    represented function collides under `π` with some missing-image function. -/
theorem bridge_decidable_rep_iff
    {A Y R : Type} (E : A → A → Y) (π : (A → Y) → R)
    (repBool : (A → Y) → Bool)
    (hSpec : ∀ g : A → Y, repBool g = true ↔ ∃ a : A, ∀ x : A, E a x = g x) :
    ProjectionObstruction π repBool ↔
      ∃ f g : A → Y, (∃ a : A, ∀ x : A, E a x = f x) ∧ MissingImage E g ∧ π f = π g := by
  constructor
  · intro h
    cases h with
    | intro x h1 =>
      cases h1 with
      | intro y h2 =>
        cases hx : repBool x with
        | true =>
          cases hy : repBool y with
          | true =>
            exact False.elim (h2.2 (Eq.trans hx hy.symm))
          | false =>
            refine ⟨x, y, (hSpec x).mp hx, ?_, h2.1⟩
            intro hrep
            have ht : repBool y = true := (hSpec y).mpr hrep
            have hft : false = true := Eq.trans hy.symm ht
            cases hft
        | false =>
          cases hy : repBool y with
          | true =>
            refine ⟨y, x, (hSpec y).mp hy, ?_, h2.1.symm⟩
            intro hrep
            have ht : repBool x = true := (hSpec x).mpr hrep
            have hft : false = true := Eq.trans hx.symm ht
            cases hft
          | false =>
            exact False.elim (h2.2 (Eq.trans hx hy.symm))
  · intro h
    cases h with
    | intro f h1 =>
      cases h1 with
      | intro g h2 =>
        refine ⟨f, g, h2.2.2, ?_⟩
        intro heq
        have hf : repBool f = true := (hSpec f).mpr h2.1
        have hg : repBool g = true := Eq.trans heq.symm hf
        exact h2.2.1 ((hSpec g).mp hg)

/-- Exact recovery of `constant_report_induces_projection_obstruction` (zero axioms). -/
theorem constant_report_induces_projection_obstruction
    {A Y : Type} (E : A → A → Y) (a₀ : A) (t : Y → Y) (free : ∀ y : Y, t y ≠ y) :
    ProjectionObstruction
      (fun _ : (A → Y) => ())
      (fun g : (A → Y) => ∃ a : A, ∀ x : A, E a x = g x) := by
  refine ⟨E a₀, (fun x => t (E x x)), rfl, ?_⟩
  intro heq
  have hrep : ∃ a : A, ∀ x : A, E a x = E a₀ x := ⟨a₀, fun _ => rfl⟩
  have hdiag : ∃ a : A, ∀ x : A, E a x = t (E x x) := Eq.mp heq hrep
  exact diagonal_not_represented E t free hdiag

/-! ### 3.4 Substructural Contrast: Pointed Magmoidal Category with Local Comagma Diagonals -/

set_option linter.checkUnivs false in
/-- Davydov–Selinger–Street minimal categorical layer for Lawvere's fixed-point theorem:
    no Cartesian projections, no terminal `bang`, no monoidal coherence — ONLY
    composition, a binary magma `#`, a designated point `pt`, and a local diagonal
    comagma `diag` natural on `pt`-points (categorical counterpart of Tier-3 `SelfPairing`). -/
structure PointedMagmoidalDiag where
  Obj         : Type u
  Hom         : Obj → Obj → Type v
  comp        : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp_assoc  : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
                  comp (comp h g) f = comp h (comp g f)
  tensorObj   : Obj → Obj → Obj
  tensorHom   : {A B C D : Obj} → Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  pt          : Obj
  diag        : (A : Obj) → Hom A (tensorObj A A)
  diag_pt_nat : ∀ {A : Obj} (a : Hom pt A),
                  comp (diag A) a = comp (tensorHom a a) (diag pt)

theorem magmoidal_lawvere_fixed_point (M : PointedMagmoidalDiag.{u, v})
    {A C : M.Obj} (F : M.Hom (M.tensorObj A A) C)
    (weakRowSurj : ∀ g : M.Hom A C, ∃ a : M.Hom M.pt A,
      ∀ x : M.Hom M.pt A, M.comp F (M.comp (M.tensorHom a x) (M.diag M.pt)) = M.comp g x)
    (t : M.Hom C C) :
    ∃ y : M.Hom M.pt C, M.comp t y = y := by
  let g : M.Hom A C := M.comp t (M.comp F (M.diag A))
  cases weakRowSurj g with
  | intro a ha =>
    refine ⟨M.comp F (M.comp (M.diag A) a), ?_⟩
    have h1 : M.comp (M.comp t (M.comp F (M.diag A))) a =
        M.comp t (M.comp F (M.comp (M.diag A) a)) :=
      Eq.trans (M.comp_assoc t (M.comp F (M.diag A)) a)
        (congrArg (M.comp t) (M.comp_assoc F (M.diag A) a))
    exact Eq.trans h1.symm
      (Eq.trans (ha a).symm (congrArg (M.comp F) (M.diag_pt_nat a).symm))

/-! ## Section 4: Deriving the Dual Triad as Strictly Higher-Cost Layers -/

/-! ### 4.1 Layer A: Kernel / Image from Total Functional Incidence -/

def Ker {A B : Type} (f : A → B) (a₁ a₂ : A) : Prop := f a₁ = f a₂
def Im  {A B : Type} (f : A → B) (b : B) : Prop := ∃ a : A, f a = b

/-- Once functionality and totality are paid for (`f : A → B`), `Ker f` is exact
    graph-incidence equivalence and `¬ Im f` is an empty admitted fiber. -/
theorem ker_iff_incidence_profile_eq {A B : Type} (f : A → B) (a₁ a₂ : A) :
    Ker f a₁ a₂ ↔ ∀ b : B, (f a₁ = b ↔ f a₂ = b) := by
  constructor
  · intro h b
    rw [h]
  · intro h
    exact (h (f a₁)).mp rfl |>.symm

theorem not_im_iff_empty_fiber {A B : Type} (f : A → B) (b : B) :
    ¬ Im f b ↔ ∀ a : A, f a ≠ b := by
  constructor
  · intro h a ha
    exact h ⟨a, ha⟩
  · intro h hi
    cases hi with
    | intro a ha => exact h a ha

theorem projectionObstruction_iff_ker_split {X R Z : Type} (π : X → R) (q : X → Z) :
    ProjectionObstruction π q ↔ ∃ x y : X, Ker π x y ∧ q x ≠ q y :=
  ⟨fun h => h, fun h => h⟩

/-! ### 4.2 Layer B: Quotient / Residual & Contextual Congruence Falsifier (Nixon / GTOC) -/

/-- Paying for a total report `π : X → R` upgrades bare non-apartness into a genuine
    equivalence relation (`ReportEq`), unlike bare `¬ HasHit` in `g3_not_transitive`. -/
def ReportEq {X R : Type} (π : X → R) (x y : X) : Prop := π x = π y

theorem reportEq_refl  {X R : Type} (π : X → R) (x : X) : ReportEq π x x := rfl
theorem reportEq_symm  {X R : Type} (π : X → R) {x y : X} (h : ReportEq π x y) :
    ReportEq π y x := h.symm
theorem reportEq_trans {X R : Type} (π : X → R) {x y z : X}
    (h1 : ReportEq π x y) (h2 : ReportEq π y z) : ReportEq π x z := Eq.trans h1 h2

/-- Falsifier 4 (Pointwise demand equality ≠ contextual congruence):
    3-state model `g(0)=2, g(1)=1, g(2)=2` with demand `D(0)=false, D(1)=false, D(2)=true`.
    States `0` and `1` have identical pointwise demand yet diverge under context `g`. -/
def ctxStep : Idx3 → Idx3
  | .i0 => .i2
  | .i1 => .i1
  | .i2 => .i2

def ctxDemand : Idx3 → Bool
  | .i0 => false
  | .i1 => false
  | .i2 => true

theorem pointwise_eq_not_congruence :
    ctxDemand .i0 = ctxDemand .i1 ∧
    ctxDemand (ctxStep .i0) ≠ ctxDemand (ctxStep .i1) ∧
    ¬ Factors ctxDemand (fun s => ctxDemand (ctxStep s)) := by
  refine ⟨rfl, (fun h => by cases h), ?_⟩
  exact O_blocks_factors (a := .i0) (b := .i1) ⟨rfl, (fun h => by cases h)⟩

/-! ### 4.3 Layer C: Boundary / Coboundary, Equal-Support Falsifier, and LGGR -/

/-- Exact finite coefficient group `Z3` (abelian structure paid for explicitly). -/
inductive Z3 where
  | z0 | z1 | z2
  deriving DecidableEq, Repr

def Z3.add : Z3 → Z3 → Z3
  | .z0, y   => y
  | x,   .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

def Z3.neg : Z3 → Z3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

def Z3.sub (x y : Z3) : Z3 := Z3.add x (Z3.neg y)

/-- Coboundary `d0 : C0(C3; Z3) → C1(C3; Z3)` and cycle closure `d1 : C1 → C2 = Z3`. -/
def d0Z3 (f : Idx3 → Z3) : Idx3 → Z3
  | .i0 => Z3.sub (f .i1) (f .i0)
  | .i1 => Z3.sub (f .i2) (f .i1)
  | .i2 => Z3.sub (f .i0) (f .i2)

def d1Z3 (ω : Idx3 → Z3) : Z3 :=
  Z3.add (Z3.add (ω .i0) (ω .i1)) (ω .i2)

private theorem z3_cycle_cancel (a b c : Z3) :
    Z3.add (Z3.add (Z3.sub b a) (Z3.sub c b)) (Z3.sub a c) = .z0 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem c3_d1_d0_zero (f : Idx3 → Z3) : d1Z3 (d0Z3 f) = .z0 :=
  z3_cycle_cancel (f .i0) (f .i1) (f .i2)

def IsExactZ3 (ω : Idx3 → Z3) : Prop :=
  ∃ f : Idx3 → Z3, ∀ e : Idx3, d0Z3 f e = ω e

theorem exact_implies_closedZ3 {ω : Idx3 → Z3} (h : IsExactZ3 ω) : d1Z3 ω = .z0 := by
  cases h with
  | intro f hf =>
    have h0 : ω .i0 = d0Z3 f .i0 := (hf .i0).symm
    have h1 : ω .i1 = d0Z3 f .i1 := (hf .i1).symm
    have h2 : ω .i2 = d0Z3 f .i2 := (hf .i2).symm
    change Z3.add (Z3.add (ω .i0) (ω .i1)) (ω .i2) = .z0
    rw [h0, h1, h2]
    exact c3_d1_d0_zero f

/-- Two `Z3`-valued 1-cochains on `C3` with IDENTICAL nonzero cut support `{i0, i1}`:
    `omegaExact = (1, -1, 0)` (exact coboundary) vs `omegaNonExact = (1, 1, 0)` (non-exact). -/
def omegaExact : Idx3 → Z3
  | .i0 => .z1
  | .i1 => .z2
  | .i2 => .z0

def omegaNonExact : Idx3 → Z3
  | .i0 => .z1
  | .i1 => .z1
  | .i2 => .z0

def exactPotential : Idx3 → Z3
  | .i0 => .z0
  | .i1 => .z1
  | .i2 => .z0

/-- Falsifier 2 (Repaired): Identical cut-support incidence `{i0, i1}` hosts both an
    exact coboundary (`omegaExact`, nonzero raw residual yet zero quotient obstruction)
    and a non-exact 1-cochain (`omegaNonExact`, nonzero quotient obstruction).
    Proves additive/coboundary structure is strictly richer than pure cut-support incidence. -/
theorem equal_support_separates_exact_and_nonexact :
    (∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
    (omegaExact .i0 ≠ .z0) ∧
    IsExactZ3 omegaExact ∧
    (¬ IsExactZ3 omegaNonExact) := by
  refine ⟨?_, (fun h => by cases h), ⟨exactPotential, fun e => by cases e <;> rfl⟩, ?_⟩
  · intro e
    cases e with
    | i0 => exact ⟨fun h => h, fun h => h⟩
    | i1 => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | i2 => exact ⟨fun h => h, fun h => h⟩
  · intro h
    have hc : d1Z3 omegaNonExact = .z0 := exact_implies_closedZ3 h
    cases hc

/-! ### 4.4 Local Green / Global Red (3-Patch Carrier, `I = 6`) & Coupled Soundness -/

inductive Patch3 where | p0 | p1 | p2 deriving DecidableEq, Repr

inductive Edge6 where
  | e01_0 | e01_1 | e12_1 | e12_2 | e20_2 | e20_0
  deriving DecidableEq, Repr

structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Vec3.l1 (v : Vec3) : Nat := v.x.natAbs + v.y.natAbs + v.z.natAbs
def Vec3.sub (u v : Vec3) : Vec3 := ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩

def patchUpper : Edge6 → Patch3
  | .e01_0 => .p0
  | .e01_1 => .p1
  | .e12_1 => .p1
  | .e12_2 => .p2
  | .e20_2 => .p2
  | .e20_0 => .p0

def patchSectionUpper : Patch3 → Vec3
  | .p0 => ⟨1, 0, 0⟩
  | .p1 => ⟨0, 1, 0⟩
  | .p2 => ⟨0, 0, 1⟩

def patchDefect (e : Edge6) : Vec3 :=
  Vec3.sub (patchSectionUpper (patchUpper e)) ⟨0, 0, 0⟩

def patchGlobalI : Nat :=
  (patchDefect .e01_0).l1 + (patchDefect .e01_1).l1 +
  (patchDefect .e12_1).l1 + (patchDefect .e12_2).l1 +
  (patchDefect .e20_2).l1 + (patchDefect .e20_0).l1

def delCoord : Patch3 → Vec3 → Int × Int
  | .p0, v => (v.y, v.z)
  | .p1, v => (v.x, v.z)
  | .p2, v => (v.x, v.y)

def l1Pair (p : Int × Int) : Nat := p.1.natAbs + p.2.natAbs

def patchLocalTally : Patch3 → Nat
  | .p0 => l1Pair (delCoord .p0 (patchDefect .e01_0)) +
           l1Pair (delCoord .p0 (patchDefect .e20_0))
  | .p1 => l1Pair (delCoord .p1 (patchDefect .e01_1)) +
           l1Pair (delCoord .p1 (patchDefect .e12_1))
  | .p2 => l1Pair (delCoord .p2 (patchDefect .e12_2)) +
           l1Pair (delCoord .p2 (patchDefect .e20_2))

/-- Proposition 7.4.5 (3-Patch Local Green / Global Red):
    Full edge coverage and every local observer tally equals 0 (All-Green),
    while the global compatibility defect norm equals 6 (Global Red). -/
theorem lggr_three_patch_all_green_global_red :
    (∀ e : Edge6, ∃ α : Patch3, patchUpper e = α) ∧
    (∀ α : Patch3, patchLocalTally α = 0) ∧
    patchGlobalI = 6 := by
  refine ⟨fun e => ⟨patchUpper e, rfl⟩, ?_, rfl⟩
  intro α
  cases α <;> rfl

/-- Zero-axiom helper: `(-x).natAbs = 0 → x = 0` by pure `Int` constructor reduction. -/
theorem int_eq_zero_of_neg_natAbs_eq_zero (x : Int) (h : (-x).natAbs = 0) : x = 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ _ => cases h
  | negSucc _ =>
    cases h

structure CoupledSection where
  atX  : Int × Int
  atU1 : Int × Int
  atU2 : Int × Int

def coupledDefect (s : CoupledSection) : Int × Int := (-s.atX.1, -s.atX.2)
def coupledQ1 (v : Int × Int) : Int := v.2
def coupledQ2 (v : Int × Int) : Int := v.1
def coupledJ1 (s : CoupledSection) : Nat := (coupledQ1 (coupledDefect s)).natAbs
def coupledJ2 (s : CoupledSection) : Nat := (coupledQ2 (coupledDefect s)).natAbs
def coupledI  (s : CoupledSection) : Nat :=
  (coupledDefect s).1.natAbs + (coupledDefect s).2.natAbs +
  ((coupledDefect s).1.natAbs + (coupledDefect s).2.natAbs)

/-- Proposition 7.4.7-B (Non-necessity of joint-kernel triviality on coupled carriers):
    Every edge has a nontrivial watcher kernel (`K_1 ∋ (1,0)`, `K_2 ∋ (0,1)`), yet
    shared-fiber coboundary coupling forces All-Green → `I(s) = 0 ∧ s(x) = (0,0)`. -/
theorem coupled_two_edge_nontrivial_kernels_sound :
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ1 v = 0) ∧
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ2 v = 0) ∧
    (∀ s : CoupledSection, coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = (0, 0)) := by
  refine ⟨⟨(1, 0), (fun h => by cases h), rfl⟩,
          ⟨(0, 1), (fun h => by cases h), rfl⟩, ?_⟩
  intro s h1 h2
  constructor
  · unfold coupledI coupledDefect
    change (-s.atX.fst).natAbs + (-s.atX.snd).natAbs +
           ((-s.atX.fst).natAbs + (-s.atX.snd).natAbs) = 0
    change (-s.atX.snd).natAbs = 0 at h1
    change (-s.atX.fst).natAbs = 0 at h2
    rw [h2, h1]
  · cases s with
    | mk atX u1 u2 =>
      cases atX with
      | mk a b =>
        have ha : a = 0 := int_eq_zero_of_neg_natAbs_eq_zero a h2
        have hb : b = 0 := int_eq_zero_of_neg_natAbs_eq_zero b h1
        rw [ha, hb]

/-! ## Section 5: Master Audit & Zero-Axiom Census -/

theorem minusOne_master_audit :
    -- 1. Single oriented witness (`Δ_support = 2`, asymmetric) & refutation of symmetric apartness
    ((¬ LocusEq singleWitness.Glue ⟨(), .adm⟩ ⟨(), .dem⟩) ∧
      HasHit singleWitness ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
      (¬ HasHit singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩)) ∧
    -- 2. `g3` non-transitivity recovered without isolated marker hack, strictly Tier 2
    (IrreflHit g3System ∧ Coherent g3System ∧ ¬ RolePreserving g3System ∧
      HasMiss g3System g3Loc10 g3Loc11 ∧ ¬ HasHit g3System g3Loc10 g3Loc11 ∧
      HasMiss g3System g3Loc11 g3Loc12 ∧ ¬ HasHit g3System g3Loc11 g3Loc12 ∧
      HasHit  g3System g3Loc10 g3Loc12 ∧ ¬ HasMiss g3System g3Loc10 g3Loc12) ∧
    -- 3. `scope_obstruction` natively at Tier 1 + functional decoder impossibility
    (RolePreserving scopeSystem ∧ Coherent scopeSystem ∧
      PrimitiveProjectionObstruction scopeSystem ScopeRep ⟨.s1_scope, .dem⟩ ∧
      ¬ Factors contentOnly scopeOf) ∧
    -- 4. Bipartite full cover without diagonal reuse
    (∀ g : Col2 → Polarity, ∃ r : Row4, ∀ c : Col2, bipartiteTable r c = g c) ∧
    -- 5. Independence of MissingImage and ProjectionObstruction
    ((MissingImage (fun _ _ : Bool => false) (fun _ => true) ∧
      ¬ ProjectionObstruction (fun g : Bool → Bool => g) (fun g => g false)) ∧
     ((∀ g : Bool → Unit, ¬ MissingImage (fun _ _ : Bool => ()) g) ∧
      ProjectionObstruction (fun _ : Bool => ()) (fun b : Bool => b))) ∧
    -- 6. Contextual congruence falsifier (pointwise equality ≠ congruence)
    (ctxDemand .i0 = ctxDemand .i1 ∧
      ctxDemand (ctxStep .i0) ≠ ctxDemand (ctxStep .i1) ∧
      ¬ Factors ctxDemand (fun s => ctxDemand (ctxStep s))) ∧
    -- 7. Equal-support different-sum falsifier (incidence ⊬ coboundary/additivity)
    ((∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
      (omegaExact .i0 ≠ .z0) ∧ IsExactZ3 omegaExact ∧ ¬ IsExactZ3 omegaNonExact) ∧
    -- 8. 3-Patch LGGR (`I = 6`, All-Green) & 2-Edge Coupled Soundness
    ((∀ α : Patch3, patchLocalTally α = 0) ∧ patchGlobalI = 6) ∧
    (∀ s : CoupledSection, coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = (0, 0)) := by
  exact ⟨single_oriented_witness_consistent,
         ⟨g3_irrefl, g3_coherent, g3_not_rolePreserving, g3_not_transitive⟩,
         ⟨scopeSystem_rolePreserving, scopeSystem_coherent,
          scope_primitive_obstruction, scope_not_decodable⟩,
         bipartite_full_cover_without_diagonal_reuse,
         ⟨missing_image_without_projection_obstruction,
          projection_obstruction_without_missing_image⟩,
         pointwise_eq_not_congruence,
         equal_support_separates_exact_and_nonexact,
         ⟨lggr_three_patch_all_green_global_red.2.1,
          lggr_three_patch_all_green_global_red.2.2⟩,
         coupled_two_edge_nontrivial_kernels_sound.2.2⟩

#print axioms rolePreserving_implies_irreflHit
#print axioms single_oriented_witness_consistent
#print axioms symmetric_apartness_refuted_by_single_witness
#print axioms g3_not_transitive
#print axioms scope_primitive_obstruction
#print axioms confrontation_lawvere_missing_image
#print axioms bipartite_full_cover_without_diagonal_reuse
#print axioms bridge_decidable_rep_iff
#print axioms constant_report_induces_projection_obstruction
#print axioms magmoidal_lawvere_fixed_point
#print axioms pointwise_eq_not_congruence
#print axioms equal_support_separates_exact_and_nonexact
#print axioms lggr_three_patch_all_green_global_red
#print axioms coupled_two_edge_nontrivial_kernels_sound
#print axioms minusOne_master_audit

end MinusOne

/-! Constructive synthesis, including exclusive verdicts and the bit-report bridge. -/

namespace MinusOneToTOE

universe u v w z

/-! ============================================================================
    SECTION 0 : `?` (SUB-MINUSONE) — `PreMark`, `EmptyCarrier`, `Mark`
    Reading before named tokens; empty vs. one-token carrier; Yoneda rigidity.
============================================================================ -/

namespace SubMinusOne

/-- `PreMark.Read`: uniform reading over an arbitrary (possibly empty) slot shape `S`,
    prior to naming any token, role, polarity, or gluing. -/
abbrev Read (S : Type) := (X : Type) → (S → X) → X

def Natural {S : Type} (r : Read S) : Prop :=
  ∀ (X Y : Type) (f : X → Y) (a : S → X), r Y (fun i => f (a i)) = f (r X a)

def atSlot {S : Type} (s : S) : Read S := fun _ a => a s

theorem atSlot_natural {S : Type} (s : S) : Natural (atSlot s) :=
  fun _ _ _ _ => rfl

/-- Yoneda representation: any uniform reading already selects a slot of `S`. -/
theorem premark_representation {S : Type} (r : Read S) (h : Natural r)
    (X : Type) (a : S → X) : r X a = a (r S id) :=
  h S X a id

theorem premark_possible (S : Type) : (∃ r : Read S, Natural r) ↔ Nonempty S :=
  ⟨fun ⟨r, _⟩ => ⟨r S id⟩, fun ⟨s⟩ => ⟨atSlot s, atSlot_natural s⟩⟩

theorem no_empty_reader (r : Read Empty) : False :=
  nomatch (r Empty id)

/-- Even on `Bool`, no natural reader is swap-invariant (no anonymous choice). -/
theorem no_anonymous_choice (r : Read Bool) (h : Natural r) :
    r Bool Bool.not ≠ r Bool id := by
  rw [premark_representation r h Bool Bool.not]
  rw [premark_representation r h Bool id]
  cases r Bool id <;> intro heq <;> cases heq

/-- Empty carrier (`Empty`) vs. inhabited one-token mark (`Unit`). -/
abbrev EmptyCarrier : Type := Empty
abbrev Mark : Type := Unit
def markToken : Mark := ()

theorem empty_no_witness (r : EmptyCarrier → EmptyCarrier → Prop) :
    ¬ ∃ a b, r a b :=
  fun ⟨a, _, _⟩ => nomatch a

theorem no_report_in_empty : ¬ ∃ (_ : Mark → EmptyCarrier), True :=
  fun ⟨rep, _⟩ => nomatch (rep markToken)

theorem mark_unique (a b : Mark) : a = b := by
  cases a; cases b; rfl

theorem mark_no_two_cases : ¬ ∃ a b : Mark, a ≠ b :=
  fun ⟨a, b, h⟩ => h (mark_unique a b)

theorem mark_ne_empty : Mark ≠ EmptyCarrier :=
  fun h => nomatch (cast h markToken)

theorem mark_only_read (r : Read Mark) (h : Natural r) (X : Type) (a : Mark → X) :
    r X a = a markToken :=
  Eq.trans (premark_representation r h X a) (congrArg a (mark_unique _ _))

/-- A single-role (subsingleton) carrier cannot support any irreflexive or asymmetric cut. -/
theorem mark_no_irrefl_witness (r : Mark → Mark → Prop) (hi : ∀ x, ¬ r x x) :
    ¬ ∃ a b : Mark, r a b := by
  rintro ⟨a, b, hab⟩
  cases a; cases b
  exact hi () hab

theorem mark_no_asymmetric_witness (r : Mark → Mark → Prop) :
    ¬ ∃ a b : Mark, r a b ∧ ¬ r b a := by
  rintro ⟨a, b, hab, hba⟩
  cases a; cases b
  exact hba hab

end SubMinusOne

/-! ============================================================================
    SECTION 1 : `MinusOne` — PORT-LINKED POLARIZED CONFRONTATION
    Repairs F01 (coherence/exclusive verdicts), F02 (4-part joint minimality),
    F03 (rehousing scope fence), and proves the Confrontation Representation
    & Uniqueness Theorem.
============================================================================ -/

namespace MinusOne

/-- The two irreducible, static, oriented roles of a confrontation token.
    No temporal before/after order is presupposed. -/
inductive Role where
  | adm
  | dem
  deriving DecidableEq, Repr

/-- A port occurrence belongs strictly to a token and carries one of the two roles. -/
structure Port (Tok : Type u) where
  tok  : Tok
  role : Role
  deriving DecidableEq, Repr

def Port.map {T₁ : Type u} {T₂ : Type v} (f : T₁ → T₂) (p : Port T₁) : Port T₂ :=
  ⟨f p.tok, p.role⟩

/-- Exhibited confrontation polarity (`hit` vs `miss`). Unconfronted pairs simply
    have no token (open-world semantics; no negation-by-failure). -/
inductive Polarity where
  | hit
  | miss
  deriving DecidableEq, Repr

def Polarity.flip : Polarity → Polarity
  | .hit  => .miss
  | .miss => .hit

theorem Polarity.flip_fpf (p : Polarity) : p.flip ≠ p := by
  cases p <;> intro h <;> cases h

theorem Polarity.flip_involutive (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Raw MinusOne primitive: exhibited polarized confrontation tokens plus an
    explicitly declared port-gluing relation `Glue`.
    Zero axioms on `Tok`, `verdict`, or `Glue`. -/
structure Confrontation : Type (u + 1) where
  Tok     : Type u
  verdict : Tok → Polarity
  Glue    : Port Tok → Port Tok → Prop

/-- Explicitly priced endpoint recovery (wiring identity): reflexive-symmetric-transitive
    closure of `Glue`. Strictly distinct from observational indistinguishability. -/
inductive LocusEq {T : Type u} (g : Port T → Port T → Prop) :
    Port T → Port T → Prop where
  | refl  (p : Port T) : LocusEq g p p
  | fwd   {p q : Port T} : g p q → LocusEq g p q
  | bwd   {p q : Port T} : g p q → LocusEq g q p
  | trans {p q r : Port T} : LocusEq g p q → LocusEq g q r → LocusEq g p r

theorem LocusEq.symm {T : Type u} {g : Port T → Port T → Prop}
    {p q : Port T} (h : LocusEq g p q) : LocusEq g q p := by
  induction h with
  | refl p => exact .refl p
  | fwd hpq => exact .bwd hpq
  | bwd hpq => exact .fwd hpq
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

theorem locusEq_invariant {T : Type u} {I : Type v}
    (g : Port T → Port T → Prop) (inv : Port T → I)
    (hinv : ∀ p q, g p q → inv p = inv q)
    {p q : Port T} (h : LocusEq g p q) : inv p = inv q := by
  induction h with
  | refl _ => rfl
  | fwd hpq => exact hinv _ _ hpq
  | bwd hpq => exact (hinv _ _ hpq).symm
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

/-! ### 1.1 Structural Admission Tiers & 4-Way Epistemic Audit (F01 Repair) -/

/-- Tier 0: No port gluing at all (isolated tokens). -/
def Unlinked (S : Confrontation.{u}) : Prop :=
  ∀ p q : Port S.Tok, ¬ S.Glue p q

/-- Tier 1: Gluing only links ports of the same role (bipartite separation). -/
def RolePreserving (S : Confrontation.{u}) : Prop :=
  ∀ p q : Port S.Tok, S.Glue p q → p.role = q.role

/-- Tier 2 contract: No `hit` token has its `adm` and `dem` ports glued into one locus. -/
def IrreflHit (S : Confrontation.{u}) : Prop :=
  ∀ t : S.Tok, S.verdict t = .hit → ¬ LocusEq S.Glue ⟨t, .adm⟩ ⟨t, .dem⟩

/-- K1 Outcome-Determinacy contract: Glued port-pairs cannot exhibit opposite verdicts. -/
def Coherent (S : Confrontation.{u}) : Prop :=
  ∀ t₁ t₂ : S.Tok,
    LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ →
    LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩ →
    S.verdict t₁ = S.verdict t₂

theorem unlinked_locusEq_iff {S : Confrontation.{u}} (hu : Unlinked S)
    (p q : Port S.Tok) : LocusEq S.Glue p q ↔ p = q := by
  constructor
  · intro h
    induction h with
    | refl _ => rfl
    | fwd hpq => exact False.elim (hu _ _ hpq)
    | bwd hpq => exact False.elim (hu _ _ hpq)
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
  · intro h; cases h; exact .refl _

theorem rolePreserving_preserves_role {S : Confrontation.{u}} (hrp : RolePreserving S)
    {p q : Port S.Tok} (h : LocusEq S.Glue p q) : p.role = q.role :=
  locusEq_invariant S.Glue (fun x => x.role) hrp h

theorem rolePreserving_implies_irreflHit {S : Confrontation.{u}} (hrp : RolePreserving S) :
    IrreflHit S := by
  intro t _ hEq
  have hr : Role.adm = Role.dem := rolePreserving_preserves_role hrp hEq
  cases hr

def HasHit (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .hit ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

def HasMiss (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .miss ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

/-- F01 Repair: Exclusive verdicts rule out self-contradictory clashing witnesses. -/
def ExclusiveHit  (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  HasHit S a d ∧ ¬ HasMiss S a d

def ExclusiveMiss (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  HasMiss S a d ∧ ¬ HasHit S a d

/-- The four open-world epistemic conditions of a locus pair `(a, d)`. -/
def Unconfronted (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  ¬ HasHit S a d ∧ ¬ HasMiss S a d

def Clash (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  HasHit S a d ∧ HasMiss S a d

theorem coherent_no_clash {S : Confrontation.{u}} (hCoh : Coherent S)
    (a d : Port S.Tok) : ¬ Clash S a d := by
  rintro ⟨⟨t₁, hv₁, ha₁, hd₁⟩, ⟨t₂, hv₂, ha₂, hd₂⟩⟩
  have hveq : S.verdict t₁ = S.verdict t₂ :=
    hCoh t₁ t₂ (.trans ha₁ ha₂.symm) (.trans hd₁ hd₂.symm)
  have hbad : Polarity.hit = Polarity.miss := Eq.trans hv₁.symm (Eq.trans hveq hv₂)
  cases hbad

theorem coherent_hit_is_exclusive {S : Confrontation.{u}} (hCoh : Coherent S)
    {a d : Port S.Tok} (h : HasHit S a d) : ExclusiveHit S a d :=
  ⟨h, fun hm => coherent_no_clash hCoh a d ⟨h, hm⟩⟩

theorem coherent_miss_is_exclusive {S : Confrontation.{u}} (hCoh : Coherent S)
    {a d : Port S.Tok} (h : HasMiss S a d) : ExclusiveMiss S a d :=
  ⟨h, fun hh => coherent_no_clash hCoh a d ⟨hh, h⟩⟩

theorem HasHit.congr {S : Confrontation.{u}} {a₁ a₂ d₁ d₂ : Port S.Tok}
    (ha : LocusEq S.Glue a₁ a₂) (hd : LocusEq S.Glue d₁ d₂)
    (h : HasHit S a₁ d₁) : HasHit S a₂ d₂ := by
  cases h with
  | intro t ht => exact ⟨t, ht.1, .trans ht.2.1 ha, .trans ht.2.2 hd⟩

theorem HasMiss.congr {S : Confrontation.{u}} {a₁ a₂ d₁ d₂ : Port S.Tok}
    (ha : LocusEq S.Glue a₁ a₂) (hd : LocusEq S.Glue d₁ d₂)
    (h : HasMiss S a₁ d₁) : HasMiss S a₂ d₂ := by
  cases h with
  | intro t ht => exact ⟨t, ht.1, .trans ht.2.1 ha, .trans ht.2.2 hd⟩

/-- F01 Explicit Countermodel: Without `ExclusiveHit`/`ExclusiveMiss` or `Coherent`,
    a single clashing locus (`false = hit`, `true = miss`, glued at both ports)
    would spoof raw collision-plus-split with `a₁ = a₂`. -/
def clashingSystem : Confrontation.{0} where
  Tok     := Bool
  verdict := fun b => if b then .miss else .hit
  Glue    := fun p q => p.role = q.role

theorem incoherent_self_clash_spoofs_raw_collision :
    let a : Port Bool := ⟨false, .adm⟩
    let d : Port Bool := ⟨false, .dem⟩
    Clash clashingSystem a d ∧ ¬ Coherent clashingSystem := by
  refine ⟨⟨⟨false, rfl, .refl _, .refl _⟩, ⟨true, rfl, .fwd rfl, .fwd rfl⟩⟩, ?_⟩
  intro hCoh
  have h : clashingSystem.verdict false = clashingSystem.verdict true :=
    hCoh false true (.fwd rfl) (.fwd rfl)
  cases h

def ProfileCollision (S : Confrontation.{u}) (Rep : Port S.Tok → Prop)
    (a₁ a₂ : Port S.Tok) : Prop :=
  ∀ r : Port S.Tok, Rep r →
    (HasHit S a₁ r ↔ HasHit S a₂ r) ∧ (HasMiss S a₁ r ↔ HasMiss S a₂ r)

/-- Repaired Primitive Projection Obstruction (F01 closed): requires EXCLUSIVE verdicts
    (`ExclusiveHit` vs `ExclusiveMiss`), preventing any clashing locus from spoofing
    a separation. -/
def PrimitiveProjectionObstruction (S : Confrontation.{u})
    (Rep : Port S.Tok → Prop) (q : Port S.Tok) : Prop :=
  ∃ a₁ a₂ : Port S.Tok,
    ProfileCollision S Rep a₁ a₂ ∧ ExclusiveHit S a₁ q ∧ ExclusiveMiss S a₂ q

/-- F01 Soundness Guarantee: Any repaired `PrimitiveProjectionObstruction` unconditionally
    forces the two colliding admitted loci to be wiring-distinct (`¬ LocusEq a₁ a₂`). -/
theorem primitive_obstruction_forces_distinct_loci {S : Confrontation.{u}}
    {Rep : Port S.Tok → Prop} {q : Port S.Tok}
    (h : PrimitiveProjectionObstruction S Rep q) :
    ∃ a₁ a₂ : Port S.Tok, ¬ LocusEq S.Glue a₁ a₂ := by
  rcases h with ⟨a₁, a₂, _, ⟨hHit, _⟩, ⟨_, hNoHit⟩⟩
  exact ⟨a₁, a₂, fun hEq => hNoHit (HasHit.congr hEq (.refl q) hHit)⟩

theorem irreflHit_forbids_self_hit {S : Confrontation.{u}} (hirr : IrreflHit S)
    (a : Port S.Tok) : ¬ HasHit S a a := by
  rintro ⟨t, hv, ha, hd⟩
  exact hirr t hv (.trans ha hd.symm)

/-! ### 1.2 Joint Minimality Ablation Theorems (F02 Resolved) -/

/-- Ablation 1 (Drop `Tok`): an empty token carrier supports no confrontation and no
    `PreMark` natural reader. -/
theorem ablation_no_tok (S : Confrontation.{0}) (hEmpty : S.Tok = Empty) :
    (¬ ∃ a d : Port S.Tok, HasHit S a d ∨ HasMiss S a d) ∧
    (SubMinusOne.Read S.Tok → False) := by
  cases S with
  | mk T v g =>
    cases hEmpty
    refine ⟨?_, SubMinusOne.no_empty_reader⟩
    rintro ⟨a, _, _⟩
    exact nomatch a.tok

/-- Ablation 2 (Drop `Role` to a single role `Unit`): a one-role confrontation admits
    neither irreflexive separation nor oriented asymmetry. -/
theorem ablation_single_role (r : SubMinusOne.Mark → SubMinusOne.Mark → Prop) :
    ((∀ x, ¬ r x x) → ¬ ∃ a b, r a b) ∧ ¬ ∃ a b, r a b ∧ ¬ r b a :=
  ⟨SubMinusOne.mark_no_irrefl_witness r, SubMinusOne.mark_no_asymmetric_witness r⟩

/-- Ablation 3 (Drop `Polarity` to a single trivial verdict `Unit`): every self-paired
    table over `Unit` represents every function `A → Unit` (no Lawvere diagonal possible),
    and no split between `hit` and `miss` can exist. -/
theorem ablation_no_polarity {A : Type} (E : A → A → Unit) (a₀ : A) :
    (∀ g : A → Unit, ∃ a : A, ∀ x : A, E a x = g x) ∧
    (¬ ∃ t : Unit → Unit, ∀ y : Unit, t y ≠ y) := by
  refine ⟨fun g => ⟨a₀, fun x => by cases E a₀ x; cases g x; rfl⟩, ?_⟩
  rintro ⟨t, ht⟩
  have h : t () = () := by cases t (); rfl
  exact ht () h

/-- Ablation 4 (Drop `Glue`, i.e. `Unlinked`): no two distinct ports share a locus,
    so no `PrimitiveProjectionObstruction` can share a demanded port `q` across two
    distinct tokens. -/
theorem ablation_no_glue {S : Confrontation.{u}} (hu : Unlinked S) :
    (∀ t₁ t₂ : S.Tok, ∀ r₁ r₂ : Role,
      LocusEq S.Glue ⟨t₁, r₁⟩ ⟨t₂, r₂⟩ → t₁ = t₂ ∧ r₁ = r₂) ∧
    (∀ (Rep : Port S.Tok → Prop) (q : Port S.Tok),
      ¬ PrimitiveProjectionObstruction S Rep q) := by
  refine ⟨fun t₁ t₂ r₁ r₂ h => by
    have he := (unlinked_locusEq_iff hu _ _).mp h
    cases he; exact ⟨rfl, rfl⟩, ?_⟩
  intro Rep q ⟨a₁, a₂, _, ⟨⟨t₁, hv₁, _, hd₁⟩, _⟩, ⟨⟨t₂, hv₂, _, hd₂⟩, _⟩⟩
  have he₁ := (unlinked_locusEq_iff hu _ _).mp hd₁
  have he₂ := (unlinked_locusEq_iff hu _ _).mp hd₂
  have ht : t₁ = t₂ := congrArg Port.tok (Eq.trans he₁ he₂.symm)
  cases ht
  have hbad : Polarity.hit = Polarity.miss := Eq.trans hv₁.symm hv₂
  cases hbad

/-! ### 1.3 Metalanguage Rehousing Invariance (F03 Scope Fence) -/

/-- A token bijection preserving verdicts and gluing closure.
    Formalizes F03: while `Tok : Type u` lives in the host metalanguage, every
    MinusOne invariant is completely independent of the token housing. -/
structure ConfrontationIso (S₁ S₂ : Confrontation.{u}) where
  toTok    : S₁.Tok → S₂.Tok
  invTok   : S₂.Tok → S₁.Tok
  leftInv  : ∀ t, invTok (toTok t) = t
  rightInv : ∀ t, toTok (invTok t) = t
  verdict  : ∀ t, S₂.verdict (toTok t) = S₁.verdict t
  glue_iff : ∀ p q : Port S₁.Tok,
    LocusEq S₁.Glue p q ↔
    LocusEq S₂.Glue (Port.map toTok p) (Port.map toTok q)

theorem iso_preserves_hasHit {S₁ S₂ : Confrontation.{u}} (e : ConfrontationIso S₁ S₂)
    (a d : Port S₁.Tok) :
    HasHit S₁ a d ↔ HasHit S₂ (Port.map e.toTok a) (Port.map e.toTok d) := by
  constructor
  · rintro ⟨t, hv, ha, hd⟩
    refine ⟨e.toTok t, Eq.trans (e.verdict t) hv, ?_, ?_⟩
    · exact (e.glue_iff ⟨t, .adm⟩ a).mp ha
    · exact (e.glue_iff ⟨t, .dem⟩ d).mp hd
  · rintro ⟨t₂, hv, ha, hd⟩
    refine ⟨e.invTok t₂, ?_, ?_, ?_⟩
    · have h1 := e.verdict (e.invTok t₂)
      rw [e.rightInv t₂] at h1
      exact Eq.trans h1.symm hv
    · apply (e.glue_iff ⟨e.invTok t₂, .adm⟩ a).mpr
      change LocusEq S₂.Glue ⟨e.toTok (e.invTok t₂), .adm⟩ (Port.map e.toTok a)
      rw [e.rightInv t₂]
      exact ha
    · apply (e.glue_iff ⟨e.invTok t₂, .dem⟩ d).mpr
      change LocusEq S₂.Glue ⟨e.toTok (e.invTok t₂), .dem⟩ (Port.map e.toTok d)
      rw [e.rightInv t₂]
      exact hd

theorem iso_preserves_hasMiss {S₁ S₂ : Confrontation.{u}} (e : ConfrontationIso S₁ S₂)
    (a d : Port S₁.Tok) :
    HasMiss S₁ a d ↔ HasMiss S₂ (Port.map e.toTok a) (Port.map e.toTok d) := by
  constructor
  · rintro ⟨t, hv, ha, hd⟩
    refine ⟨e.toTok t, Eq.trans (e.verdict t) hv, ?_, ?_⟩
    · exact (e.glue_iff ⟨t, .adm⟩ a).mp ha
    · exact (e.glue_iff ⟨t, .dem⟩ d).mp hd
  · rintro ⟨t₂, hv, ha, hd⟩
    refine ⟨e.invTok t₂, ?_, ?_, ?_⟩
    · have h1 := e.verdict (e.invTok t₂)
      rw [e.rightInv t₂] at h1
      exact Eq.trans h1.symm hv
    · apply (e.glue_iff ⟨e.invTok t₂, .adm⟩ a).mpr
      change LocusEq S₂.Glue ⟨e.toTok (e.invTok t₂), .adm⟩ (Port.map e.toTok a)
      rw [e.rightInv t₂]
      exact ha
    · apply (e.glue_iff ⟨e.invTok t₂, .dem⟩ d).mpr
      change LocusEq S₂.Glue ⟨e.toTok (e.invTok t₂), .dem⟩ (Port.map e.toTok d)
      rw [e.rightInv t₂]
      exact hd

/-! ### 1.4 Confrontation Representation & Uniqueness Theorem (§7 Milestone) -/

/-- A partially specified binary incidence system: every pair `(u, v)` is either
    exhibited `hit`, exhibited `miss`, or unconfronted (`none`). -/
structure PartialIncidence (V : Type u) where
  obs : V → V → Option Polarity

/-- Supported: no isolated loci (every `v : V` participates in at least one exhibition). -/
def PartialIncidence.Supported {V : Type u} (P : PartialIncidence V) : Prop :=
  ∀ v : V, ∃ w : V, (∃ p, P.obs v w = some p) ∨ (∃ p, P.obs w v = some p)

/-- Non-redundant canonical token type for a partial incidence system `P`. -/
structure CanonTok {V : Type u} (P : PartialIncidence V) where
  src   : V
  tgt   : V
  pol   : Polarity
  valid : P.obs src tgt = some pol

theorem canonTok_ext {V : Type u} {P : PartialIncidence V} {t₁ t₂ : CanonTok P}
    (hs : t₁.src = t₂.src) (ht : t₁.tgt = t₂.tgt) : t₁ = t₂ := by
  cases t₁ with
  | mk s₁ g₁ p₁ v₁ =>
    cases t₂ with
    | mk s₂ g₂ p₂ v₂ =>
      cases hs
      cases ht
      have hp : p₁ = p₂ := Option.some.inj (Eq.trans v₁.symm v₂)
      cases hp
      rfl

def canonEndpoint {V : Type u} {P : PartialIncidence V} : Port (CanonTok P) → V
  | ⟨t, .adm⟩ => t.src
  | ⟨t, .dem⟩ => t.tgt

def canonicalConfrontation {V : Type u} (P : PartialIncidence V) : Confrontation.{u} where
  Tok     := CanonTok P
  verdict := fun t => t.pol
  Glue    := fun p q => canonEndpoint p = canonEndpoint q

theorem canonical_locusEq_iff {V : Type u} (P : PartialIncidence V)
    (p q : Port (CanonTok P)) :
    LocusEq (canonicalConfrontation P).Glue p q ↔ canonEndpoint p = canonEndpoint q :=
  ⟨locusEq_invariant _ canonEndpoint (fun _ _ h => h), fun h => .fwd h⟩

theorem canonical_coherent {V : Type u} (P : PartialIncidence V) :
    Coherent (canonicalConfrontation P) := by
  intro t₁ t₂ ha hd
  have hs : t₁.src = t₂.src := (canonical_locusEq_iff P _ _).mp ha
  have ht : t₁.tgt = t₂.tgt := (canonical_locusEq_iff P _ _).mp hd
  have heq : t₁ = t₂ := canonTok_ext hs ht
  rw [heq]

/-- Confrontation Representation Theorem (Existence & Adequacy):
    Every partially specified binary incidence system `P` is faithfully represented
    by `canonicalConfrontation P`, and every non-isolated locus is recovered as a port. -/
theorem canonical_sound_and_complete {V : Type u} (P : PartialIncidence V)
    (a d : Port (CanonTok P)) :
    (HasHit  (canonicalConfrontation P) a d ↔ P.obs (canonEndpoint a) (canonEndpoint d) = some .hit) ∧
    (HasMiss (canonicalConfrontation P) a d ↔ P.obs (canonEndpoint a) (canonEndpoint d) = some .miss) := by
  constructor
  · constructor
    · rintro ⟨t, hv, ha, hd⟩
      have hs : t.src = canonEndpoint a := (canonical_locusEq_iff P _ _).mp ha
      have ht : t.tgt = canonEndpoint d := (canonical_locusEq_iff P _ _).mp hd
      exact hs ▸ ht ▸ (t.valid.trans (congrArg some hv))
    · intro h
      refine ⟨⟨canonEndpoint a, canonEndpoint d, .hit, h⟩, rfl, .fwd rfl, .fwd rfl⟩
  · constructor
    · rintro ⟨t, hv, ha, hd⟩
      have hs : t.src = canonEndpoint a := (canonical_locusEq_iff P _ _).mp ha
      have ht : t.tgt = canonEndpoint d := (canonical_locusEq_iff P _ _).mp hd
      exact hs ▸ ht ▸ (t.valid.trans (congrArg some hv))
    · intro h
      refine ⟨⟨canonEndpoint a, canonEndpoint d, .miss, h⟩, rfl, .fwd rfl, .fwd rfl⟩

theorem canonical_covers_supported {V : Type u} {P : PartialIncidence V}
    (hSup : P.Supported) (v : V) :
    ∃ p : Port (CanonTok P), canonEndpoint p = v := by
  rcases hSup v with ⟨w, ⟨p, hp⟩ | ⟨p, hp⟩⟩
  · exact ⟨⟨⟨v, w, p, hp⟩, .adm⟩, rfl⟩
  · exact ⟨⟨⟨w, v, p, hp⟩, .dem⟩, rfl⟩

/-- A reduced (non-redundant) confrontation presentation of `P`. -/
structure ReducedPresentation {V : Type u} (P : PartialIncidence V) where
  sys         : Confrontation.{u}
  loc         : Port sys.Tok → V
  glue_iff    : ∀ p q : Port sys.Tok, LocusEq sys.Glue p q ↔ loc p = loc q
  sound       : ∀ t : sys.Tok, P.obs (loc ⟨t, .adm⟩) (loc ⟨t, .dem⟩) = some (sys.verdict t)
  realize     : ∀ (u v : V) (p : Polarity), P.obs u v = some p → sys.Tok
  realize_adm : ∀ u v p h, loc ⟨realize u v p h, .adm⟩ = u
  realize_dem : ∀ u v p h, loc ⟨realize u v p h, .dem⟩ = v
  no_dup      : ∀ t₁ t₂ : sys.Tok,
                  loc ⟨t₁, .adm⟩ = loc ⟨t₂, .adm⟩ →
                  loc ⟨t₁, .dem⟩ = loc ⟨t₂, .dem⟩ →
                  t₁ = t₂

def canonicalPresentation {V : Type u} (P : PartialIncidence V) : ReducedPresentation P where
  sys         := canonicalConfrontation P
  loc         := canonEndpoint
  glue_iff    := canonical_locusEq_iff P
  sound       := fun t => t.valid
  realize     := fun u v p h => ⟨u, v, p, h⟩
  realize_adm := fun _ _ _ _ => rfl
  realize_dem := fun _ _ _ _ => rfl
  no_dup      := fun _ _ hs ht => canonTok_ext hs ht

/-- Confrontation Representation Theorem (Canonical Uniqueness):
    Any two reduced presentations of the same partial incidence system `P` are
    canonically isomorphic (`ConfrontationIso`), constructively with zero axioms. -/
def confrontation_representation_unique {V : Type u} {P : PartialIncidence V}
    (R₁ R₂ : ReducedPresentation P) : ConfrontationIso R₁.sys R₂.sys where
  toTok t₁ := R₂.realize (R₁.loc ⟨t₁, .adm⟩) (R₁.loc ⟨t₁, .dem⟩) (R₁.sys.verdict t₁) (R₁.sound t₁)
  invTok t₂ := R₁.realize (R₂.loc ⟨t₂, .adm⟩) (R₂.loc ⟨t₂, .dem⟩) (R₂.sys.verdict t₂) (R₂.sound t₂)
  leftInv t₁ := by
    apply R₁.no_dup
    · exact Eq.trans (R₁.realize_adm _ _ _ _) (R₂.realize_adm _ _ _ _)
    · exact Eq.trans (R₁.realize_dem _ _ _ _) (R₂.realize_dem _ _ _ _)
  rightInv t₂ := by
    apply R₂.no_dup
    · exact Eq.trans (R₂.realize_adm _ _ _ _) (R₁.realize_adm _ _ _ _)
    · exact Eq.trans (R₂.realize_dem _ _ _ _) (R₁.realize_dem _ _ _ _)
  verdict t₁ := by
    let t₂ := R₂.realize (R₁.loc ⟨t₁, .adm⟩) (R₁.loc ⟨t₁, .dem⟩) (R₁.sys.verdict t₁) (R₁.sound t₁)
    have h2 : P.obs (R₂.loc ⟨t₂, .adm⟩) (R₂.loc ⟨t₂, .dem⟩) = some (R₂.sys.verdict t₂) :=
      R₂.sound t₂
    rw [R₂.realize_adm, R₂.realize_dem] at h2
    exact Option.some.inj (Eq.trans h2.symm (R₁.sound t₁))
  glue_iff p q := by
    have hloc : ∀ x : Port R₁.sys.Tok,
        R₂.loc (Port.map (fun t₁ => R₂.realize (R₁.loc ⟨t₁, .adm⟩) (R₁.loc ⟨t₁, .dem⟩)
          (R₁.sys.verdict t₁) (R₁.sound t₁)) x) = R₁.loc x := by
      intro x
      cases x with
      | mk t role =>
        cases role
        · exact R₂.realize_adm _ _ _ _
        · exact R₂.realize_dem _ _ _ _
    constructor
    · intro h
      have h1 : R₁.loc p = R₁.loc q := (R₁.glue_iff p q).mp h
      exact (R₂.glue_iff _ _).mpr (Eq.trans (hloc p) (Eq.trans h1 (hloc q).symm))
    · intro h
      have h1 := (R₂.glue_iff _ _).mp h
      exact (R₁.glue_iff p q).mpr (Eq.trans (hloc p).symm (Eq.trans h1 (hloc q)))

/-- Why reduction is required for uniqueness: duplicating a single token with identical
    glued ports preserves `HasHit`, `HasMiss`, and `Coherent` while changing token count. -/
def singleWitness : Confrontation.{0} where
  Tok     := Unit
  verdict := fun _ => .hit
  Glue    := fun _ _ => False

def duplicatedWitness : Confrontation.{0} where
  Tok     := Bool
  verdict := fun _ => .hit
  Glue    := fun p q => p.role = q.role

theorem redundant_token_invisible :
    Coherent singleWitness ∧ Coherent duplicatedWitness ∧
    HasHit singleWitness ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
    HasHit duplicatedWitness ⟨false, .adm⟩ ⟨false, .dem⟩ ∧
    LocusEq duplicatedWitness.Glue ⟨false, .adm⟩ ⟨true, .adm⟩ ∧
    (∀ f : Bool → Unit, f false = f true) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
   ⟨(), rfl, .refl _, .refl _⟩, ⟨false, rfl, .refl _, .refl _⟩,
   .fwd rfl, fun f => by cases f false; cases f true; rfl⟩

/-! ### 1.5 Native MinusOne Testbed Witnesses & Tier Separation -/

theorem singleWitness_unlinked : Unlinked singleWitness := fun _ _ h => h
theorem singleWitness_rolePreserving : RolePreserving singleWitness :=
  fun _ _ h => False.elim h
theorem singleWitness_irrefl : IrreflHit singleWitness :=
  rolePreserving_implies_irreflHit singleWitness_rolePreserving

theorem single_oriented_witness_consistent :
    (¬ LocusEq singleWitness.Glue ⟨(), .adm⟩ ⟨(), .dem⟩) ∧
    HasHit singleWitness ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
    (¬ HasHit singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩) := by
  refine ⟨singleWitness_irrefl () rfl, ⟨(), rfl, .refl _, .refl _⟩, ?_⟩
  rintro ⟨t, _, ha, _⟩
  have hEq : Port.mk t .adm = Port.mk () .dem :=
    (unlinked_locusEq_iff singleWitness_unlinked _ _).mp ha
  cases hEq

theorem symmetric_apartness_refuted_by_single_witness :
    ¬ ∃ Sym : Port Unit → Port Unit → Prop,
      (∀ p q, Sym p q → Sym q p) ∧
      (∀ p q, Sym p q ↔ HasHit singleWitness p q) := by
  rintro ⟨Sym, hSym, hIff⟩
  exact single_oriented_witness_consistent.2.2
    ((hIff _ _).mp (hSym _ _ ((hIff _ _).mpr single_oriented_witness_consistent.2.1)))

inductive Idx3 where | i0 | i1 | i2 deriving DecidableEq, Repr
inductive G3Tok where | t01 | t12 | t02 deriving DecidableEq, Repr

def g3Verdict : G3Tok → Polarity
  | .t01 => .miss
  | .t12 => .miss
  | .t02 => .hit

inductive G3Glue : Port G3Tok → Port G3Tok → Prop where
  | share10 : G3Glue ⟨.t01, .adm⟩ ⟨.t02, .adm⟩
  | share11 : G3Glue ⟨.t01, .dem⟩ ⟨.t12, .adm⟩
  | share12 : G3Glue ⟨.t12, .dem⟩ ⟨.t02, .dem⟩

def g3System : Confrontation.{0} where
  Tok     := G3Tok
  verdict := g3Verdict
  Glue    := G3Glue

def g3Locus : Port G3Tok → Idx3
  | ⟨.t01, .adm⟩ => .i0 | ⟨.t01, .dem⟩ => .i1
  | ⟨.t12, .adm⟩ => .i1 | ⟨.t12, .dem⟩ => .i2
  | ⟨.t02, .adm⟩ => .i0 | ⟨.t02, .dem⟩ => .i2

theorem g3Glue_respects_locus (p q : Port G3Tok) (h : G3Glue p q) :
    g3Locus p = g3Locus q := by cases h <;> rfl

theorem g3_irrefl : IrreflHit g3System := by
  intro t hv hEq
  have hi := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus hEq
  cases t <;> cases hv <;> cases hi

theorem g3_coherent : Coherent g3System := by
  intro t₁ t₂ ha hd
  have ha' := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus ha
  have hd' := locusEq_invariant G3Glue g3Locus g3Glue_respects_locus hd
  cases t₁ <;> cases t₂ <;> first | rfl | (cases ha'; done) | (cases hd'; done)

theorem g3_not_rolePreserving : ¬ RolePreserving g3System := by
  intro hrp
  have hr : Role.dem = Role.adm := hrp _ _ .share11
  cases hr

def g3Loc10 : Port G3Tok := ⟨.t01, .adm⟩
def g3Loc11 : Port G3Tok := ⟨.t01, .dem⟩
def g3Loc12 : Port G3Tok := ⟨.t12, .dem⟩

theorem g3_not_transitive :
    ExclusiveMiss g3System g3Loc10 g3Loc11 ∧
    ExclusiveMiss g3System g3Loc11 g3Loc12 ∧
    ExclusiveHit  g3System g3Loc10 g3Loc12 :=
  ⟨coherent_miss_is_exclusive g3_coherent ⟨.t01, rfl, .refl _, .refl _⟩,
   coherent_miss_is_exclusive g3_coherent ⟨.t12, rfl, .bwd .share11, .refl _⟩,
   coherent_hit_is_exclusive  g3_coherent ⟨.t02, rfl, .bwd .share10, .bwd .share12⟩⟩

/-! ### 1.6 Native MinusOne Lawvere Theorem (Tier 3: Explicit Self-Pairing Cost) -/

structure SelfPairing (S : Confrontation.{u}) (Rows : Port S.Tok → Prop) where
  diagTok : (a : Port S.Tok) → Rows a → S.Tok
  adm_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .adm⟩ a
  dem_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .dem⟩ a

def diagSpec {S : Confrontation.{u}} {Rows : Port S.Tok → Prop}
    (P : SelfPairing S Rows) (a : Port S.Tok) (ha : Rows a) : Polarity :=
  (S.verdict (P.diagTok a ha)).flip

theorem confrontation_lawvere_missing_image
    (S : Confrontation.{u}) (hCoh : Coherent S)
    (Rows : Port S.Tok → Prop) (P : SelfPairing S Rows) :
    ¬ ∃ a : Port S.Tok, ∃ _ha : Rows a,
      ∀ c : Port S.Tok, ∀ hc : Rows c,
        (diagSpec P c hc = .hit  → HasHit  S a c) ∧
        (diagSpec P c hc = .miss → HasMiss S a c) := by
  rintro ⟨a, ha, hrep⟩
  have hdiag := hrep a ha
  cases hv : S.verdict (P.diagTok a ha) with
  | hit =>
    have hspec : diagSpec P a ha = .miss := by unfold diagSpec; rw [hv]; rfl
    rcases hdiag.2 hspec with ⟨t, htm, hadm, hdem⟩
    have hveq := hCoh t (P.diagTok a ha) (.trans hadm (P.adm_eq a ha).symm)
      (.trans hdem (P.dem_eq a ha).symm)
    have hbad : Polarity.miss = Polarity.hit := Eq.trans htm.symm (Eq.trans hveq hv)
    cases hbad
  | miss =>
    have hspec : diagSpec P a ha = .hit := by unfold diagSpec; rw [hv]; rfl
    rcases hdiag.1 hspec with ⟨t, hth, hadm, hdem⟩
    have hveq := hCoh t (P.diagTok a ha) (.trans hadm (P.adm_eq a ha).symm)
      (.trans hdem (P.dem_eq a ha).symm)
    have hbad : Polarity.hit = Polarity.miss := Eq.trans hth.symm (Eq.trans hveq hv)
    cases hbad

end MinusOne

/-! ============================================================================
    SECTION 2 : `MinusOne → One` — EXACT FUNCTORIAL BRIDGE, `AlephCore.Kernel` (IR-1),
    AUTHORIZATION INCOMPLETENESS, & LAWVERE / PROJECTION SEPARATION
============================================================================ -/

namespace AlephCore

open _root_.Historical.MinusOneToTOE.MinusOne

/-- Functional `AlephCore.Kernel` obstruction: equal report, unequal demand. -/
def KernelO {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

def Factors {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) : Prop :=
  ∃ d : R → Q, ∀ x : X, d (pi x) = need x

def FiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) : Prop :=
  ∀ a b : X, pi a = pi b → need a = need b

def Joint {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) : X → R × Q :=
  fun x => (pi x, need x)

theorem O_blocks_factors {X : Type u} {R : Type v} {Q : Type w}
    {pi : X → R} {need : X → Q} {a b : X}
    (h : KernelO pi need a b) : ¬ Factors pi need := by
  rintro ⟨d, hd⟩
  exact h.2 (Eq.trans (hd a).symm (Eq.trans (congrArg d h.1) (hd b)))

theorem postprocess_preserves_O {X : Type u} {R : Type v} {Q : Type w} {T : Type z}
    {pi : X → R} {need : X → Q} {a b : X}
    (h : KernelO pi need a b) (g : R → T) :
    KernelO (fun x => g (pi x)) need a b :=
  ⟨congrArg g h.1, h.2⟩

theorem joint_adequate {X : Type u} {R : Type v} {Q : Type w}
    (pi : X → R) (need : X → Q) :
    Factors (Joint pi need) pi ∧ Factors (Joint pi need) need :=
  ⟨⟨Prod.fst, fun _ => rfl⟩, ⟨Prod.snd, fun _ => rfl⟩⟩

theorem joint_least {X : Type u} {R : Type v} {Q : Type w} {T : Type z}
    (pi : X → R) (need : X → Q) (refined : X → T)
    (hp : FiberConstant refined pi) (hd : FiberConstant refined need) :
    FiberConstant refined (Joint pi need) :=
  fun a b h => Prod.ext (hp a b h) (hd a b h)

/-! ### 2.1 Exact Functorial Bridge: `MinusOne ↔ AlephCore.Kernel` -/

inductive BitGlue (X : Type u) : Port (X × Bool) → Port (X × Bool) → Prop where
  | sameState (x : X)   : BitGlue X ⟨(x, false), .adm⟩ ⟨(x, true), .adm⟩
  | sameRep   (x y : X) : BitGlue X ⟨(x, false), .dem⟩ ⟨(y, false), .dem⟩
  | sameDem   (x y : X) : BitGlue X ⟨(x, true), .dem⟩  ⟨(y, true), .dem⟩

def bitConfrontation {X : Type u} (π q : X → Bool) : Confrontation.{u} where
  Tok     := X × Bool
  verdict := fun t => if (if t.2 then q t.1 else π t.1) then .hit else .miss
  Glue    := BitGlue X

def bitLocus {X : Type u} : Port (X × Bool) → Sum X Bool
  | ⟨(x, _), .adm⟩ => .inl x
  | ⟨(_, b), .dem⟩ => .inr b

def BitRep {X : Type u} (p : Port (X × Bool)) : Prop :=
  p.role = .dem ∧ p.tok.2 = false

def BitDem {X : Type u} (p : Port (X × Bool)) : Prop :=
  p.role = .dem ∧ p.tok.2 = true

theorem bitConfrontation_rolePreserving {X : Type u} (π q : X → Bool) :
    RolePreserving (bitConfrontation π q) := by
  intro p r h; cases h <;> rfl

theorem bitGlue_respects_locus {X : Type u} (p r : Port (X × Bool)) (h : BitGlue X p r) :
    bitLocus p = bitLocus r := by
  cases h <;> rfl

theorem bitLocus_eq_iff_locusEq {X : Type u} (p r : Port (X × Bool)) :
    LocusEq (BitGlue X) p r ↔ bitLocus p = bitLocus r := by
  constructor
  · exact locusEq_invariant (BitGlue X) bitLocus bitGlue_respects_locus
  · intro h
    cases p with
    | mk t₁ role₁ =>
      cases t₁ with
      | mk x₁ b₁ =>
        cases r with
        | mk t₂ role₂ =>
          cases t₂ with
          | mk x₂ b₂ =>
            cases role₁ <;> cases role₂
            · have hx : x₁ = x₂ := Sum.inl.inj h
              cases hx
              cases b₁ <;> cases b₂
              · exact .refl _
              · exact .fwd (.sameState x₁)
              · exact .bwd (.sameState x₁)
              · exact .refl _
            · cases h
            · cases h
            · have hb : b₁ = b₂ := Sum.inr.inj h
              cases hb
              cases b₁
              · exact .fwd (.sameRep x₁ x₂)
              · exact .fwd (.sameDem x₁ x₂)

theorem bitConfrontation_coherent {X : Type u} (π q : X → Bool) :
    Coherent (bitConfrontation π q) := by
  intro t₁ t₂ ha hd
  cases t₁ with
  | mk x₁ b₁ =>
    cases t₂ with
    | mk x₂ b₂ =>
      have hx : x₁ = x₂ := Sum.inl.inj ((bitLocus_eq_iff_locusEq _ _).mp ha)
      have hb : b₁ = b₂ := Sum.inr.inj ((bitLocus_eq_iff_locusEq _ _).mp hd)
      cases hx; cases hb; rfl

private theorem bit_hasHit_rep {X : Type u} (π q : X → Bool) (x y : X) (b : Bool) :
    HasHit (bitConfrontation π q) ⟨(x, b), .adm⟩ ⟨(y, false), .dem⟩ ↔ π x = true := by
  constructor
  · rintro ⟨⟨x', b'⟩, hv, ha, hd⟩
    have hx : x' = x := Sum.inl.inj ((bitLocus_eq_iff_locusEq _ _).mp ha)
    have hb : b' = false := Sum.inr.inj ((bitLocus_eq_iff_locusEq _ _).mp hd)
    cases hx; cases hb
    cases hpi : π x with
    | true => rfl
    | false =>
      change (if (if false then q x else π x) then Polarity.hit else Polarity.miss) = .hit at hv
      rw [hpi] at hv
      cases hv
  · intro hpi
    refine ⟨(x, false), ?_, (bitLocus_eq_iff_locusEq _ _).mpr rfl,
            (bitLocus_eq_iff_locusEq _ _).mpr rfl⟩
    change (if (if false then q x else π x) then Polarity.hit else Polarity.miss) = .hit
    rw [hpi]; rfl

private theorem bit_hasMiss_rep {X : Type u} (π q : X → Bool) (x y : X) (b : Bool) :
    HasMiss (bitConfrontation π q) ⟨(x, b), .adm⟩ ⟨(y, false), .dem⟩ ↔ π x = false := by
  constructor
  · rintro ⟨⟨x', b'⟩, hv, ha, hd⟩
    have hx : x' = x := Sum.inl.inj ((bitLocus_eq_iff_locusEq _ _).mp ha)
    have hb : b' = false := Sum.inr.inj ((bitLocus_eq_iff_locusEq _ _).mp hd)
    cases hx; cases hb
    cases hpi : π x with
    | false => rfl
    | true =>
      change (if (if false then q x else π x) then Polarity.hit else Polarity.miss) = .miss at hv
      rw [hpi] at hv
      cases hv
  · intro hpi
    refine ⟨(x, false), ?_, (bitLocus_eq_iff_locusEq _ _).mpr rfl,
            (bitLocus_eq_iff_locusEq _ _).mpr rfl⟩
    change (if (if false then q x else π x) then Polarity.hit else Polarity.miss) = .miss
    rw [hpi]; rfl

private theorem bit_hasHit_dem {X : Type u} (π q : X → Bool) (x y : X) (b : Bool) :
    HasHit (bitConfrontation π q) ⟨(x, b), .adm⟩ ⟨(y, true), .dem⟩ ↔ q x = true := by
  constructor
  · rintro ⟨⟨x', b'⟩, hv, ha, hd⟩
    have hx : x' = x := Sum.inl.inj ((bitLocus_eq_iff_locusEq _ _).mp ha)
    have hb : b' = true := Sum.inr.inj ((bitLocus_eq_iff_locusEq _ _).mp hd)
    cases hx; cases hb
    cases hq : q x with
    | true => rfl
    | false =>
      change (if (if true then q x else π x) then Polarity.hit else Polarity.miss) = .hit at hv
      rw [hq] at hv
      cases hv
  · intro hq
    refine ⟨(x, true), ?_, (bitLocus_eq_iff_locusEq _ _).mpr rfl,
            (bitLocus_eq_iff_locusEq _ _).mpr rfl⟩
    change (if (if true then q x else π x) then Polarity.hit else Polarity.miss) = .hit
    rw [hq]; rfl

private theorem bit_hasMiss_dem {X : Type u} (π q : X → Bool) (x y : X) (b : Bool) :
    HasMiss (bitConfrontation π q) ⟨(x, b), .adm⟩ ⟨(y, true), .dem⟩ ↔ q x = false := by
  constructor
  · rintro ⟨⟨x', b'⟩, hv, ha, hd⟩
    have hx : x' = x := Sum.inl.inj ((bitLocus_eq_iff_locusEq _ _).mp ha)
    have hb : b' = true := Sum.inr.inj ((bitLocus_eq_iff_locusEq _ _).mp hd)
    cases hx; cases hb
    cases hq : q x with
    | false => rfl
    | true =>
      change (if (if true then q x else π x) then Polarity.hit else Polarity.miss) = .miss at hv
      rw [hq] at hv
      cases hv
  · intro hq
    refine ⟨(x, true), ?_, (bitLocus_eq_iff_locusEq _ _).mpr rfl,
            (bitLocus_eq_iff_locusEq _ _).mpr rfl⟩
    change (if (if true then q x else π x) then Polarity.hit else Polarity.miss) = .miss
    rw [hq]; rfl

/-- Exact Functorial Bridge (`MinusOne ↔ AlephCore.Kernel`):
    For EVERY carrier `X` (including `Empty`), a `PrimitiveProjectionObstruction` in
    the Tier-1 coherent confrontation `bitConfrontation π q` exists IF AND ONLY IF
    a `AlephCore.Kernel.KernelO` witness exists! Zero axioms (zero `propext`). -/
theorem bitConfrontation_obstruction_iff_kernelO {X : Type u} (π q : X → Bool) :
    (∃ qp : Port (X × Bool), BitDem qp ∧
      PrimitiveProjectionObstruction (bitConfrontation π q) BitRep qp) ↔
    ∃ a b : X, KernelO π q a b := by
  constructor
  · rintro ⟨qp, ⟨hqrole, hqtag⟩, a₁, a₂, hColl, ⟨⟨t₁, hv₁, ha₁, hd₁⟩, _⟩, ⟨⟨t₂, hv₂, ha₂, hd₂⟩, _⟩⟩
    cases qp with
    | mk qt qrole =>
      cases qt with
      | mk qx qb =>
        cases hqrole
        cases hqtag
        have hloc₁ := (bitLocus_eq_iff_locusEq _ _).mp ha₁
        have hloc₂ := (bitLocus_eq_iff_locusEq _ _).mp ha₂
        cases a₁ with
        | mk at₁ arole₁ =>
          cases at₁ with
          | mk x₁ b₁ =>
            cases arole₁
            · cases a₂ with
              | mk at₂ arole₂ =>
                cases at₂ with
                | mk x₂ b₂ =>
                  cases arole₂
                  · have hq₁ : q x₁ = true :=
                      (bit_hasHit_dem π q x₁ qx b₁).mp ⟨t₁, hv₁, ha₁, hd₁⟩
                    have hq₂ : q x₂ = false :=
                      (bit_hasMiss_dem π q x₂ qx b₂).mp ⟨t₂, hv₂, ha₂, hd₂⟩
                    have hRepColl := hColl ⟨(x₁, false), .dem⟩ ⟨rfl, rfl⟩
                    have hpi : π x₁ = π x₂ := by
                      cases h1 : π x₁ with
                      | true =>
                        have hh1 : HasHit (bitConfrontation π q) ⟨(x₁, b₁), .adm⟩ ⟨(x₁, false), .dem⟩ :=
                          (bit_hasHit_rep π q x₁ x₁ b₁).mpr h1
                        have hh2 := hRepColl.1.mp hh1
                        exact ((bit_hasHit_rep π q x₂ x₁ b₂).mp hh2).symm
                      | false =>
                        have hm1 : HasMiss (bitConfrontation π q) ⟨(x₁, b₁), .adm⟩ ⟨(x₁, false), .dem⟩ :=
                          (bit_hasMiss_rep π q x₁ x₁ b₁).mpr h1
                        have hm2 := hRepColl.2.mp hm1
                        exact ((bit_hasMiss_rep π q x₂ x₁ b₂).mp hm2).symm
                    exact ⟨x₁, x₂, hpi, fun heq => by rw [hq₁, hq₂] at heq; cases heq⟩
                  · cases hloc₂
            · cases hloc₁
  · rintro ⟨a, b, hpi, hq⟩
    have mkWitness : ∀ u v : X, π u = π v → q u = true → q v = false →
        ∃ qp : Port (X × Bool), BitDem qp ∧
          PrimitiveProjectionObstruction (bitConfrontation π q) BitRep qp := by
      intro u v hpuv hqu hqv
      refine ⟨⟨(u, true), .dem⟩, ⟨rfl, rfl⟩, ⟨(u, true), .adm⟩, ⟨(v, true), .adm⟩, ?_,
              coherent_hit_is_exclusive (bitConfrontation_coherent π q)
                ((bit_hasHit_dem π q u u true).mpr hqu),
              coherent_miss_is_exclusive (bitConfrontation_coherent π q)
                ((bit_hasMiss_dem π q v u true).mpr hqv)⟩
      intro r ⟨hrole, htag⟩
      cases r with
      | mk rt rr =>
        cases rt with
        | mk rx rb =>
          cases hrole
          cases htag
          constructor
          · constructor
            · intro h
              exact (bit_hasHit_rep π q v rx true).mpr
                (Eq.trans hpuv.symm ((bit_hasHit_rep π q u rx true).mp h))
            · intro h
              exact (bit_hasHit_rep π q u rx true).mpr
                (Eq.trans hpuv ((bit_hasHit_rep π q v rx true).mp h))
          · constructor
            · intro h
              exact (bit_hasMiss_rep π q v rx true).mpr
                (Eq.trans hpuv.symm ((bit_hasMiss_rep π q u rx true).mp h))
            · intro h
              exact (bit_hasMiss_rep π q u rx true).mpr
                (Eq.trans hpuv ((bit_hasMiss_rep π q v rx true).mp h))
    cases hqa : q a with
    | true =>
      cases hqb : q b with
      | true => exact False.elim (hq (Eq.trans hqa hqb.symm))
      | false => exact mkWitness a b hpi hqa hqb
    | false =>
      cases hqb : q b with
      | true => exact mkWitness b a hpi.symm hqb hqa
      | false => exact False.elim (hq (Eq.trans hqa hqb.symm))

/-! ### 2.2 Scope Obstruction, Empty-Source Refusal, & Authorization Incompleteness -/

def contentOnly (s : Nat × Bool) : Bool := s.2
def scopeOf (s : Nat × Bool) : Nat := s.1

theorem scope_obstruction : KernelO contentOnly scopeOf (0, false) (1, false) :=
  ⟨rfl, fun h => by cases h⟩

theorem scope_not_decodable : ¬ Factors contentOnly scopeOf :=
  O_blocks_factors scope_obstruction

def emptyReport : SubMinusOne.EmptyCarrier → Unit := fun e => nomatch e
def emptyAnswer : SubMinusOne.EmptyCarrier → SubMinusOne.EmptyCarrier := id

theorem empty_source_no_O_and_no_factors :
    (¬ ∃ a b, KernelO emptyReport emptyAnswer a b) ∧ ¬ Factors emptyReport emptyAnswer :=
  ⟨SubMinusOne.empty_no_witness _, fun ⟨d, _⟩ => SubMinusOne.no_report_in_empty ⟨d, trivial⟩⟩

structure Packet where semanticBit : Bool
def selfReceipt (_ : Packet) : Unit := ()
def toyValid (p : Packet) : Bool := p.semanticBit

theorem self_receipt_blocks_authorization : ¬ Factors selfReceipt toyValid :=
  O_blocks_factors (a := ⟨false⟩) (b := ⟨true⟩) ⟨rfl, fun h => by cases h⟩

/-! ### 2.3 Missing Image (Lawvere) vs. Projection Obstruction & Exact Bridge -/

def MissingImage {A Y : Type} (E : A → A → Y) (g : A → Y) : Prop :=
  ¬ (∃ a : A, ∀ x : A, E a x = g x)

def ProjectionObstruction {X R Z : Type} (π : X → R) (q : X → Z) : Prop :=
  ∃ x y : X, π x = π y ∧ q x ≠ q y

theorem diagonal_not_represented {A Y : Type} (E : A → A → Y) (t : Y → Y)
    (free : ∀ y : Y, t y ≠ y) : MissingImage E (fun x => t (E x x)) := by
  rintro ⟨a, ha⟩
  exact free (E a a) (ha a).symm

theorem missing_image_without_projection_obstruction :
    let E : Bool → Bool → Bool := fun _ _ => false
    let d : Bool → Bool := fun x => !(E x x)
    MissingImage E d ∧
      ¬ ProjectionObstruction (fun g : Bool → Bool => g) (fun g => g false) := by
  refine ⟨diagonal_not_represented (fun _ _ => false) (fun b => !b)
            (fun b => by cases b <;> intro h <;> cases h), ?_⟩
  rintro ⟨_, _, hxy, hne⟩
  exact hne (congrArg (fun g => g false) hxy)

theorem projection_obstruction_without_missing_image :
    let E : Bool → Bool → Unit := fun _ _ => ()
    (∀ g : Bool → Unit, ¬ MissingImage E g) ∧
      ProjectionObstruction (fun _ : Bool => ()) (fun b : Bool => b) :=
  ⟨fun g hmiss => hmiss ⟨false, fun x => by cases g x; rfl⟩,
   ⟨false, true, rfl, fun h => by cases h⟩⟩

/-- Constructive biconditional bridge generalizing `constant_report_induces_projection_obstruction`. -/
theorem bridge_decidable_rep_iff {A Y R : Type} (E : A → A → Y) (π : (A → Y) → R)
    (repBool : (A → Y) → Bool)
    (hSpec : ∀ g : A → Y, repBool g = true ↔ ∃ a : A, ∀ x : A, E a x = g x) :
    ProjectionObstruction π repBool ↔
      ∃ f g : A → Y, (∃ a : A, ∀ x : A, E a x = f x) ∧ MissingImage E g ∧ π f = π g := by
  constructor
  · rintro ⟨x, y, hpi, hne⟩
    cases hx : repBool x with
    | true =>
      cases hy : repBool y with
      | true => exact False.elim (hne (Eq.trans hx hy.symm))
      | false =>
        refine ⟨x, y, (hSpec x).mp hx, fun hrep => ?_, hpi⟩
        have hbad : false = true := Eq.trans hy.symm ((hSpec y).mpr hrep)
        cases hbad
    | false =>
      cases hy : repBool y with
      | true =>
        refine ⟨y, x, (hSpec y).mp hy, fun hrep => ?_, hpi.symm⟩
        have hbad : false = true := Eq.trans hx.symm ((hSpec x).mpr hrep)
        cases hbad
      | false => exact False.elim (hne (Eq.trans hx hy.symm))
  · rintro ⟨f, g, hrep, hmiss, hpi⟩
    refine ⟨f, g, hpi, fun heq => ?_⟩
    exact hmiss ((hSpec g).mp (Eq.trans heq.symm ((hSpec f).mpr hrep)))

theorem constant_report_induces_projection_obstruction
    {A Y : Type} (E : A → A → Y) (a₀ : A) (t : Y → Y) (free : ∀ y : Y, t y ≠ y) :
    ProjectionObstruction
      (fun _ : (A → Y) => ())
      (fun g : (A → Y) => ∃ a : A, ∀ x : A, E a x = g x) := by
  refine ⟨E a₀, (fun x => t (E x x)), rfl, fun heq => ?_⟩
  exact diagonal_not_represented E t free (Eq.mp heq ⟨a₀, fun _ => rfl⟩)

set_option linter.checkUnivs false in
/-- Davydov–Selinger substructural Lawvere layer (categorical counterpart of Tier-3 `SelfPairing`). -/
structure PointedMagmoidalDiag where
  Obj         : Type u
  Hom         : Obj → Obj → Type v
  comp        : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  comp_assoc  : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
                  comp (comp h g) f = comp h (comp g f)
  tensorObj   : Obj → Obj → Obj
  tensorHom   : {A B C D : Obj} → Hom A B → Hom C D → Hom (tensorObj A C) (tensorObj B D)
  pt          : Obj
  diag        : (A : Obj) → Hom A (tensorObj A A)
  diag_pt_nat : ∀ {A : Obj} (a : Hom pt A),
                  comp (diag A) a = comp (tensorHom a a) (diag pt)

theorem magmoidal_lawvere_fixed_point (M : PointedMagmoidalDiag.{u, v})
    {A C : M.Obj} (F : M.Hom (M.tensorObj A A) C)
    (weakRowSurj : ∀ g : M.Hom A C, ∃ a : M.Hom M.pt A,
      ∀ x : M.Hom M.pt A, M.comp F (M.comp (M.tensorHom a x) (M.diag M.pt)) = M.comp g x)
    (t : M.Hom C C) :
    ∃ y : M.Hom M.pt C, M.comp t y = y := by
  let g : M.Hom A C := M.comp t (M.comp F (M.diag A))
  rcases weakRowSurj g with ⟨a, ha⟩
  refine ⟨M.comp F (M.comp (M.diag A) a), ?_⟩
  have h1 : M.comp (M.comp t (M.comp F (M.diag A))) a =
      M.comp t (M.comp F (M.comp (M.diag A) a)) :=
    Eq.trans (M.comp_assoc t (M.comp F (M.diag A)) a)
      (congrArg (M.comp t) (M.comp_assoc F (M.diag A) a))
  exact Eq.trans h1.symm
    (Eq.trans (ha a).symm (congrArg (M.comp F) (M.diag_pt_nat a).symm))

end AlephCore

/-! ============================================================================
    SECTION 3 : `One → Aleph` — RULES, MYHILL–NERODE DYNAMICS (IR-3),
    CONSTRUCTIVE CAPACITY PIGEONHOLE, PRODUCT LOSS, & ERASURE CLOSURE (IR-4)
============================================================================ -/

namespace Aleph

open _root_.Historical.MinusOneToTOE.One

/-- The two transition rules governing Aleph evolution. -/
inductive Rule where
  | removeObstruction
  | addStructure
  deriving DecidableEq, Repr

theorem rule_distinct : Rule.removeObstruction ≠ Rule.addStructure :=
  fun h => by cases h

/-! ### 3.1 `Aleph.Dynamics` (IR-3) & `SymbolGame` Refusal Interface -/

def run {X A : Type} (step : X → A → X) (x : X) (w : List A) : X :=
  w.foldl step x

def Future {X A O : Type} (step : X → A → X) (q : X → O) (x y : X) : Prop :=
  ∀ w : List A, q (run step x w) = q (run step y w)

theorem future_largest {X A O : Type} (step : X → A → X) (q : X → O) (R : X → X → Prop)
    (out : ∀ x y, R x y → q x = q y)
    (stable : ∀ x y, R x y → ∀ a, R (step x a) (step y a)) :
    ∀ x y, R x y → Future step q x y := by
  intro x y h w
  induction w generalizing x y with
  | nil => exact out x y h
  | cons a w ih => exact ih _ _ (stable x y h a)

theorem mergeFeasible {X A O : Type} (step : X → A → X) (q : X → O) (M : X → X → Prop) :
    (∃ R : X → X → Prop, Equivalence R ∧ (∀ x y, M x y → R x y) ∧
      (∀ x y, R x y → q x = q y) ∧
      (∀ x y, R x y → ∀ a, R (step x a) (step y a))) ↔
    ∀ x y, M x y → Future step q x y :=
  ⟨fun ⟨R, _, m, o, s⟩ x y e => future_largest step q R o s x y (m x y e),
   fun h => ⟨Future step q,
     ⟨fun _ _ => rfl, fun g w => (g w).symm, fun g k w => Eq.trans (g w) (k w)⟩,
     h, fun _ _ e => e [], fun _ _ e a w => e (a :: w)⟩⟩

/-- Symbol Game partial automaton with absorbing refusal state `none`. -/
def partialStep {X A : Type} (step : X → A → Option X) (x : Option X) (a : A) : Option X :=
  x.bind (fun t => step t a)

theorem refusal_blocks_merge {X A O : Type} (step : X → A → Option X) (q : X → O)
    (x y z : X) (a : A) (hx : step x a = none) (hy : step y a = some z) :
    ¬ Future (partialStep step) (Option.map q) (some x) (some y) := by
  intro h
  have e := h [a]
  change (step x a).map q = (step y a).map q at e
  rw [hx, hy] at e
  cases e

/-- Typed partial section (exact refusal outside image; no synthetic default). -/
structure PartialSection (A B : Type) where
  up    : A → B
  down  : B → Option A
  image : ∀ a b, down b = some a ↔ up a = b

theorem PartialSection.cancel {A B : Type} (s : PartialSection A B) (a : A) :
    s.down (s.up a) = some a := (s.image _ _).mpr rfl

theorem PartialSection.refuses_iff {A B : Type} (s : PartialSection A B) (b : B) :
    s.down b = none ↔ ∀ a, s.up a ≠ b := by
  constructor
  · intro h a e
    have k := (s.image a b).mpr e
    rw [h] at k
    cases k
  · intro h
    cases e : s.down b with
    | none => rfl
    | some a => exact False.elim (h a ((s.image a b).mp e))

/-! ### 3.2 `Aleph.Capacity` — Zero-Axiom Constructive Pigeonhole & Forced Lift -/

private theorem nat_gt_of_not_lt_ne : ∀ {a b : Nat}, ¬ a < b → a ≠ b → b < a
  | 0, 0, _, hne => False.elim (hne rfl)
  | 0, _ + 1, hnlt, _ => False.elim (hnlt (Nat.zero_lt_succ _))
  | _ + 1, 0, _, _ => Nat.zero_lt_succ _
  | _a + 1, _b + 1, hnlt, hne =>
    Nat.succ_lt_succ (nat_gt_of_not_lt_ne
      (fun h => hnlt (Nat.succ_lt_succ h))
      (fun h => hne (congrArg Nat.succ h)))

private theorem nat_lt_or_eq_of_lt_succ {a k : Nat} (h : a < k + 1) : a < k ∨ a = k :=
  Nat.le.casesOn (motive := fun b _ => b = k + 1 → a < k ∨ a = k) h
    (fun heq => Or.inr (Nat.succ.inj heq))
    (fun {_} h' heq => Or.inl (Nat.succ.inj heq ▸ h'))
    rfl

private theorem nat_pred_lt_of_lt_succ {a b n : Nat} (h1 : b < a) (h2 : a < n + 1) :
    a - 1 < n := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero b h1)
  | succ _ => exact Nat.lt_of_succ_lt_succ h2

private theorem nat_le_pred_of_lt {a b : Nat} (h : b < a) : b ≤ a - 1 := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero b h)
  | succ _ => exact Nat.le_of_lt_succ h

private theorem nat_pred_inj {a b : Nat} (ha : 0 < a) (hb : 0 < b) (h : a - 1 = b - 1) :
    a = b := by
  cases a with
  | zero => exact False.elim (Nat.not_lt_zero 0 ha)
  | succ _ =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero 0 hb)
    | succ _ => exact congrArg Nat.succ h

private def findHit {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    (k : Nat) → k ≤ n + 1 → Option (Fin (n + 1))
  | 0, _ => none
  | k + 1, hk =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    if f i.castSucc = last then some i else findHit f last k (Nat.le_of_lt hk)

private theorem findHit_some {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1) (i : Fin (n + 1)),
      findHit f last k hk = some i → f i.castSucc = last
  | 0, _, _, h => by cases h
  | k + 1, hk, i, h => by
    unfold findHit at h
    dsimp only at h
    split at h
    · rename_i heq
      cases h
      exact heq
    · exact findHit_some f last k (Nat.le_of_lt hk) i h

private theorem findHit_none {n : Nat} (f : Fin (n + 2) → Fin (n + 1)) (last : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ n + 1), findHit f last k hk = none →
      ∀ (i : Fin (n + 1)), i.val < k → f i.castSucc ≠ last
  | 0, _, _, i, hi => False.elim (Nat.not_lt_zero i.val hi)
  | k + 1, hk, h, i, hi => by
    unfold findHit at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      cases nat_lt_or_eq_of_lt_succ hi with
      | inl hlt => exact findHit_none f last k (Nat.le_of_lt hk) h i hlt
      | inr heq =>
        have hIdx : i = ⟨k, hk⟩ := Fin.ext heq
        cases hIdx
        exact hne

private def shrinkVal {n : Nat} (lastVal y : Fin (n + 1)) (hy : y ≠ lastVal) : Fin n :=
  if hLt : y.val < lastVal.val then
    ⟨y.val, Nat.lt_of_lt_of_le hLt (Nat.le_of_lt_succ lastVal.isLt)⟩
  else
    ⟨y.val - 1, nat_pred_lt_of_lt_succ
      (nat_gt_of_not_lt_ne hLt (fun hv => hy (Fin.ext hv))) y.isLt⟩

private theorem shrinkVal_val_of_lt {n : Nat} {lastVal y : Fin (n + 1)}
    (hy : y ≠ lastVal) (h : y.val < lastVal.val) :
    (shrinkVal lastVal y hy).val = y.val := by
  unfold shrinkVal
  rw [dif_pos h]

private theorem shrinkVal_val_of_not_lt {n : Nat} {lastVal y : Fin (n + 1)}
    (hy : y ≠ lastVal) (h : ¬ y.val < lastVal.val) :
    (shrinkVal lastVal y hy).val = y.val - 1 := by
  unfold shrinkVal
  rw [dif_neg h]

private theorem shrinkVal_inj {n : Nat} {lastVal y₁ y₂ : Fin (n + 1)}
    (hy₁ : y₁ ≠ lastVal) (hy₂ : y₂ ≠ lastVal)
    (hEq : shrinkVal lastVal y₁ hy₁ = shrinkVal lastVal y₂ hy₂) : y₁ = y₂ := by
  have hVal : (shrinkVal lastVal y₁ hy₁).val = (shrinkVal lastVal y₂ hy₂).val :=
    congrArg Fin.val hEq
  cases Nat.decLt y₁.val lastVal.val with
  | isTrue h1 =>
    rw [shrinkVal_val_of_lt hy₁ h1] at hVal
    cases Nat.decLt y₂.val lastVal.val with
    | isTrue h2 =>
      rw [shrinkVal_val_of_lt hy₂ h2] at hVal
      exact Fin.ext hVal
    | isFalse h2 =>
      rw [shrinkVal_val_of_not_lt hy₂ h2] at hVal
      have hGt2 : lastVal.val < y₂.val :=
        nat_gt_of_not_lt_ne h2 (fun hv => hy₂ (Fin.ext hv))
      have hlt : y₁.val < y₂.val - 1 := Nat.lt_of_lt_of_le h1 (nat_le_pred_of_lt hGt2)
      rw [hVal] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)
  | isFalse h1 =>
    rw [shrinkVal_val_of_not_lt hy₁ h1] at hVal
    have hGt1 : lastVal.val < y₁.val :=
      nat_gt_of_not_lt_ne h1 (fun hv => hy₁ (Fin.ext hv))
    cases Nat.decLt y₂.val lastVal.val with
    | isTrue h2 =>
      rw [shrinkVal_val_of_lt hy₂ h2] at hVal
      have hlt : y₂.val < y₁.val - 1 := Nat.lt_of_lt_of_le h2 (nat_le_pred_of_lt hGt1)
      rw [hVal] at hlt
      exact False.elim (Nat.lt_irrefl _ hlt)
    | isFalse h2 =>
      rw [shrinkVal_val_of_not_lt hy₂ h2] at hVal
      have hGt2 : lastVal.val < y₂.val :=
        nat_gt_of_not_lt_ne h2 (fun hv => hy₂ (Fin.ext hv))
      exact Fin.ext (nat_pred_inj
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hGt1)
        (Nat.lt_of_le_of_lt (Nat.zero_le _) hGt2) hVal)

/-- Zero-axiom constructive finite pigeonhole principle. -/
theorem fin_pigeonhole :
    ∀ {n : Nat} (f : Fin (n + 1) → Fin n), ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | n + 1, f => by
    let lastIdx : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let lastVal : Fin (n + 1) := f lastIdx
    cases hS : findHit f lastVal (n + 1) (Nat.le_refl _) with
    | some i =>
      refine ⟨i.castSucc, lastIdx,
              fun h => Nat.ne_of_lt i.isLt (congrArg (fun x : Fin (n + 2) => x.val) h),
              findHit_some f lastVal (n + 1) (Nat.le_refl _) i hS⟩
    | none =>
      have hAv : ∀ i : Fin (n + 1), f i.castSucc ≠ lastVal :=
        fun i => findHit_none f lastVal (n + 1) (Nat.le_refl _) hS i i.isLt
      rcases fin_pigeonhole (fun i => shrinkVal lastVal (f i.castSucc) (hAv i)) with
        ⟨i, j, hNe, hEq⟩
      refine ⟨i.castSucc, j.castSucc,
              fun h => hNe (Fin.ext (congrArg (fun x : Fin (n + 2) => x.val) h)),
              shrinkVal_inj (hAv i) (hAv j) hEq⟩

structure Stage (X : Type) where
  glyphCount : Nat
  Expr       : Type
  rep        : X → Expr

def HasCapacity {X : Type} (S : Stage X) : Prop :=
  ∃ code : S.Expr → Fin S.glyphCount, ∀ a b, code a = code b → a = b

def Resolves {X Y : Type} (need : X → Y) (S : Stage X) : Prop :=
  FiberConstant S.rep need

/-- Capacity collision: `n` glyphs cannot resolve `n + 1` distinct demands,
    forcing an explicit `AlephCore.KernelO` obstruction and blocking all decoders. -/
theorem counting_obstruction_at_stage {n : Nat}
    (S : Stage (Fin (n + 1))) (hCnt : S.glyphCount = n) (hCap : HasCapacity S) :
    (∃ i j : Fin (n + 1), KernelO S.rep (id : Fin (n + 1) → Fin (n + 1)) i j) ∧
    ¬ Factors S.rep (id : Fin (n + 1) → Fin (n + 1)) ∧
    ¬ Resolves (id : Fin (n + 1) → Fin (n + 1)) S := by
  rcases hCap with ⟨code, hInj⟩
  let g : Fin (n + 1) → Fin n := fun i =>
    ⟨(code (S.rep i)).val, Eq.subst hCnt (code (S.rep i)).isLt⟩
  rcases fin_pigeonhole g with ⟨i, j, hNe, hEq⟩
  have hCode : code (S.rep i) = code (S.rep j) :=
    Fin.ext (congrArg (fun x : Fin n => x.val) hEq)
  have hRep : S.rep i = S.rep j := hInj _ _ hCode
  exact ⟨⟨i, j, hRep, hNe⟩, O_blocks_factors ⟨hRep, hNe⟩, fun hRes => hNe (hRes i j hRep)⟩

/-! ### 3.3 `Aleph.Algebra` (Product Loss) & `Aleph.Erasure` (IR-4 Deductive Closure) -/

def dot3 (w x : Nat × Nat × Nat) : Nat :=
  w.1 * x.1 + w.2.1 * x.2.1 + w.2.2 * x.2.2

def mul3 (w x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (w.1 * x.1, w.2.1 * x.2.1, w.2.2 * x.2.2)

/-- Additive reports `(dot3 u, dot3 v)` merge `x = (1,0,0)` and `y = (0,1,1)`,
    while the product readout `dot3 (mul3 u v)` splits them (blocks all decoders). -/
theorem productLoss :
    let u := (1, 1, 0); let v := (1, 0, 1); let x := (1, 0, 0); let y := (0, 1, 1)
    dot3 u x = dot3 u y ∧ dot3 v x = dot3 v y ∧ mul3 u v = x ∧
    dot3 (mul3 u v) x = 1 ∧ dot3 (mul3 u v) y = 0 ∧
    ¬ Factors (fun s : Nat × Nat × Nat => (dot3 u s, dot3 v s)) (fun s => dot3 (mul3 u v) s) :=
  ⟨rfl, rfl, rfl, rfl, rfl,
   O_blocks_factors (a := (1, 0, 0)) (b := (0, 1, 1)) ⟨rfl, fun h => by cases h⟩⟩

/-- IR-4 Deductive rule system, deductive closure, safety, and cycle impossibility. -/
structure Rules (X R : Type) where
  arity   : R → Nat
  premise : (r : R) → Fin (arity r) → X
  output  : R → X

inductive Cl {X R : Type} (F : Rules X R) (A : Sum X R → Prop) : X → Prop where
  | base (x : X) : A (.inl x) → Cl F A x
  | fire (r : R) : A (.inr r) → (∀ i, Cl F A (F.premise r i)) → Cl F A (F.output r)

def Model {X R : Type} (F : Rules X R) (A : Sum X R → Prop) (P : X → Prop) : Prop :=
  (∀ x, A (.inl x) → P x) ∧ (∀ r, A (.inr r) → (∀ i, P (F.premise r i)) → P (F.output r))

theorem cl_least {X R : Type} {F : Rules X R} {A : Sum X R → Prop} {x : X} {P : X → Prop}
    (m : Model F A P) (h : Cl F A x) : P x := by
  induction h with
  | base a h => exact m.1 a h
  | fire r hr _ ih => exact m.2 r hr ih

def Safe {X : Type} (P N : X → Prop) : Prop := ∀ x, N x → ¬ P x
abbrev SubPred {T : Type} (U V : T → Prop) : Prop := ∀ t, U t → V t

theorem cl_mono {X R : Type} {F : Rules X R} {A B : Sum X R → Prop}
    (inc : SubPred A B) : SubPred (Cl F A) (Cl F B) :=
  fun _ h => cl_least ⟨fun y a => .base y (inc _ a), fun r a => .fire r (inc _ a)⟩ h

theorem erasure_completion {X R : Type} (F : Rules X R) (A : Sum X R → Prop) (N : X → Prop) :
    (∃ P, Model F A P ∧ Safe P N) ↔ Safe (Cl F A) N :=
  ⟨fun ⟨_, m, h⟩ y ny cy => h y ny (cl_least m cy), fun h => ⟨Cl F A, ⟨Cl.base, Cl.fire⟩, h⟩⟩

def loopRule : Rules Unit Unit := ⟨fun _ => 1, fun _ _ => (), fun _ => ()⟩
def onlyRule : Sum Unit Unit → Prop | .inl _ => False | .inr _ => True

theorem erasure_cycle_unfounded : ¬ Cl loopRule onlyRule () :=
  fun h => cl_least (P := fun _ => False) ⟨fun _ a => a, fun _ _ hs => hs ⟨0, Nat.zero_lt_succ 0⟩⟩ h

end Aleph

/-! ============================================================================
    SECTION 4 : `Aleph → PrimitiveDifference` — POINTED INITIALITY OF `d2`,
    9-AXIS SEPARATIONS, APARTNESS SCHEMA PRICES (WLEM/DNE), & `ZeroRel`
============================================================================ -/

namespace PrimitiveDifference

open _root_.Historical.MinusOneToTOE.MinusOne

/-- Pointed relation (`Aleph.PointedRelations.PtdRel`). -/
structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  w : r a b

structure Hom (P Q : PtdRel) where
  f  : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

/-- Extensional morphism equality (zero `funext`). -/
def HomEq {P Q : PtdRel} (h k : Hom P Q) : Prop := ∀ x : P.X, h.f x = k.f x

def Initial (P : PtdRel) : Prop :=
  ∀ T : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, HomEq h' h

def D2 (x y : Bool) : Prop := x = false ∧ y = true
def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)

def d2 : PtdRel := ⟨Bool, D2, false, true, ⟨rfl, rfl⟩⟩
def s2 : PtdRel := ⟨Bool, S2, false, true, Or.inl ⟨rfl, rfl⟩⟩

/-- Bridge from `MinusOne.singleWitness` to `PtdRel`: the single unlinked `hit` token's
    two port roles induce the initial oriented object `d2` (up to `Role ↔ Bool`). -/
def singleWitnessPtd : PtdRel :=
  ⟨Port Unit, HasHit singleWitness, ⟨(), .adm⟩, ⟨(), .dem⟩,
   single_oriented_witness_consistent.2.1⟩

theorem singleWitnessPtd_initial : Initial singleWitnessPtd := by
  intro T
  refine ⟨⟨fun p => match p.role with | .adm => T.a | .dem => T.b, rfl, rfl, ?_⟩, ?_⟩
  · rintro ⟨u₁, r₁⟩ ⟨u₂, r₂⟩ ⟨t, _, ha, hd⟩
    have h1 := (unlinked_locusEq_iff singleWitness_unlinked _ _).mp ha
    have h2 := (unlinked_locusEq_iff singleWitness_unlinked _ _).mp hd
    cases h1; cases h2
    exact T.w
  · intro h' p
    cases p with
    | mk u role =>
      cases u
      cases role
      · exact h'.ha
      · exact h'.hb

theorem d2_initial : Initial d2 := by
  intro T
  refine ⟨⟨fun t => cond t T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · rintro x y ⟨rfl, rfl⟩; exact T.w
  · intro h' t
    cases t
    · exact h'.ha
    · exact h'.hb

theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by
  rintro ⟨h⟩
  have hedge : D2 (h.f true) (h.f false) := h.hr true false (Or.inr ⟨rfl, rfl⟩)
  have hbad : false = true := Eq.trans hedge.1.symm h.hb
  cases hbad

/-! ### 4.1 `PrimDiff` & `PrimitiveCore` Key Separations -/

def Irrefl {α : Type} (r : α → α → Prop) : Prop := ∀ x, ¬ r x x
def Cotrans {α : Type} (r : α → α → Prop) : Prop := ∀ x y, r x y → ∀ z, r x z ∨ r z y

theorem irrefl_iff_soundness {α : Type} (r : α → α → Prop) :
    Irrefl r ↔ ∀ a b, r a b → a ≠ b :=
  ⟨fun hi a b hab he => by cases he; exact hi a hab, fun hs x hxx => hs x x hxx rfl⟩

/-- `W ⇏ A`: bare witnessed pair without irreflexivity admits a 1-point self-difference. -/
theorem selfdiff_consistent : ∃ r : Unit → Unit → Prop, r () () :=
  ⟨fun _ _ => True, trivial⟩

/-- On 2 points, irreflexivity automatically buys cotransitivity (explaining why
    non-cotransitivity needs `≥ 3` points, as in `g3_not_transitive`). -/
theorem cotrans_auto_on_two (r : Bool → Bool → Prop) (hi : Irrefl r) : Cotrans r := by
  intro x y hxy z
  have hne : x ≠ y := (irrefl_iff_soundness r).mp hi x y hxy
  cases x <;> cases y <;> cases z
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact Or.inr hxy
  · exact Or.inl hxy
  · exact Or.inl hxy
  · exact Or.inr hxy
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)

def triEdge (x y : Idx3) : Prop := x = .i0 ∧ y = .i1

theorem triEdge_not_cotrans : Irrefl triEdge ∧ ¬ Cotrans triEdge := by
  refine ⟨(fun x h => by cases x <;> cases h.1 <;> cases h.2), ?_⟩
  intro h
  cases h .i0 .i1 ⟨rfl, rfl⟩ .i2 with
  | inl hl => cases hl.2
  | inr hr => cases hr.1

/-! ### 4.2 Apartness Schema Prices (`WLEM` & `DNE`) & `ZeroRel` Observer Non-Injectivity -/

structure DiffObs (X R : Type) where
  delta      : X → X → R
  Zero       : R → Prop
  zero_refl  : ∀ x, Zero (delta x x)
  zero_symm  : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

def ZeroRel {X R : Type} (O : DiffObs X R) (x y : X) : Prop := O.Zero (O.delta x y)
def obsApart {X R : Type} (O : DiffObs X R) (x y : X) : Prop := ¬ ZeroRel O x y
def StableObs {X R : Type} (O : DiffObs X R) : Prop :=
  ∀ x y, ¬ obsApart O x y → ZeroRel O x y
def Located {X : Type} (r : X → X → Prop) : Prop :=
  ∃ f : X → X → Bool, ∀ x y, r x y ↔ f x y = true

def WLEM : Prop := ∀ P : Prop, ¬ P ∨ ¬ ¬ P
def DNE  : Prop := ∀ P : Prop, ¬ ¬ P → P

def viewObs {X : Type} (v : X → Prop) : DiffObs X (Prop × Prop) where
  delta x y        := (v x, v y)
  Zero p           := p.1 ↔ p.2
  zero_refl _      := Iff.rfl
  zero_symm h      := h.symm
  zero_trans h1 h2 := h1.trans h2

def wlemView (P : Prop) : Idx3 → Prop | .i0 => P | .i1 => ¬ P | .i2 => True
def pairView (P : Prop) : Bool → Prop | false => True | true => P

/-- Exact logical price of universal observer cotransitivity: `WLEM` (zero axioms). -/
theorem cotrans_schema_iff_wlem :
    (∀ (X R : Type) (O : DiffObs X R), Cotrans (obsApart O)) ↔ WLEM := by
  constructor
  · intro hs P
    have hap : obsApart (viewObs (wlemView P)) .i0 .i1 := fun h =>
      let hnP : ¬ P := fun hP => h.mp hP hP
      hnP (h.mpr hnP)
    cases hs Idx3 (Prop × Prop) (viewObs (wlemView P)) .i0 .i1 hap .i2 with
    | inl hl => exact Or.inl fun hP => hl ⟨fun _ => trivial, fun _ => hP⟩
    | inr hr => exact Or.inr fun hnP => hr ⟨fun _ => hnP, fun _ => trivial⟩
  · intro hw X R O x y hxy z
    cases hw (ZeroRel O x z) with
    | inl h => exact Or.inl h
    | inr hnn => exact Or.inr fun hzy => hnn fun hxz => hxy (O.zero_trans hxz hzy)

/-- Exact logical price of universal observer stability: `DNE` (zero axioms). -/
theorem stability_schema_iff_dne :
    (∀ (X R : Type) (O : DiffObs X R), StableObs O) ↔ DNE := by
  constructor
  · intro hs P hnnP
    have hz : True ↔ P :=
      hs Bool (Prop × Prop) (viewObs (pairView P)) false true
        (fun hap => hnnP fun hP => hap ⟨fun _ => hP, fun _ => trivial⟩)
    exact hz.mp trivial
  · exact fun hd X R O x y h => hd (ZeroRel O x y) h

theorem located_schema_implies_wlem :
    (∀ (X R : Type) (O : DiffObs X R), Located (obsApart O)) → WLEM := by
  intro hs P
  rcases hs Bool (Prop × Prop) (viewObs (pairView P)) with ⟨f, hf⟩
  have hiff : (True ↔ P) ↔ P := ⟨fun h => h.mp trivial, fun hP => ⟨fun _ => hP, fun _ => trivial⟩⟩
  cases hb : f false true with
  | true => exact Or.inl fun hP => (hf false true).mpr hb (hiff.mpr hP)
  | false =>
    refine Or.inr fun hnP => ?_
    have hnap : ¬ obsApart (viewObs (pairView P)) false true := fun hap => by
      have h := (hf false true).mp hap
      rw [hb] at h
      cases h
    exact hnap fun hz => hnP (hiff.mp hz)

/-- `LU_not_injective`: forgetting quantitative `delta` to `ZeroRel` loses scale (`1` vs `2`). -/
def obsId : DiffObs Bool Nat where
  delta a b := if a = b then 0 else 1
  Zero z := z = 0
  zero_refl a := by cases a <;> rfl
  zero_symm {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  zero_trans {a b c} h₁ h₂ := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | (cases h₁; done) | (cases h₂; done)

def obsDouble : DiffObs Bool Nat where
  delta a b := if a = b then 0 else 2
  Zero z := z = 0
  zero_refl a := by cases a <;> rfl
  zero_symm {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  zero_trans {a b c} h₁ h₂ := by
    cases a <;> cases b <;> cases c <;>
      first | rfl | (cases h₁; done) | (cases h₂; done)

theorem LU_not_injective :
    (∀ a b : Bool, ZeroRel obsId a b ↔ ZeroRel obsDouble a b) ∧
    obsId.delta false true ≠ obsDouble.delta false true :=
  ⟨fun a b => by
      cases a <;> cases b <;>
        first | exact ⟨fun _ => rfl, fun _ => rfl⟩
              | exact ⟨(fun h => by cases h), (fun h => by cases h)⟩,
   fun h => Nat.noConfusion (Nat.succ.inj h)⟩

end PrimitiveDifference

/-! ============================================================================
    SECTION 5 : `PrimitiveDifference → Lift/Forget → Arithmetic → Cohomology/LGGR`
    Free Lift–Forget Normal Form, `Tally → Signed.Diff → Ratio` Ladder, `Z3`
    Equal-Support Falsifier, Constructive `Diff.norm` IR-1/IR-2 Separation, & LGGR
============================================================================ -/

namespace LiftForgetAndCohomology

open _root_.Historical.MinusOneToTOE.MinusOne _root_.Historical.MinusOneToTOE.One

/-! ### 5.1 Free Lift–Forget Word Algebra (`AlephCore.Dual.Words`) -/

inductive Op where | up | down deriving DecidableEq, Repr
abbrev NF := Nat × Nat

def iter {X : Type} (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n + 1 => f (iter f x n)

def eval {X : Type} (L F : X → X) : List Op → X → X
  | [], x => x
  | .up :: w, x => L (eval L F w x)
  | .down :: w, x => F (eval L F w x)

def push : Op → NF → NF
  | .up, (m, n) => (m + 1, n)
  | .down, (0, n) => (0, n + 1)
  | .down, (m + 1, n) => (m, n)

def norm (w : List Op) : NF := w.foldr push (0, 0)
def read {X : Type} (L F : X → X) (x : X) (p : NF) : X := iter L (iter F x p.2) p.1

/-- Soundness of Lift–Forget normal form: any retraction `F ∘ L = id` collapses every
    word `w` to `L^m ∘ F^n`. -/
theorem lf_sound {X : Type} (L F : X → X) (h : ∀ x, F (L x) = x) (w : List Op) (x : X) :
    eval L F w x = read L F x (norm w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change eval L F (a :: w) x = read L F x (push a (norm w))
    cases a with
    | up => exact congrArg L ih
    | down =>
      change F (eval L F w x) = read L F x (push .down (norm w))
      rw [ih]
      cases hnw : norm w with
      | mk m n =>
        cases m with
        | zero => rfl
        | succ _ => exact h _

theorem lf_freeEval (w : List Op) :
    eval (push .up) (push .down) w (0, 0) = norm w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> exact congrArg _ ih

/-- Completeness of `NF`: two Lift–Forget words agree in every retraction model
    IF AND ONLY IF they have the exact same `(m, n)` normal form. -/
theorem lf_allModels (u v : List Op) :
    norm u = norm v ↔ ∀ (Y : Type) (l f : Y → Y), (∀ x, f (l x) = x) →
      ∀ x, eval l f u x = eval l f v x :=
  ⟨fun e Y l f h x => by rw [lf_sound l f h, lf_sound l f h, e],
   fun h => Eq.trans (lf_freeEval u).symm
     (Eq.trans (h NF (push .up) (push .down) (fun _ => rfl) (0, 0)) (lf_freeEval v))⟩

/-- Missing image in `L` forces a kernel collision in its retraction `F`. -/
theorem lf_loss {X : Type} (L F : X → X) (h : ∀ x, F (L x) = x)
    (a : X) (g : ∀ x, L x ≠ a) : ∃ b, b ≠ a ∧ F b = F a :=
  ⟨L (F a), g (F a), h (F a)⟩

/-- Unary Lift/Forget terms alone cannot build binary pairing (`noPair`). -/
inductive UnaryTerm (X : Type) where
  | left | right | lit (x : X) | lift (t : UnaryTerm X) | forget (t : UnaryTerm X)

def unaryVal {X : Type} (L F : X → X) (x y : X) : UnaryTerm X → X
  | .left => x | .right => y | .lit z => z
  | .lift t => L (unaryVal L F x y t) | .forget t => F (unaryVal L F x y t)

theorem unary_term_drops_one_arg {X : Type} (L F : X → X) (t : UnaryTerm X) :
    (∀ x y z, unaryVal L F x y t = unaryVal L F x z t) ∨
    (∀ x y z, unaryVal L F y x t = unaryVal L F z x t) := by
  induction t with
  | left | lit => exact Or.inl (fun _ _ _ => rfl)
  | right => exact Or.inr (fun _ _ _ => rfl)
  | lift _ ih =>
    cases ih with
    | inl h => exact Or.inl (fun x y z => congrArg L (h x y z))
    | inr h => exact Or.inr (fun x y z => congrArg L (h x y z))
  | forget _ ih =>
    cases ih with
    | inl h => exact Or.inl (fun x y z => congrArg F (h x y z))
    | inr h => exact Or.inr (fun x y z => congrArg F (h x y z))

theorem lf_noPair {X : Type} (L F : X → X) (t : UnaryTerm X) (a b : X) (d : a ≠ b)
    (inj : ∀ x y u v, unaryVal L F x y t = unaryVal L F u v t → x = u ∧ y = v) : False := by
  cases unary_term_drops_one_arg L F t with
  | inl h => exact d (inj a a a b (h a a b)).2
  | inr h => exact d (inj a a b a (h a a b)).1

/-! ### 5.2 Arithmetic Obstruction–Lift Ladder: `Tally → Signed.Diff → Ratio` -/

inductive Tally where | zero | next : Tally → Tally deriving DecidableEq, Repr

def Tally.add : Tally → Tally → Tally
  | a, .zero => a
  | a, .next b => .next (Tally.add a b)

/-- Rung 1 Obstruction: no tally solves `x + 1 = 0`. -/
theorem tally_subtraction_obstruction : ¬ ∃ x : Tally, Tally.add x (.next .zero) = .zero :=
  fun ⟨_, h⟩ => by cases h

/-- Rung 2 Lift (`Signed.Diff`): retained `(pos, neg)` counts with canonical normal form. -/
structure Diff where
  pos : Nat
  neg : Nat
  deriving DecidableEq, Repr

def Diff.zero : Diff := ⟨0, 0⟩
def Diff.one  : Diff := ⟨1, 0⟩
def Diff.same (d e : Diff) : Prop := d.pos + e.neg = e.pos + d.neg
def Diff.add (d e : Diff) : Diff := ⟨d.pos + e.pos, d.neg + e.neg⟩
def Diff.negate (d : Diff) : Diff := ⟨d.neg, d.pos⟩
def Diff.sub (d e : Diff) : Diff := Diff.add d (Diff.negate e)
def Diff.twice (d : Diff) : Diff := Diff.add d d

def Diff.norm : Nat → Nat → Diff
  | p, 0 => ⟨p, 0⟩
  | 0, n + 1 => ⟨0, n + 1⟩
  | p + 1, n + 1 => Diff.norm p n

def Diff.normalize (d : Diff) : Diff := Diff.norm d.pos d.neg

theorem Diff.subtraction_obstruction_removed :
    Diff.same (Diff.add ⟨0, 1⟩ Diff.one) Diff.zero := rfl

private theorem Diff.norm_zero (p : Nat) : Diff.norm p 0 = ⟨p, 0⟩ := by
  cases p <;> rfl

theorem Diff.norm_eq_iff : ∀ p₁ n₁ p₂ n₂ : Nat,
    Diff.norm p₁ n₁ = Diff.norm p₂ n₂ ↔ p₁ + n₂ = p₂ + n₁ := by
  intro p₁ n₁
  induction n₁ generalizing p₁ with
  | zero =>
    intro p₂ n₂
    induction n₂ generalizing p₂ with
    | zero =>
      constructor
      · intro h
        rw [Diff.norm_zero, Diff.norm_zero] at h
        have hpos := congrArg Diff.pos h
        change p₁ = p₂ at hpos
        rw [hpos]
      · intro h; rw [Nat.add_zero, Nat.add_zero] at h; rw [h]
    | succ n₂ ih₂ =>
      cases p₂ with
      | zero =>
        constructor
        · intro h
          rw [Diff.norm_zero] at h
          have hneg := congrArg Diff.neg h
          change 0 = n₂ + 1 at hneg
          cases hneg
        · intro h; rw [Nat.zero_add] at h; cases h
      | succ p₂ =>
        exact (ih₂ p₂).trans ⟨
          fun h => by rw [Nat.add_zero] at h ⊢; exact congrArg Nat.succ h,
          fun h => by rw [Nat.add_zero] at h ⊢; exact Nat.succ.inj h⟩
  | succ n₁ ih₁ =>
    intro p₂ n₂
    cases p₁ with
    | zero =>
      induction n₂ generalizing p₂ with
      | zero =>
        constructor
        · intro h
          rw [Diff.norm_zero] at h
          have hneg := congrArg Diff.neg h
          change n₁ + 1 = 0 at hneg
          cases hneg
        · intro h; rw [Nat.zero_add] at h; cases h
      | succ n₂ ih₂ =>
        cases p₂ with
        | zero =>
          constructor
          · intro h
            have hneg : n₁ + 1 = n₂ + 1 := congrArg Diff.neg h
            rw [Nat.zero_add, Nat.zero_add]
            exact hneg.symm
          · intro h; rw [Nat.zero_add, Nat.zero_add] at h; rw [h]
        | succ p₂ =>
          exact (ih₂ p₂).trans ⟨
            fun h => by
              rw [Nat.zero_add] at h ⊢
              rw [Nat.succ_add]
              exact congrArg Nat.succ h,
            fun h => by
              rw [Nat.zero_add] at h ⊢
              rw [Nat.succ_add] at h
              exact Nat.succ.inj h⟩
    | succ p₁ =>
      exact (ih₁ p₁ p₂ n₂).trans ⟨
        fun h => by rw [Nat.succ_add, Nat.add_succ]; exact congrArg Nat.succ h,
        fun h => by rw [Nat.succ_add, Nat.add_succ] at h; exact Nat.succ.inj h⟩

theorem Diff.normalize_eq_iff (d e : Diff) :
    d.normalize = e.normalize ↔ Diff.same d e :=
  Diff.norm_eq_iff d.pos d.neg e.pos e.neg

theorem Diff.same_norm : ∀ p n : Nat, Diff.same (Diff.norm p n) ⟨p, n⟩
  | 0, 0 => rfl
  | _ + 1, 0 => rfl
  | 0, _ + 1 => rfl
  | p + 1, n + 1 => by
    change (Diff.norm p n).pos + (n + 1) = (p + 1) + (Diff.norm p n).neg
    rw [Nat.add_succ, Nat.succ_add]
    exact congrArg Nat.succ (Diff.same_norm p n)

theorem Diff.normalize_idem (d : Diff) : d.normalize.normalize = d.normalize :=
  (Diff.normalize_eq_iff d.normalize d).mpr (Diff.same_norm d.pos d.neg)

private theorem nat_double_ne_succ_double : ∀ m n : Nat, m + m ≠ (n + n) + 1
  | 0, _, h => by cases h
  | m + 1, 0, h => by
    have h' : (m + 1) + m = 0 := Nat.succ.inj h
    rw [Nat.succ_add] at h'
    cases h'
  | m + 1, n + 1, h => by
    rw [Nat.succ_add, Nat.add_succ, Nat.succ_add, Nat.add_succ] at h
    exact nat_double_ne_succ_double m n (Nat.succ.inj (Nat.succ.inj h))

private theorem nat_double_inj : ∀ m n : Nat, m + m = n + n → m = n
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | m + 1, n + 1, h => by
    rw [Nat.succ_add, Nat.add_succ, Nat.succ_add, Nat.add_succ] at h
    exact congrArg Nat.succ (nat_double_inj m n (Nat.succ.inj (Nat.succ.inj h)))

def natHalf : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => natHalf n + 1

theorem natHalf_double : ∀ k : Nat, natHalf (k + k) = k
  | 0 => rfl
  | k + 1 => by
    have h : (k + 1) + (k + 1) = (k + k) + 2 := by rw [Nat.succ_add, Nat.add_succ]
    rw [h]
    exact congrArg Nat.succ (natHalf_double k)

def Diff.addN   (d e : Diff) : Diff := (Diff.add d e).normalize
def Diff.subN   (d e : Diff) : Diff := (Diff.sub d e).normalize
def Diff.twiceN (d : Diff)   : Diff := (Diff.twice d).normalize
def Diff.halfN  (d : Diff)   : Diff := ⟨natHalf d.pos, natHalf d.neg⟩

theorem Diff.addN_negate_self (d : Diff) : Diff.addN d (Diff.negate d) = Diff.zero := by
  apply (Diff.normalize_eq_iff (Diff.add d (Diff.negate d)) Diff.zero).mpr
  change (d.pos + d.neg) + 0 = 0 + (d.neg + d.pos)
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

private theorem halfN_twiceN_norm : ∀ p n : Nat,
    Diff.halfN (Diff.twiceN (Diff.norm p n)) = Diff.norm p n
  | p, 0 => by
    rw [Diff.norm_zero]
    unfold Diff.twiceN Diff.normalize Diff.twice Diff.add Diff.halfN
    dsimp only
    rw [Diff.norm_zero]
    change Diff.mk (natHalf (p + p)) (natHalf 0) = Diff.mk p 0
    rw [natHalf_double p]
    rfl
  | 0, n + 1 => by
    change Diff.mk (natHalf 0) (natHalf ((n + 1) + (n + 1))) = Diff.mk 0 (n + 1)
    rw [natHalf_double (n + 1)]
    rfl
  | p + 1, n + 1 => halfN_twiceN_norm p n

theorem Diff.halfN_twiceN_of_norm (d : Diff) :
    Diff.halfN (Diff.twiceN d.normalize) = d.normalize :=
  halfN_twiceN_norm d.pos d.neg

/-- Rung 2 Obstruction: no `Diff` solves `2 * x = 1`. -/
theorem diff_division_obstruction : ¬ ∃ x : Diff, Diff.twiceN x = Diff.one := by
  rintro ⟨x, hx⟩
  have hsame : Diff.same (Diff.twice x) Diff.one :=
    (Diff.normalize_eq_iff (Diff.twice x) Diff.one).mp hx
  change (x.pos + x.pos) + 0 = 1 + (x.neg + x.neg) at hsame
  rw [Nat.add_zero, Nat.add_comm 1] at hsame
  exact nat_double_ne_succ_double x.pos x.neg hsame

/-- Rung 3 Lift (`Ratio`): retained fraction with cross-multiplication equality removes
    the halving obstruction (`2 * (1/2) = 1`). -/
structure Ratio where
  num     : Int
  den     : Nat
  den_pos : 0 < den

def Ratio.same (p q : Ratio) : Prop := p.num * (q.den : Int) = q.num * (p.den : Int)
def Ratio.ofInt (z : Int) : Ratio := ⟨z, 1, Nat.zero_lt_succ 0⟩
def Ratio.scaleInt (z : Int) (p : Ratio) : Ratio := ⟨z * p.num, p.den, p.den_pos⟩
def Ratio.half : Ratio := ⟨1, 2, Nat.zero_lt_succ 1⟩

theorem ratio_division_obstruction_removed :
    Ratio.same (Ratio.scaleInt 2 Ratio.half) (Ratio.ofInt 1) := rfl

/-! ### 5.3 Cohomology: `Z3` Equal-Support Falsifier & Constructive IR-1 ≠ IR-2 Separation -/

inductive Z3 where | z0 | z1 | z2 deriving DecidableEq, Repr

def Z3.add : Z3 → Z3 → Z3
  | .z0, y   => y   | x,   .z0 => x
  | .z1, .z1 => .z2 | .z1, .z2 => .z0
  | .z2, .z1 => .z0 | .z2, .z2 => .z1

def Z3.neg : Z3 → Z3 | .z0 => .z0 | .z1 => .z2 | .z2 => .z1
def Z3.sub (x y : Z3) : Z3 := Z3.add x (Z3.neg y)

def d0Z3 (f : Idx3 → Z3) : Idx3 → Z3
  | .i0 => Z3.sub (f .i1) (f .i0)
  | .i1 => Z3.sub (f .i2) (f .i1)
  | .i2 => Z3.sub (f .i0) (f .i2)

def d1Z3 (ω : Idx3 → Z3) : Z3 := Z3.add (Z3.add (ω .i0) (ω .i1)) (ω .i2)
def IsExactZ3 (ω : Idx3 → Z3) : Prop := ∃ f : Idx3 → Z3, ∀ e : Idx3, d0Z3 f e = ω e

private theorem z3_cycle_cancel (a b c : Z3) :
    Z3.add (Z3.add (Z3.sub b a) (Z3.sub c b)) (Z3.sub a c) = .z0 := by
  cases a <;> cases b <;> cases c <;> rfl

theorem c3_d1_d0_zero (f : Idx3 → Z3) : d1Z3 (d0Z3 f) = .z0 :=
  z3_cycle_cancel (f .i0) (f .i1) (f .i2)

theorem exact_implies_closedZ3 {ω : Idx3 → Z3} (h : IsExactZ3 ω) : d1Z3 ω = .z0 := by
  rcases h with ⟨f, hf⟩
  change Z3.add (Z3.add (ω .i0) (ω .i1)) (ω .i2) = .z0
  rw [← hf .i0, ← hf .i1, ← hf .i2]
  exact c3_d1_d0_zero f

def omegaExact    : Idx3 → Z3 | .i0 => .z1 | .i1 => .z2 | .i2 => .z0
def omegaNonExact : Idx3 → Z3 | .i0 => .z1 | .i1 => .z1 | .i2 => .z0
def exactPot      : Idx3 → Z3 | .i0 => .z0 | .i1 => .z1 | .i2 => .z0

/-- Equal-support falsifier: `(1, 2, 0)` and `(1, 1, 0)` over `Z3` have IDENTICAL
    nonzero cut support `{i0, i1}`, yet the first is exact and the second is non-exact.
    Proves additive/coboundary structure is strictly richer than pure incidence support. -/
theorem equal_support_separates_exact_and_nonexact :
    (∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
    (omegaExact .i0 ≠ .z0) ∧
    IsExactZ3 omegaExact ∧
    ¬ IsExactZ3 omegaNonExact := by
  refine ⟨fun e => by cases e with
    | i0 => exact ⟨fun h => h, fun h => h⟩
    | i1 => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
    | i2 => exact ⟨fun h => h, fun h => h⟩,
    (fun h => by cases h),
    ⟨exactPot, fun e => by cases e <;> rfl⟩,
    fun h => by have hc := exact_implies_closedZ3 h; cases hc⟩

/-- Constructive 3-cycle over canonicalized `Diff` triples (`C0 := Diff × Diff × Diff`),
    proving IR-1 ≠ IR-2 (`ir1_does_not_determine_ir2`) with ZERO axioms. -/
abbrev CycleC0 := Diff × Diff × Diff
abbrev CycleC1 := Diff × Diff × Diff

def d0N (f : CycleC0) : CycleC1 :=
  (Diff.subN f.2.1 f.1, Diff.subN f.2.2 f.2.1, Diff.subN f.1 f.2.2)

def d0Ntwice (f : CycleC0) : CycleC1 :=
  let (e0, e1, e2) := d0N f
  (Diff.twiceN e0, Diff.twiceN e1, Diff.twiceN e2)

theorem diff_twiceN_inj (a b : Diff) :
    Diff.twiceN a = Diff.twiceN b ↔ a.normalize = b.normalize := by
  have rearr : ∀ x y : Nat, (x + x) + (y + y) = (x + y) + (x + y) := fun x y => by
    rw [Nat.add_assoc x x (y + y), ← Nat.add_assoc x y y, Nat.add_comm (x + y) y,
        ← Nat.add_assoc x y (x + y)]
  constructor
  · intro h
    have hsame : Diff.same (Diff.twice a) (Diff.twice b) :=
      (Diff.normalize_eq_iff (Diff.twice a) (Diff.twice b)).mp h
    change (a.pos + a.pos) + (b.neg + b.neg) = (b.pos + b.pos) + (a.neg + a.neg) at hsame
    rw [rearr a.pos b.neg, rearr b.pos a.neg] at hsame
    exact (Diff.normalize_eq_iff a b).mpr (nat_double_inj (a.pos + b.neg) (b.pos + a.neg) hsame)
  · intro h
    have hsame : Diff.same a b := (Diff.normalize_eq_iff a b).mp h
    apply (Diff.normalize_eq_iff (Diff.twice a) (Diff.twice b)).mpr
    change (a.pos + a.pos) + (b.neg + b.neg) = (b.pos + b.pos) + (a.neg + a.neg)
    rw [rearr a.pos b.neg, rearr b.pos a.neg, hsame]

theorem d0N_same_kernel_d0Ntwice (f g : CycleC0) :
    d0N f = d0N g ↔ d0Ntwice f = d0Ntwice g := by
  constructor
  · intro h
    unfold d0Ntwice
    rw [h]
  · intro h
    have h0 : Diff.twiceN (d0N f).1 = Diff.twiceN (d0N g).1 := congrArg Prod.fst h
    have h1 : Diff.twiceN (d0N f).2.1 = Diff.twiceN (d0N g).2.1 :=
      congrArg (fun p => p.2.1) h
    have h2 : Diff.twiceN (d0N f).2.2 = Diff.twiceN (d0N g).2.2 :=
      congrArg (fun p => p.2.2) h
    have e0 := (diff_twiceN_inj _ _).mp h0
    have e1 := (diff_twiceN_inj _ _).mp h1
    have e2 := (diff_twiceN_inj _ _).mp h2
    unfold d0N Diff.subN at e0 e1 e2
    rw [Diff.normalize_idem, Diff.normalize_idem] at e0
    rw [Diff.normalize_idem, Diff.normalize_idem] at e1
    rw [Diff.normalize_idem, Diff.normalize_idem] at e2
    exact Prod.ext e0 (Prod.ext e1 e2)

def cycleLiftF : CycleC0 := (Diff.zero, Diff.one, Diff.zero)
def cycleWitnessG : CycleC1 := d0N cycleLiftF

/-- IR-1 / IR-2 Separation Theorem (100% Constructive, Zero Axioms):
    `d0N` and `d0Ntwice` share identical IR-1 demand-factoring power for EVERY demand,
    yet `d0Ntwice` misses `cycleWitnessG = d0N cycleLiftF` in its image. -/
theorem ir1_does_not_determine_ir2 :
    (∀ (Q : Type) (need : CycleC0 → Q), Factors d0N need ↔ Factors d0Ntwice need) ∧
    (∃ g : CycleC1, (∃ f : CycleC0, d0N f = g) ∧ ¬ ∃ f : CycleC0, d0Ntwice f = g) := by
  refine ⟨fun Q need => ⟨?_, ?_⟩, ⟨cycleWitnessG, ⟨cycleLiftF, rfl⟩, ?_⟩⟩
  · rintro ⟨d, hd⟩
    refine ⟨fun e => d (Diff.halfN e.1, Diff.halfN e.2.1, Diff.halfN e.2.2), fun x => ?_⟩
    change d (Diff.halfN (Diff.twiceN (Diff.sub x.2.1 x.1).normalize),
              Diff.halfN (Diff.twiceN (Diff.sub x.2.2 x.2.1).normalize),
              Diff.halfN (Diff.twiceN (Diff.sub x.1 x.2.2).normalize)) = need x
    rw [Diff.halfN_twiceN_of_norm, Diff.halfN_twiceN_of_norm, Diff.halfN_twiceN_of_norm]
    exact hd x
  · rintro ⟨d', hd'⟩
    exact ⟨fun e => d' (Diff.twiceN e.1, Diff.twiceN e.2.1, Diff.twiceN e.2.2), hd'⟩
  · rintro ⟨f, hf⟩
    have h1 : Diff.twiceN (d0N f).1 = Diff.one := congrArg Prod.fst hf
    exact diff_division_obstruction ⟨(d0N f).1, h1⟩

/-! ### 5.4 Local Green / Global Red (3-Patch `I = 6`) & Coupled Soundness -/

inductive Patch3 where | p0 | p1 | p2 deriving DecidableEq, Repr
inductive Edge6 where | e01_0 | e01_1 | e12_1 | e12_2 | e20_2 | e20_0 deriving DecidableEq, Repr
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

def Vec3.l1 (v : Vec3) : Nat := v.x.natAbs + v.y.natAbs + v.z.natAbs

def patchUpper : Edge6 → Patch3
  | .e01_0 => .p0 | .e01_1 => .p1 | .e12_1 => .p1
  | .e12_2 => .p2 | .e20_2 => .p2 | .e20_0 => .p0

def patchDefect (e : Edge6) : Vec3 :=
  match patchUpper e with
  | .p0 => ⟨1, 0, 0⟩ | .p1 => ⟨0, 1, 0⟩ | .p2 => ⟨0, 0, 1⟩

def patchGlobalI : Nat :=
  (patchDefect .e01_0).l1 + (patchDefect .e01_1).l1 +
  (patchDefect .e12_1).l1 + (patchDefect .e12_2).l1 +
  (patchDefect .e20_2).l1 + (patchDefect .e20_0).l1

def delCoord : Patch3 → Vec3 → Int × Int
  | .p0, v => (v.y, v.z) | .p1, v => (v.x, v.z) | .p2, v => (v.x, v.y)

def l1Pair (p : Int × Int) : Nat := p.1.natAbs + p.2.natAbs

def patchLocalTally : Patch3 → Nat
  | .p0 => l1Pair (delCoord .p0 (patchDefect .e01_0)) + l1Pair (delCoord .p0 (patchDefect .e20_0))
  | .p1 => l1Pair (delCoord .p1 (patchDefect .e01_1)) + l1Pair (delCoord .p1 (patchDefect .e12_1))
  | .p2 => l1Pair (delCoord .p2 (patchDefect .e12_2)) + l1Pair (delCoord .p2 (patchDefect .e20_2))

theorem lggr_three_patch_all_green_global_red :
    (∀ e : Edge6, ∃ α : Patch3, patchUpper e = α) ∧
    (∀ α : Patch3, patchLocalTally α = 0) ∧
    patchGlobalI = 6 :=
  ⟨fun e => ⟨patchUpper e, rfl⟩, fun α => by cases α <;> rfl, rfl⟩

private theorem int_eq_zero_of_neg_natAbs_eq_zero (x : Int) (h : (-x).natAbs = 0) : x = 0 := by
  cases x with
  | ofNat n => cases n with | zero => rfl | succ _ => cases h
  | negSucc _ => cases h

structure CoupledSection where
  atX  : Int × Int
  atU1 : Int × Int
  atU2 : Int × Int
def coupledDefect (s : CoupledSection) : Int × Int := (-s.atX.1, -s.atX.2)
def coupledQ1 (v : Int × Int) : Int := v.2
def coupledQ2 (v : Int × Int) : Int := v.1
def coupledJ1 (s : CoupledSection) : Nat := (coupledQ1 (coupledDefect s)).natAbs
def coupledJ2 (s : CoupledSection) : Nat := (coupledQ2 (coupledDefect s)).natAbs
def coupledI  (s : CoupledSection) : Nat :=
  (coupledDefect s).1.natAbs + (coupledDefect s).2.natAbs +
  ((coupledDefect s).1.natAbs + (coupledDefect s).2.natAbs)

/-- Proposition 7.4.7-B (Coupled Soundness): Every edge has a nontrivial watcher kernel,
    yet shared-fiber coboundary coupling forces All-Green → `I(s) = 0 ∧ s.atX = (0, 0)`. -/
theorem coupled_two_edge_nontrivial_kernels_sound :
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ1 v = 0) ∧
    (∃ v : Int × Int, v ≠ (0, 0) ∧ coupledQ2 v = 0) ∧
    (∀ s : CoupledSection, coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = (0, 0)) := by
  refine ⟨⟨(1, 0), (fun h => by cases h), rfl⟩,
          ⟨(0, 1), (fun h => by cases h), rfl⟩, ?_⟩
  intro s h1 h2
  constructor
  · unfold coupledI coupledDefect
    change (-s.atX.fst).natAbs + (-s.atX.snd).natAbs +
           ((-s.atX.fst).natAbs + (-s.atX.snd).natAbs) = 0
    change (-s.atX.snd).natAbs = 0 at h1
    change (-s.atX.fst).natAbs = 0 at h2
    rw [h2, h1]
  · cases s with
    | mk atX u1 u2 =>
      cases atX with
      | mk a b =>
        have ha : a = 0 := int_eq_zero_of_neg_natAbs_eq_zero a h2
        have hb : b = 0 := int_eq_zero_of_neg_natAbs_eq_zero b h1
        rw [ha, hb]

end LiftForgetAndCohomology

/-! ============================================================================
    SECTION 6 : `Cohomology/LGGR → TOE` (`TOEV0` + PHYSICAL FENCES + FIREWALL)
    Relativistic path reunion, CHSH excess, odd-loop holonomy, noncommuting
    coupled operator, X/Z quantum order control, 5-class Loss audit,
    Two-end floor ≠ Nat-indexed Hilbert host, & Certificate ≠ Authority Firewall.
============================================================================ -/

namespace TOE

open _root_.Historical.MinusOneToTOE.One LiftForgetAndCohomology

/-! ### 6.1 Relativistic Path Reunion (`AlephCore.LocalCuts.reunion`) -/

def fits (a b : Int) : Prop :=
  ∃ start finish : Int, finish - start = a ∧ finish - start = b

theorem fits_implies_eq {a b : Int} (h : fits a b) : a = b := by
  rcases h with ⟨_, _, ha, hb⟩
  exact Eq.trans ha.symm hb

/-- Flat interval in units `c = 1`: paths `(5, 0)+(5, 0)` (proper time `5 + 5 = 10`)
    and `(5, 4)+(5, -4)` (proper time `3 + 3 = 6`) reunite spatially (`4 + (-4) = 0`)
    while obstructing any single shared clock interval (`¬ fits 10 6`). -/
theorem relativistic_path_reunion :
    (4 : Int) + (-4) = 0 ∧
    (3 : Int) * 3 + 4 * 4 = 5 * 5 ∧
    (3 : Int) * 3 + (-4) * (-4) = 5 * 5 ∧
    ¬ fits (5 + 5) (3 + 3) :=
  ⟨rfl, rfl, rfl, fun h => by
    have he : (10 : Nat) = 6 := Int.ofNat.inj (fits_implies_eq h)
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj he))))))⟩

/-! ### 6.2 Three-Channel Defect Coupling & Quantum X/Z Order Control (`AlephCore.TOEV0`) -/

/-- Exact scaled CHSH correlation table (`score = 70 > 50` classical bound, `< 70.71` Tsirelson). -/
def chshCorr : Bool → Bool → Int
  | true,  true  => -10
  | true,  false => 20
  | false, true  => 20
  | false, false => 20

def chshScore (e : Bool → Bool → Int) : Int :=
  e false false + e false true + e true false - e true true

structure Defect where
  elapsed : Int
  excess  : Int
  oddLoop : Bool
  deriving DecidableEq, Repr

def defects (a b : Int) (e : Bool → Bool → Int) (x y z : Bool) : Defect :=
  ⟨a - b, chshScore e - 50, x ^^ y ^^ z⟩

abbrev V2 := Int × Int
abbrev Op2 := V2 → V2

def negV (p : V2) : V2 := (-p.1, -p.2)
def seqOp (d : Defect) : Op2 := fun p => (p.1 + d.elapsed * p.2, p.2)
def ctxOp (d : Defect) : Op2 := fun p => (p.1, p.2 + d.excess * p.1)

def comm (f g : Op2) (p : V2) : V2 :=
  ((f (g p)).1 - (g (f p)).1, (f (g p)).2 - (g (f p)).2)

def mixed (d : Defect) (p : V2) : V2 :=
  let r := comm (seqOp d) (ctxOp d) p
  if d.oddLoop then negV r else r

def sampleDefect : Defect := defects 10 6 chshCorr true false false

/-- Coupled three-channel ablation controls:
    switching off elapsed time or contextual excess kills the commutator;
    switching off the odd-loop sign flips `(-80, 0)` to `(80, 0)`. -/
theorem toe_controls :
    mixed sampleDefect (1, 0) = (-80, 0) ∧
    mixed { sampleDefect with elapsed := 0 } (1, 0) = (0, 0) ∧
    mixed { sampleDefect with excess := 0 } (1, 0) = (0, 0) ∧
    mixed { sampleDefect with oddLoop := false } (1, 0) = (80, 0) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Fixed-order Pauli-like X/Z gates: `comm X Z (1,0) = (0,2)` and `XZ = -ZX`. -/
def xGate : Op2 := fun p => (p.2, p.1)
def zGate : Op2 := fun p => (p.1, -p.2)

theorem quantum_order_control :
    comm xGate zGate (1, 0) = (0, 2) ∧
    comm xGate xGate (1, 0) = (0, 0) ∧
    xGate (zGate (1, 0)) = negV (zGate (xGate (1, 0))) :=
  ⟨rfl, rfl, rfl⟩

/-! ### 6.3 Five-Class Loss Audit (`AlephCore.TOEV0.Loss`) -/

inductive Loss where
  | collision
  | unavailableDecoder
  | erasedRecord
  | phase
  | hiddenSuffix
  deriving DecidableEq, Repr

def lossObstruction : Loss → Prop
  | .collision          => ¬ Factors (fun _ : Bool => ()) (fun b : Bool => b)
  | .unavailableDecoder => ¬ Factors emptyReport emptyAnswer
  | .erasedRecord       => ∀ {α : Type} (x : α) (log : List α), (x :: log).tail = log
  | .phase              => ∀ u : Diff, Diff.addN u (Diff.negate u) = Diff.zero
  | .hiddenSuffix       => ¬ Factors (fun m : Bool × Bool => m.2) (fun m : Bool × Bool => m.1)

theorem loss_audit (k : Loss) : lossObstruction k := by
  cases k with
  | collision          => exact O_blocks_factors (a := false) (b := true) ⟨rfl, fun h => by cases h⟩
  | unavailableDecoder => exact empty_source_no_O_and_no_factors.2
  | erasedRecord       => exact fun _ _ => rfl
  | phase              => exact Diff.addN_negate_self
  | hiddenSuffix       =>
    exact O_blocks_factors (a := (false, false)) (b := (true, false)) ⟨rfl, fun h => by cases h⟩

/-! ### 6.4 Two-End Floor ≠ `Nat`-Indexed Hilbert / Continuum Host -/

structure Ends (X : Type) where
  swap     : X → X
  invol    : ∀ x, swap (swap x) = x
  free     : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

def boolEnds : Ends Bool where
  swap     := Bool.not
  invol    := fun b => by cases b <;> rfl
  free     := fun b => by cases b <;> intro h <;> cases h
  oneOrbit := ⟨false, fun b => by cases b; exact Or.inl rfl; exact Or.inr rfl⟩

def NatIndexed (X : Type) : Prop :=
  ∃ f : Nat → X, ∀ m n : Nat, f m = f n → m = n

/-- A two-end floor has only two points and therefore blocks any unpriced
    injection from `Nat` (stopping silent continuum / `L²` / Hilbert-space leaps). -/
theorem ends_not_nat_indexed {X : Type} (e : Ends X) : ¬ NatIndexed X := by
  rintro ⟨f, inj⟩
  rcases e.oneOrbit with ⟨a, cover⟩
  have n01 : f 0 ≠ f 1 := fun h => Nat.noConfusion (inj 0 1 h)
  have n02 : f 0 ≠ f 2 := fun h => Nat.noConfusion (inj 0 2 h)
  have n12 : f 1 ≠ f 2 := fun h => Nat.noConfusion (Nat.succ.inj (inj 1 2 h))
  cases cover (f 0) with
  | inl h0 =>
    cases cover (f 1) with
    | inl h1 => exact n01 (Eq.trans h0 h1.symm)
    | inr h1 =>
      cases cover (f 2) with
      | inl h2 => exact n02 (Eq.trans h0 h2.symm)
      | inr h2 => exact n12 (Eq.trans h1 h2.symm)
  | inr h0 =>
    cases cover (f 1) with
    | inr h1 => exact n01 (Eq.trans h0 h1.symm)
    | inl h1 =>
      cases cover (f 2) with
      | inl h2 => exact n12 (Eq.trans h1 h2.symm)
      | inr h2 => exact n02 (Eq.trans h0 h2.symm)

inductive HostRole where | onL2 | notISP | hilbertSpaceForm deriving DecidableEq, Repr

structure IndexedHost (role : HostRole) (X : Type) where
  coords          : Nat → X
  inj             : ∀ m n, coords m = coords n → m = n
  innerProduct    : X → X → Prop
  completeness    : Prop
  boundedOperator : (X → X) → Prop
  closedSubspace  : (X → Prop) → Prop

theorem ends_blocks_hilbert_hosts {X : Type} (e : Ends X) :
    ¬ Nonempty (IndexedHost .onL2 X) ∧
    ¬ Nonempty (IndexedHost .notISP X) ∧
    ¬ Nonempty (IndexedHost .hilbertSpaceForm X) :=
  ⟨fun ⟨h⟩ => ends_not_nat_indexed e ⟨h.coords, h.inj⟩,
   fun ⟨h⟩ => ends_not_nat_indexed e ⟨h.coords, h.inj⟩,
   fun ⟨h⟩ => ends_not_nat_indexed e ⟨h.coords, h.inj⟩⟩

/-! ### 6.5 Typed Physical Obligations & Certificate ≠ Authority Firewall -/

/-- Physical target domains require an explicit data-bearing `Obligation` bridge.
    There is deliberately NO default interpretation or instance. -/
inductive Target where
  | gr | qm | gravityDynamics | continuum | cosmology | consciousness
  deriving DecidableEq, Repr

structure Obligation (t : Target) (X Y : Type) (law : X → Y → Prop) where
  interpret : X → Y
  adequate  : ∀ x, law x (interpret x)

/-- Sovereign Authority Firewall: a certified verification bit does not determine
    or mint an external permission/authority bit. -/
structure Decision where
  certified : Bool
  permitted : Bool
  deriving DecidableEq, Repr

theorem certificate_gap : ¬ Factors Decision.certified Decision.permitted :=
  O_blocks_factors (a := ⟨true, false⟩) (b := ⟨true, true⟩) ⟨rfl, fun h => by cases h⟩

theorem open_fiber_supplies_no_authority :
    ¬ (∀ (OpenFiber Authority : Prop), OpenFiber → Authority) :=
  fun h => h True False trivial

end TOE

/-! ============================================================================
    SECTION 7 : GRAND SYNTHESIS AUDIT & ZERO-AXIOM CENSUS
    Single machine-checked conjunction spanning `? → MinusOne → One → Aleph →
    PrimitiveDifference → Lift/Forget → Cohomology/LGGR → TOE`.
============================================================================ -/

theorem grand_synthesis_audit :
    -- [0] ? (Sub-MinusOne): PreMark rigidity, Empty ≠ Mark, single-role no asymmetry
    ((SubMinusOne.Read Empty → False) ∧
      SubMinusOne.Mark ≠ SubMinusOne.EmptyCarrier ∧
      (∀ r : SubMinusOne.Read Bool, SubMinusOne.Natural r → r Bool Bool.not ≠ r Bool id)) ∧
    -- [1] MinusOne: F01 countermodel + single oriented witness + g3 non-transitivity
    ((MinusOne.Clash MinusOne.clashingSystem ⟨false, .adm⟩ ⟨false, .dem⟩ ∧
        ¬ MinusOne.Coherent MinusOne.clashingSystem) ∧
      (¬ MinusOne.LocusEq MinusOne.singleWitness.Glue ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
        MinusOne.HasHit MinusOne.singleWitness ⟨(), .adm⟩ ⟨(), .dem⟩ ∧
        ¬ MinusOne.HasHit MinusOne.singleWitness ⟨(), .dem⟩ ⟨(), .adm⟩) ∧
      (MinusOne.ExclusiveMiss MinusOne.g3System MinusOne.g3Loc10 MinusOne.g3Loc11 ∧
        MinusOne.ExclusiveMiss MinusOne.g3System MinusOne.g3Loc11 MinusOne.g3Loc12 ∧
        MinusOne.ExclusiveHit  MinusOne.g3System MinusOne.g3Loc10 MinusOne.g3Loc12)) ∧
    -- [2] MinusOne → One: Exact functorial bridge + scope/auth obstruction + Lawvere split
    ((∀ (π q : Bool → Bool),
        (∃ qp : MinusOne.Port (Bool × Bool), AlephCore.BitDem qp ∧
          MinusOne.PrimitiveProjectionObstruction (AlephCore.bitConfrontation π q) AlephCore.BitRep qp) ↔
        ∃ a b : Bool, AlephCore.KernelO π q a b) ∧
      ¬ AlephCore.Factors AlephCore.contentOnly AlephCore.scopeOf ∧
      ¬ AlephCore.Factors AlephCore.selfReceipt AlephCore.toyValid ∧
      (AlephCore.MissingImage (fun _ _ : Bool => false) (fun _ => true) ∧
        ¬ AlephCore.ProjectionObstruction (fun g : Bool → Bool => g) (fun g => g false)) ∧
      ((∀ g : Bool → Unit, ¬ AlephCore.MissingImage (fun _ _ : Bool => ()) g) ∧
        AlephCore.ProjectionObstruction (fun _ : Bool => ()) (fun b : Bool => b))) ∧
    -- [3] One → Aleph: Constructive pigeonhole + ProductLoss + Erasure unfounded cycle
    ((∀ f : Fin 3 → Fin 2, ∃ i j : Fin 3, i ≠ j ∧ f i = f j) ∧
      ¬ AlephCore.Factors (fun s : Nat × Nat × Nat => (Aleph.dot3 (1, 1, 0) s, Aleph.dot3 (1, 0, 1) s))
                    (fun s => Aleph.dot3 (Aleph.mul3 (1, 1, 0) (1, 0, 1)) s) ∧
      ¬ Aleph.Cl Aleph.loopRule Aleph.onlyRule ()) ∧
    -- [4] Aleph → PrimitiveDifference: singleWitness initiality + WLEM/DNE prices + LU loss
    (PrimitiveDifference.Initial PrimitiveDifference.singleWitnessPtd ∧
      PrimitiveDifference.Initial PrimitiveDifference.d2 ∧
      ¬ Nonempty (PrimitiveDifference.Hom PrimitiveDifference.s2 PrimitiveDifference.d2) ∧
      ((∀ (X R : Type) (O : PrimitiveDifference.DiffObs X R),
          PrimitiveDifference.Cotrans (PrimitiveDifference.obsApart O)) ↔
        PrimitiveDifference.WLEM) ∧
      ((∀ (X R : Type) (O : PrimitiveDifference.DiffObs X R),
          PrimitiveDifference.StableObs O) ↔
        PrimitiveDifference.DNE) ∧
      PrimitiveDifference.obsId.delta false true ≠ PrimitiveDifference.obsDouble.delta false true) ∧
    -- [5] Lift/Forget → Arithmetic → Cohomology/LGGR: NF + Tally/Diff/Ratio + Z3 + IR-1≠IR-2 + LGGR
    ((∀ u v : List LiftForgetAndCohomology.Op,
        LiftForgetAndCohomology.norm u = LiftForgetAndCohomology.norm v ↔
        ∀ (Y : Type) (l f : Y → Y), (∀ x, f (l x) = x) →
          ∀ x, LiftForgetAndCohomology.eval l f u x = LiftForgetAndCohomology.eval l f v x) ∧
      (¬ ∃ x : LiftForgetAndCohomology.Tally, LiftForgetAndCohomology.Tally.add x (.next .zero) = .zero) ∧
      (¬ ∃ x : LiftForgetAndCohomology.Diff, LiftForgetAndCohomology.Diff.twiceN x = LiftForgetAndCohomology.Diff.one) ∧
      LiftForgetAndCohomology.Ratio.same
        (LiftForgetAndCohomology.Ratio.scaleInt 2 LiftForgetAndCohomology.Ratio.half)
        (LiftForgetAndCohomology.Ratio.ofInt 1) ∧
      (LiftForgetAndCohomology.IsExactZ3 LiftForgetAndCohomology.omegaExact ∧
        ¬ LiftForgetAndCohomology.IsExactZ3 LiftForgetAndCohomology.omegaNonExact) ∧
      ((∀ (Q : Type) (need : LiftForgetAndCohomology.CycleC0 → Q),
          AlephCore.Factors LiftForgetAndCohomology.d0N need ↔
          AlephCore.Factors LiftForgetAndCohomology.d0Ntwice need) ∧
        (∃ g : LiftForgetAndCohomology.CycleC1,
          (∃ f, LiftForgetAndCohomology.d0N f = g) ∧
          ¬ ∃ f, LiftForgetAndCohomology.d0Ntwice f = g)) ∧
      ((∀ α : LiftForgetAndCohomology.Patch3, LiftForgetAndCohomology.patchLocalTally α = 0) ∧
        LiftForgetAndCohomology.patchGlobalI = 6) ∧
      (∀ s : LiftForgetAndCohomology.CoupledSection,
        LiftForgetAndCohomology.coupledJ1 s = 0 →
        LiftForgetAndCohomology.coupledJ2 s = 0 →
        LiftForgetAndCohomology.coupledI s = 0 ∧ s.atX = (0, 0))) ∧
    -- [6] TOE + Fences: Reunion + CHSH/Odd-Loop Commutator + X/Z + 5 Losses + No Hilbert Leap + Firewall
    (¬ TOE.fits (5 + 5) (3 + 3) ∧
      TOE.mixed TOE.sampleDefect (1, 0) = (-80, 0) ∧
      TOE.xGate (TOE.zGate (1, 0)) = TOE.negV (TOE.zGate (TOE.xGate (1, 0))) ∧
      (∀ k : TOE.Loss, TOE.lossObstruction k) ∧
      ¬ TOE.NatIndexed Bool ∧
      ¬ AlephCore.Factors TOE.Decision.certified TOE.Decision.permitted ∧
      ¬ (∀ (OpenFiber Authority : Prop), OpenFiber → Authority)) :=
  ⟨⟨SubMinusOne.no_empty_reader, SubMinusOne.mark_ne_empty, SubMinusOne.no_anonymous_choice⟩,
   ⟨MinusOne.incoherent_self_clash_spoofs_raw_collision,
    MinusOne.single_oriented_witness_consistent,
    MinusOne.g3_not_transitive⟩,
   ⟨fun π q => AlephCore.bitConfrontation_obstruction_iff_kernelO π q,
    AlephCore.scope_not_decodable,
    AlephCore.self_receipt_blocks_authorization,
    AlephCore.missing_image_without_projection_obstruction,
    AlephCore.projection_obstruction_without_missing_image⟩,
   ⟨Aleph.fin_pigeonhole,
    Aleph.productLoss.2.2.2.2.2,
    Aleph.erasure_cycle_unfounded⟩,
   ⟨PrimitiveDifference.singleWitnessPtd_initial,
    PrimitiveDifference.d2_initial,
    PrimitiveDifference.s2_no_hom_to_d2,
    PrimitiveDifference.cotrans_schema_iff_wlem,
    PrimitiveDifference.stability_schema_iff_dne,
    PrimitiveDifference.LU_not_injective.2⟩,
   ⟨LiftForgetAndCohomology.lf_allModels,
    LiftForgetAndCohomology.tally_subtraction_obstruction,
    LiftForgetAndCohomology.diff_division_obstruction,
    LiftForgetAndCohomology.ratio_division_obstruction_removed,
    ⟨LiftForgetAndCohomology.equal_support_separates_exact_and_nonexact.2.2.1,
     LiftForgetAndCohomology.equal_support_separates_exact_and_nonexact.2.2.2⟩,
    LiftForgetAndCohomology.ir1_does_not_determine_ir2,
    ⟨LiftForgetAndCohomology.lggr_three_patch_all_green_global_red.2.1,
     LiftForgetAndCohomology.lggr_three_patch_all_green_global_red.2.2⟩,
    LiftForgetAndCohomology.coupled_two_edge_nontrivial_kernels_sound.2.2⟩,
   ⟨TOE.relativistic_path_reunion.2.2.2,
    TOE.toe_controls.1,
    TOE.quantum_order_control.2.2,
    TOE.loss_audit,
    TOE.ends_not_nat_indexed TOE.boolEnds,
    TOE.certificate_gap,
    TOE.open_fiber_supplies_no_authority⟩⟩

/-! ### Complete Zero-Axiom Census (every declaration must report: `does not depend on any axioms`) -/

#print axioms SubMinusOne.premark_representation
#print axioms SubMinusOne.no_anonymous_choice
#print axioms MinusOne.primitive_obstruction_forces_distinct_loci
#print axioms MinusOne.ablation_no_tok
#print axioms MinusOne.ablation_single_role
#print axioms MinusOne.ablation_no_polarity
#print axioms MinusOne.ablation_no_glue
#print axioms MinusOne.canonical_sound_and_complete
#print axioms MinusOne.confrontation_representation_unique
#print axioms MinusOne.confrontation_lawvere_missing_image
#print axioms AlephCore.bitConfrontation_obstruction_iff_kernelO
#print axioms AlephCore.bridge_decidable_rep_iff
#print axioms AlephCore.constant_report_induces_projection_obstruction
#print axioms AlephCore.magmoidal_lawvere_fixed_point
#print axioms Aleph.mergeFeasible
#print axioms Aleph.refusal_blocks_merge
#print axioms Aleph.fin_pigeonhole
#print axioms Aleph.counting_obstruction_at_stage
#print axioms Aleph.productLoss
#print axioms Aleph.erasure_completion
#print axioms PrimitiveDifference.singleWitnessPtd_initial
#print axioms PrimitiveDifference.cotrans_schema_iff_wlem
#print axioms PrimitiveDifference.stability_schema_iff_dne
#print axioms LiftForgetAndCohomology.lf_allModels
#print axioms LiftForgetAndCohomology.equal_support_separates_exact_and_nonexact
#print axioms LiftForgetAndCohomology.ir1_does_not_determine_ir2
#print axioms LiftForgetAndCohomology.lggr_three_patch_all_green_global_red
#print axioms LiftForgetAndCohomology.coupled_two_edge_nontrivial_kernels_sound
#print axioms TOE.relativistic_path_reunion
#print axioms TOE.toe_controls
#print axioms TOE.quantum_order_control
#print axioms TOE.loss_audit
#print axioms TOE.ends_blocks_hilbert_hosts
#print axioms TOE.certificate_gap
#print axioms grand_synthesis_audit

end MinusOneToTOE

/-! Finite checks from the research appendix and the two action tests. -/
namespace Research

open MinusOneToTOE.MinusOne

/-- One row for each assignment to 01, 10, 02, 20, 12 and 21.
An absent token is distinct from an exhibited miss. -/
abbrev Cell := Option Polarity
structure Row where
  a : Cell
  b : Cell
  c : Cell
  d : Cell
  e : Cell
  f : Cell

def cells : List Cell := [none, some .hit, some .miss]

def rows : List Row :=
  cells.flatMap fun a => cells.flatMap fun b => cells.flatMap fun c =>
  cells.flatMap fun d => cells.flatMap fun e => cells.map fun f => ⟨a,b,c,d,e,f⟩

def opposite (a b : Cell) : Bool := decide (a.map Polarity.flip = b)

def skew (r : Row) : Bool :=
  opposite r.a r.b && opposite r.c r.d && opposite r.e r.f

def disjoint (out₁ out₂ in₁ in₂ : Cell) : Bool :=
  (out₁.isNone && out₂.isNone) || (in₁.isNone && in₂.isNone)

def noChain (r : Row) : Bool :=
  disjoint r.a r.c r.b r.d && disjoint r.b r.e r.a r.f && disjoint r.d r.f r.c r.e

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem incidence_counts :
    rows.length = 729 ∧ rows.countP skew = 27 ∧ rows.countP noChain = 37 :=
  ⟨rfl, rfl, rfl⟩

/-- Multiplication of reduced words L^m F^n under the single cancellation FL = 1. -/
def product (x y : Nat × Nat) : Nat × Nat :=
  let k := min x.2 y.1
  (x.1 + y.1 - k, x.2 + y.2 - k)

theorem bicyclic_control :
    product (0,1) (1,0) = (0,0) ∧ product (1,0) (0,1) = (1,1) ∧
    product (1,1) (1,1) = (1,1) ∧ ((1,1) : Nat × Nat) ≠ (0,0) :=
  ⟨rfl, rfl, rfl, fun h => by cases h⟩

/-- Non-compositionality of demand-relative minimization.
The two individual bits distinguish a pair that their parity merges. -/
theorem kernel_inclusion {X Y Z : Type} (q : X → Y) (g : Y → Z) (x y : X)
    (h : q x = q y) : g (q x) = g (q y) := congrArg g h

theorem xor_strict :
    (false, false) ≠ (true, true) ∧ (false ^^ false) = (true ^^ true) ∧
    (false ^^ false) ≠ (false ^^ true) :=
  ⟨(fun h => by cases h), rfl, fun h => by cases h⟩

theorem translation_and_inversion (x : Bool) :
    (x ^^ true) ≠ x ∧ (x ^^ x) = false := by
  cases x <;> exact ⟨(fun h => by cases h), rfl⟩

#print axioms incidence_counts
#print axioms bicyclic_control
#print axioms kernel_inclusion
#print axioms xor_strict
#print axioms translation_and_inversion
end Research

/-! Target 1. A decoder and extraction of a collision require separate arguments. -/
namespace Target1Factoring

open _root_.Historical.MinusOneToTOE.One

variable {X R Q : Type} {π : X → R} {q : X → Q}

theorem decoder_of_section (s : R → X) (hs : ∀ r, π (s r) = r)
    (hc : FiberConstant π q) : Factors π q :=
  ⟨fun r => q (s r), fun x => hc _ _ (hs (π x))⟩

def Collision (π : X → R) (q : X → Q) := ∃ a b, KernelO π q a b

theorem failure_with_section [DecidableEq Q] (s : R → X) (hs : ∀ r, π (s r) = r)
    (h : ¬ Factors π q) : ¬¬ Collision π q := by
  intro no
  apply h
  apply decoder_of_section s hs
  intro a b hab
  exact Decidable.byContradiction fun ne => no ⟨a,b,hab,ne⟩

/-- A finite search can supply the decision for the entire collision predicate. -/
theorem decidable_collision [DecidableEq Q] [Decidable (Collision π q)]
    (s : R → X) (hs : ∀ r, π (s r) = r) (h : ¬ Factors π q) : Collision π q :=
  Decidable.byContradiction (failure_with_section s hs h)

def Markov : Prop :=
  ∀ (p : Nat → Prop) [DecidablePred p], (¬¬ ∃ n, p n) → ∃ n, p n

def Extract : Prop :=
  ∀ (A B : Type) [DecidableEq A] [DecidableEq B] (u : Nat → A) (v : Nat → B),
    (¬¬ Collision u v) → Collision u v

private def search (P : Nat → Prop) [DecidablePred P] :
    (n : Nat) → Decidable (∃ i, i < n ∧ P i)
  | 0 => isFalse fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h
  | n+1 =>
    if hn : P n then isTrue ⟨n, Nat.lt_succ_self n, hn⟩
    else match search P n with
      | isTrue h => isTrue (h.elim fun i hi => ⟨i, Nat.lt_succ_of_lt hi.1, hi.2⟩)
      | isFalse no => isFalse fun ⟨i,hi,hp⟩ =>
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (fun lt => no ⟨i,lt,hp⟩) (fun eq => hn (eq ▸ hp))

/-- A bounded square of pairs gives a decidable one-parameter search. -/
theorem markov_iff_extract : Markov ↔ Extract := by
  constructor
  · intro mp A B _ _ u v h
    let P (n : Nat) := ∃ a, a < n ∧ ∃ b, b < n ∧ (u a = u b ∧ v a ≠ v b)
    haveI : DecidablePred P := fun n =>
      letI : DecidablePred (fun a => ∃ b, b < n ∧ (u a = u b ∧ v a ≠ v b)) :=
        fun a => search (fun b => u a = u b ∧ v a ≠ v b) n
      search (fun a => ∃ b, b < n ∧ (u a = u b ∧ v a ≠ v b)) n
    have hP : ¬¬ ∃ n, P n := by
      intro no
      apply h
      rintro ⟨a,b,e,ne⟩
      exact no ⟨a+b+1, a, Nat.lt_succ_of_le (Nat.le_add_right a b),
        b, Nat.lt_succ_of_le (Nat.le_add_left b a), e, ne⟩
    obtain ⟨_,a,_,b,_,e,ne⟩ := mp P hP
    exact ⟨a,b,e,ne⟩
  · intro ext p inst h
    let bit : Nat → Bool
      | 0 => false
      | n+1 => decide (p n)
    have hit (i : Nat) (hi : bit i ≠ false) : ∃ n, p n := by
      cases i with
      | zero => exact False.elim (hi rfl)
      | succ n =>
        by_cases hn : p n
        · exact ⟨n,hn⟩
        · exact False.elim (hi (decide_eq_false hn))
    have hC : ¬¬ Collision (fun _ : Nat => ()) bit := by
      intro no
      apply h
      rintro ⟨n,hn⟩
      apply no
      exact ⟨n+1,0,rfl,fun e => Bool.noConfusion ((decide_eq_true hn).symm.trans e)⟩
    obtain ⟨a,b,_,hne⟩ := ext Unit Bool (fun _ => ()) bit hC
    by_cases ha : bit a = false
    · exact hit b (fun hb => hne (ha.trans hb.symm))
    · exact hit a ha

#print axioms decoder_of_section
#print axioms decidable_collision
#print axioms markov_iff_extract
end Target1Factoring

/-! Target 2. Universal extension, preservation and the intermediate object. -/
namespace Target2Contracts

variable {A B : Type}

def Preserves (f : A → B) := ∀ x y, f x = f y → x = y

/-- Record each verdict independently, including failures. -/
structure Receipt (demand : Prop) (f : A → B) where
  resolved : Decidable demand
  preserved : Decidable (Preserves f)

def Receipt.bits {demand : Prop} {f : A → B} (r : Receipt demand f) : Bool × Bool :=
  (@decide demand r.resolved, @decide (Preserves f) r.preserved)

/-- The permitted probes include the unit. Every probe must extend along it.
Only the existence part of a reflection is needed for the separation test. -/
def Extends (η : A → B) (probe : (T : Type) → (A → T) → Prop) :=
  probe B η ∧ ∀ (T : Type) (f : A → T), probe T f →
    ∃ g : B → T, ∀ x, g (η x) = f x

theorem preservation_iff_separation {η : A → B} {probe : (T : Type) → (A → T) → Prop}
    (h : Extends η probe) :
    Preserves η ↔ ∀ x y, (∀ (T : Type) (f : A → T), probe T f → f x = f y) → x = y := by
  constructor
  · exact fun hp x y he => hp x y (he B η h.1)
  · intro sep x y e
    apply sep x y
    intro T f hf
    obtain ⟨g,hg⟩ := h.2 T f hf
    exact (hg x).symm.trans ((congrArg g e).trans (hg y))

theorem retraction_preserves (η : A → B) (r : B → A) (h : ∀ x, r (η x) = x) :
    Preserves η := fun x y e => (h x).symm.trans ((congrArg r e).trans (h y))

/-- A contract can be represented by the projection from its solutions. -/
theorem solution_lift (C : A → Prop) (x : A) :
    (∃ s : Subtype C, s.val = x) ↔ C x :=
  ⟨fun ⟨s,e⟩ => e ▸ s.property, fun h => ⟨⟨x,h⟩,rfl⟩⟩

def Onto (f : A → B) := ∀ y, ∃ x, f x = y

theorem image_factorization (f : A → B) :
    ∃ (I : Type) (e : A → I) (m : I → B), Onto e ∧ Preserves m ∧ ∀ a, m (e a) = f a := by
  refine ⟨{ b : B // ∃ a, f a = b }, fun a => ⟨f a, a, rfl⟩, Subtype.val, ?_, ?_, fun _ => rfl⟩
  · rintro ⟨b,a,rfl⟩
    exact ⟨a,rfl⟩
  · exact fun _ _ h => Subtype.ext h

def TwoDistinct (I : Type) := ∃ x y : I, x ≠ y

/-- Both endpoints have two elements. Every surjection followed by an injection
representing this constant map must pass through a subsingleton. -/
theorem intermediate_contract_fails :
    TwoDistinct Bool ∧ ¬ ∃ (I : Type) (e : Bool → I) (m : I → Bool),
      TwoDistinct I ∧ Onto e ∧ Preserves m ∧ ∀ a, m (e a) = false := by
  refine ⟨⟨false,true,by decide⟩, ?_⟩
  rintro ⟨I,e,m,⟨x,y,ne⟩,surj,inj,h⟩
  obtain ⟨a,rfl⟩ := surj x
  obtain ⟨b,rfl⟩ := surj y
  exact ne (inj _ _ ((h a).trans (h b).symm))

#print axioms preservation_iff_separation
#print axioms retraction_preserves
#print axioms solution_lift
#print axioms image_factorization
#print axioms intermediate_contract_fails
end Target2Contracts

/-! Target 3. Retractions, graph quotients and competing reductions of Z/6. -/

namespace Target3ConfluenceBoundary

/-! ## 0. Shared Spine: Factoring and Kernel Obstruction -/

/-- IR-1 factoring demand: `need` factors through report `π`. -/
def Factors {X R Q : Type} (π : X → R) (need : X → Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (π x) = need x

/-- Kernel collision witness: equal report, unequal demand. -/
def KernelO {X R Q : Type} (π : X → R) (need : X → Q) (a b : X) : Prop :=
  π a = π b ∧ need a ≠ need b

/-- Spine lemma: any kernel collision blocks factoring. -/
theorem O_blocks_factors {X R Q : Type} {π : X → R} {need : X → Q} {a b : X}
    (h : KernelO π need a b) : ¬ Factors π need := by
  intro hF
  cases hF with
  | intro d hd =>
    apply h.2
    exact Eq.trans (Eq.symm (hd a)) (Eq.trans (congrArg d h.1) (hd b))

/-- Surjectivity (codomain-level `no_dup`). -/
def Surj {A B : Type} (f : A → B) : Prop :=
  ∀ b : B, ∃ a : A, f a = b

/-- Injectivity. -/
def Inj {A B : Type} (f : A → B) : Prop :=
  ∀ x y : A, f x = f y → x = y

/-! ## 1. Proof 1: Residual-Inverse Fixpoint Law (Theorem 2.1) -/

def InImage {A B : Type} (u : A → B) (y : B) : Prop :=
  ∃ x : A, u x = y

def IsFix {B : Type} (e : B → B) (y : B) : Prop :=
  e y = y

/-- Idempotence of the residual projector `e := u ∘ r`. -/
theorem residual_projector_idempotent {R₁ R₂ : Type}
    (u : R₁ → R₂) (r : R₂ → R₁) (hru : ∀ x, r (u x) = x) (y : R₂) :
    u (r (u (r y))) = u (r y) :=
  congrArg u (hru (r y))

/-- Any left-invertible transition is injective. -/
theorem residual_injective {R₁ R₂ : Type}
    (u : R₁ → R₂) (r : R₂ → R₁) (hru : ∀ x, r (u x) = x) :
    Inj u := by
  intro x₁ x₂ h
  exact Eq.trans (Eq.symm (hru x₁)) (Eq.trans (congrArg r h) (hru x₂))

/-- Every left-invertible transition preserves all IR-1 factoring demands. -/
theorem residual_preserves_ir1 {X R₁ R₂ Q : Type}
    (π : X → R₁) (need : X → Q)
    (u : R₁ → R₂) (r : R₂ → R₁) (hru : ∀ x, r (u x) = x) :
    Factors π need ↔ Factors (fun x => u (π x)) need := by
  constructor
  · intro hF
    cases hF with
    | intro d hd =>
      exact ⟨fun y => d (r y), fun x => Eq.trans (congrArg d (hru (π x))) (hd x)⟩
  · intro hF
    cases hF with
    | intro d hd =>
      exact ⟨fun a => d (u a), hd⟩

/-- Theorem 2.1: Under `r ∘ u = id`, `im(u) = Fix(u ∘ r)` constructively. -/
theorem residual_fixpoint_eq_image {R₁ R₂ : Type}
    (u : R₁ → R₂) (r : R₂ → R₁) (hru : ∀ x, r (u x) = x) (y : R₂) :
    InImage u y ↔ IsFix (fun z => u (r z)) y := by
  constructor
  · intro hIm
    cases hIm with
    | intro x hx =>
      exact Eq.trans (congrArg u (Eq.trans (congrArg r (Eq.symm hx)) (hru x))) hx
  · intro hFix
    exact ⟨r y, hFix⟩

/-- Corollary (`lf_loss` / IR-2a defect characterization):
    `y ∉ im(u)` iff `(y, u (r y))` is a `KernelO` collision for `r` against `id`. -/
theorem missing_image_iff_residual_kernelO {R₁ R₂ : Type}
    (u : R₁ → R₂) (r : R₂ → R₁) (hru : ∀ x, r (u x) = x) (y : R₂) :
    ¬ InImage u y ↔ KernelO r (fun z => z) y (u (r y)) := by
  constructor
  · intro hNotIm
    refine ⟨Eq.symm (hru (r y)), ?_⟩
    intro hEq
    exact hNotIm ((residual_fixpoint_eq_image u r hru y).mpr (Eq.symm hEq))
  · intro hK hIm
    apply hK.2
    exact Eq.symm ((residual_fixpoint_eq_image u r hru y).mp hIm)

/-- Exact bicyclic-to-invertible collapse condition:
    `u` preserves all IR-2a image demands iff `u ∘ r = id`. -/
theorem residual_surj_iff_bicyclic_collapse {R₁ R₂ : Type}
    (u : R₁ → R₂) (r : R₂ → R₁) (hru : ∀ x, r (u x) = x) :
    Surj u ↔ (∀ y, u (r y) = y) := by
  constructor
  · intro hSurj y
    exact (residual_fixpoint_eq_image u r hru y).mp (hSurj y)
  · intro hInv y
    exact (residual_fixpoint_eq_image u r hru y).mpr (hInv y)

/-! ## 2. Proof 2: CM-1 Non-Confluence & Universal Two-Way C4 Repair -/

/-- Symmetric closure `R_sym` of a directed relation `E`. -/
def symCl {V : Type} (E : V → V → Prop) (x y : V) : Prop :=
  E x y ∨ E y x

/-- Quotient (pushed-forward) edge relation along `π : V → W`. -/
def pushRel {V W : Type} (π : V → W) (E : V → V → Prop) (u v : W) : Prop :=
  ∃ a b : V, π a = u ∧ π b = v ∧ E a b

/-- Forward bisimulation (tracks IR-1 labels and outgoing edges only). -/
structure IsFwdBisim {V Q : Type} (E : V → V → Prop) (q : V → Q) (R : V → V → Prop) : Prop where
  refl  : ∀ x, R x x
  symm  : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  label : ∀ {x y}, R x y → q x = q y
  fwd   : ∀ {x y x'}, R x y → E x x' → ∃ y', E y y' ∧ R x' y'

/-- Two-way bisimulation (tracks IR-1 outgoing AND IR-2 incoming edges). -/
structure IsTwowayBisim {V Q : Type} (E : V → V → Prop) (q : V → Q) (R : V → V → Prop) : Prop
    extends IsFwdBisim E q R where
  bwd : ∀ {x y x'}, R x y → E x' x → ∃ y', E y' y ∧ R x' y'

/-- Greatest forward bisimulation equivalence (`Q_fwd`). -/
def FwdBisimEq {V Q : Type} (E : V → V → Prop) (q : V → Q) (x y : V) : Prop :=
  ∃ R : V → V → Prop, IsFwdBisim E q R ∧ R x y

/-- Greatest two-way bisimulation equivalence (`Q_2way`). -/
def TwowayBisimEq {V Q : Type} (E : V → V → Prop) (q : V → Q) (x y : V) : Prop :=
  ∃ R : V → V → Prop, IsTwowayBisim E q R ∧ R x y

/-- Transitive closure of the union of two relations (used to prove `FwdBisimEq` transitive). -/
inductive UnionCl {V : Type} (R₁ R₂ : V → V → Prop) : V → V → Prop where
  | inl   : ∀ {x y}, R₁ x y → UnionCl R₁ R₂ x y
  | inr   : ∀ {x y}, R₂ x y → UnionCl R₁ R₂ x y
  | trans : ∀ {x y z}, UnionCl R₁ R₂ x y → UnionCl R₁ R₂ y z → UnionCl R₁ R₂ x z

private theorem unionCl_fwd {V Q : Type} {E : V → V → Prop} {q : V → Q}
    {R₁ R₂ : V → V → Prop}
    (h₁ : IsFwdBisim E q R₁) (h₂ : IsFwdBisim E q R₂)
    {x y : V} (h : UnionCl R₁ R₂ x y) :
    ∀ {x' : V}, E x x' → ∃ y', E y y' ∧ UnionCl R₁ R₂ x' y' := by
  induction h with
  | inl hxy =>
    intro x' hE
    cases h₁.fwd hxy hE with
    | intro y' hy' => exact ⟨y', hy'.1, UnionCl.inl hy'.2⟩
  | inr hxy =>
    intro x' hE
    cases h₂.fwd hxy hE with
    | intro y' hy' => exact ⟨y', hy'.1, UnionCl.inr hy'.2⟩
  | trans _ _ ih₁ ih₂ =>
    intro x' hE
    cases ih₁ hE with
    | intro z' hz' =>
      cases ih₂ hz'.1 with
      | intro y' hy' => exact ⟨y', hy'.1, UnionCl.trans hz'.2 hy'.2⟩

theorem unionCl_isFwdBisim {V Q : Type} {E : V → V → Prop} {q : V → Q}
    {R₁ R₂ : V → V → Prop}
    (h₁ : IsFwdBisim E q R₁) (h₂ : IsFwdBisim E q R₂) :
    IsFwdBisim E q (UnionCl R₁ R₂) where
  refl x := UnionCl.inl (h₁.refl x)
  symm := by
    intro x y h
    induction h with
    | inl hxy => exact UnionCl.inl (h₁.symm hxy)
    | inr hxy => exact UnionCl.inr (h₂.symm hxy)
    | trans _ _ ih₁ ih₂ => exact UnionCl.trans ih₂ ih₁
  trans hxy hyz := UnionCl.trans hxy hyz
  label := by
    intro x y h
    induction h with
    | inl hxy => exact h₁.label hxy
    | inr hxy => exact h₂.label hxy
    | trans _ _ ih₁ ih₂ => exact Eq.trans ih₁ ih₂
  fwd h hE := unionCl_fwd h₁ h₂ h hE

theorem eq_isFwdBisim {V Q : Type} (E : V → V → Prop) (q : V → Q) :
    IsFwdBisim E q Eq where
  refl _ := rfl
  symm h := Eq.symm h
  trans h₁ h₂ := Eq.trans h₁ h₂
  label h := congrArg q h
  fwd := by
    intro x y x' h hE
    cases h
    exact ⟨x', hE, rfl⟩

theorem fwdBisimEq_isFwdBisim {V Q : Type} (E : V → V → Prop) (q : V → Q) :
    IsFwdBisim E q (FwdBisimEq E q) where
  refl x := ⟨Eq, eq_isFwdBisim E q, rfl⟩
  symm := by
    intro x y h
    cases h with
    | intro R hR => exact ⟨R, hR.1, hR.1.symm hR.2⟩
  trans := by
    intro x y z h₁ h₂
    cases h₁ with
    | intro R₁ hR₁ =>
      cases h₂ with
      | intro R₂ hR₂ =>
        exact ⟨UnionCl R₁ R₂, unionCl_isFwdBisim hR₁.1 hR₂.1,
               UnionCl.trans (UnionCl.inl hR₁.2) (UnionCl.inr hR₂.2)⟩
  label := by
    intro x y h
    cases h with
    | intro R hR => exact hR.1.label hR.2
  fwd := by
    intro x y x' h hE
    cases h with
    | intro R hR =>
      cases hR.1.fwd hR.2 hE with
      | intro y' hy' => exact ⟨y', hy'.1, ⟨R, hR.1, hy'.2⟩⟩

/-- Key C4 lifting lemma: any two-way bisimulation on `E` lifts to `symCl E`. -/
theorem twoway_is_sym_bisim {V Q : Type} {E : V → V → Prop} {q : V → Q}
    {R : V → V → Prop} (hR : IsTwowayBisim E q R) :
    IsFwdBisim (symCl E) q R where
  refl := hR.refl
  symm := hR.symm
  trans := hR.trans
  label := hR.label
  fwd := by
    intro x y x' hxy hE
    cases hE with
    | inl hf =>
      cases hR.fwd hxy hf with
      | intro y' hy' => exact ⟨y', Or.inl hy'.1, hy'.2⟩
    | inr hb =>
      cases hR.bwd hxy hb with
      | intro y' hy' => exact ⟨y', Or.inr hy'.1, hy'.2⟩

theorem twoway_implies_symBisim {V Q : Type} {E : V → V → Prop} {q : V → Q}
    {x y : V} (h : TwowayBisimEq E q x y) :
    FwdBisimEq (symCl E) q x y := by
  cases h with
  | intro R hR => exact ⟨R, twoway_is_sym_bisim hR.1, hR.2⟩

/-- Concrete realization `(W, π, qW)` of a quotient by `Eqv` (no `Quot.sound`). -/
structure RealizesQuot {V W Q : Type} (Eqv : V → V → Prop) (q : V → Q)
    (π : V → W) (qW : W → Q) : Prop where
  surj    : Surj π
  ker_iff : ∀ x y : V, π x = π y ↔ Eqv x y
  label   : ∀ x : V, qW (π x) = q x

/-- Universal C4 Repair Theorem (arbitrary graphs `V, E, q`, zero axioms):
    Under two-way bisimulation `Q_2way`, the two paths
    `Q_fwd(R_sym(Q_2way(G)))` and `Q_fwd(R_sym(G))` induce the exact same equivalence. -/
theorem twoway_bisim_sym_confluent {V W Q : Type}
    (E : V → V → Prop) (q : V → Q) (π : V → W) (qW : W → Q)
    (hQ : RealizesQuot (TwowayBisimEq E q) q π qW) (x y : V) :
    FwdBisimEq (symCl (pushRel π E)) qW (π x) (π y) ↔
    FwdBisimEq (symCl E) q x y := by
  constructor
  · intro h
    cases h with
    | intro RW hRW =>
      refine ⟨fun a b => RW (π a) (π b), ?_, hRW.2⟩
      refine
        { refl := fun a => hRW.1.refl (π a)
          symm := fun hab => hRW.1.symm hab
          trans := fun hab hbc => hRW.1.trans hab hbc
          label := fun {a b} hab =>
            Eq.trans (Eq.symm (hQ.label a)) (Eq.trans (hRW.1.label hab) (hQ.label b))
          fwd := ?_ }
      intro a b a' hab hE
      have hEW : symCl (pushRel π E) (π a) (π a') := by
        cases hE with
        | inl hf => exact Or.inl ⟨a, a', rfl, rfl, hf⟩
        | inr hb => exact Or.inr ⟨a', a, rfl, rfl, hb⟩
      cases hRW.1.fwd hab hEW with
      | intro v hv =>
        cases hv.1 with
        | inl hfW =>
          cases hfW with
          | intro b₀ hb₀ =>
            cases hb₀ with
            | intro b' hb' =>
              cases (hQ.ker_iff b₀ b).mp hb'.1 with
              | intro R2 hR2 =>
                cases hR2.1.fwd hR2.2 hb'.2.2 with
                | intro b'' hb'' =>
                  have hπ : π b'' = v :=
                    Eq.trans (Eq.symm ((hQ.ker_iff b' b'').mpr ⟨R2, hR2.1, hb''.2⟩)) hb'.2.1
                  refine ⟨b'', Or.inl hb''.1, ?_⟩
                  show RW (π a') (π b'')
                  rw [hπ]
                  exact hv.2
        | inr hbW =>
          cases hbW with
          | intro b' hb' =>
            cases hb' with
            | intro b₀ hb₀ =>
              cases (hQ.ker_iff b₀ b).mp hb₀.2.1 with
              | intro R2 hR2 =>
                cases hR2.1.bwd hR2.2 hb₀.2.2 with
                | intro b'' hb'' =>
                  have hπ : π b'' = v :=
                    Eq.trans (Eq.symm ((hQ.ker_iff b' b'').mpr ⟨R2, hR2.1, hb''.2⟩)) hb₀.1
                  refine ⟨b'', Or.inr hb''.1, ?_⟩
                  show RW (π a') (π b'')
                  rw [hπ]
                  exact hv.2
  · intro h
    let hSym := fwdBisimEq_isFwdBisim (symCl E) q
    let RW : W → W → Prop :=
      fun u v => ∃ a b : V, π a = u ∧ π b = v ∧ FwdBisimEq (symCl E) q a b
    refine ⟨RW, ?_, ⟨x, y, rfl, rfl, h⟩⟩
    refine
      { refl := ?_
        symm := ?_
        trans := ?_
        label := ?_
        fwd := ?_ }
    · intro u
      cases hQ.surj u with
      | intro a ha => exact ⟨a, a, ha, ha, hSym.refl a⟩
    · intro u v huv
      cases huv with
      | intro a ha =>
        cases ha with
        | intro b hb => exact ⟨b, a, hb.2.1, hb.1, hSym.symm hb.2.2⟩
    · intro u v w huv hvw
      cases huv with
      | intro a ha =>
        cases ha with
        | intro b hb =>
          cases hvw with
          | intro b' hb' =>
            cases hb' with
            | intro c hc =>
              have hbb' : FwdBisimEq (symCl E) q b b' :=
                twoway_implies_symBisim ((hQ.ker_iff b b').mp (Eq.trans hb.2.1 (Eq.symm hc.1)))
              exact ⟨a, c, hb.1, hc.2.1, hSym.trans hb.2.2 (hSym.trans hbb' hc.2.2)⟩
    · intro u v huv
      cases huv with
      | intro a ha =>
        cases ha with
        | intro b hb =>
          rw [← hb.1, ← hb.2.1]
          exact Eq.trans (hQ.label a) (Eq.trans (hSym.label hb.2.2) (Eq.symm (hQ.label b)))
    · intro u v u' huv hEW
      cases huv with
      | intro a ha =>
        cases ha with
        | intro b hb =>
          cases hEW with
          | inl hfW =>
            cases hfW with
            | intro a₀ ha₀ =>
              cases ha₀ with
              | intro a' ha' =>
                have ha₀a : FwdBisimEq (symCl E) q a₀ a :=
                  twoway_implies_symBisim ((hQ.ker_iff a₀ a).mp (Eq.trans ha'.1 (Eq.symm hb.1)))
                have ha₀b : FwdBisimEq (symCl E) q a₀ b := hSym.trans ha₀a hb.2.2
                cases hSym.fwd ha₀b (Or.inl ha'.2.2) with
                | intro b' hb' =>
                  have hStep : symCl (pushRel π E) v (π b') := by
                    cases hb'.1 with
                    | inl h1 => exact Or.inl ⟨b, b', hb.2.1, rfl, h1⟩
                    | inr h2 => exact Or.inr ⟨b', b, rfl, hb.2.1, h2⟩
                  exact ⟨π b', hStep, ⟨a', b', ha'.2.1, rfl, hb'.2⟩⟩
          | inr hbW =>
            cases hbW with
            | intro a' ha' =>
              cases ha' with
              | intro a₀ ha₀ =>
                have ha₀a : FwdBisimEq (symCl E) q a₀ a :=
                  twoway_implies_symBisim ((hQ.ker_iff a₀ a).mp (Eq.trans ha₀.2.1 (Eq.symm hb.1)))
                have ha₀b : FwdBisimEq (symCl E) q a₀ b := hSym.trans ha₀a hb.2.2
                cases hSym.fwd ha₀b (Or.inr ha₀.2.2) with
                | intro b' hb' =>
                  have hStep : symCl (pushRel π E) v (π b') := by
                    cases hb'.1 with
                    | inl h1 => exact Or.inl ⟨b, b', hb.2.1, rfl, h1⟩
                    | inr h2 => exact Or.inr ⟨b', b, rfl, hb.2.1, h2⟩
                  exact ⟨π b', hStep, ⟨a', b', ha₀.1, rfl, hb'.2⟩⟩

/-! ### CM-1 Concrete 3-Node, 1-Edge Permanent Fork -/

inductive Idx3 where
  | v0 | v1 | v2

inductive Bit where
  | b0 | b1

/-- CM-1 directed graph: single edge `v2 → v0`. -/
def cm1E : Idx3 → Idx3 → Prop
  | .v2, .v0 => True
  | .v0, _ => False
  | .v1, _ => False
  | .v2, .v1 => False
  | .v2, .v2 => False

/-- CM-1 IR-1 label: `q = (false, false, true)`. -/
def cm1q : Idx3 → Bool
  | .v0 => false
  | .v1 => false
  | .v2 => true

/-- Forward-bisimulation quotient map: merges `{v0, v1} ↦ b0`, `v2 ↦ b1`. -/
def cm1π : Idx3 → Bit
  | .v0 => .b0
  | .v1 => .b0
  | .v2 => .b1

def cm1qW : Bit → Bool
  | .b0 => false
  | .b1 => true

theorem cm1π_realizes_fwdQuot :
    RealizesQuot (FwdBisimEq cm1E cm1q) cm1q cm1π cm1qW where
  surj u :=
    match u with
    | .b0 => ⟨.v0, rfl⟩
    | .b1 => ⟨.v2, rfl⟩
  label x := by cases x <;> rfl
  ker_iff x y := by
    constructor
    · intro hEq
      refine ⟨fun a b => cm1π a = cm1π b, ?_, hEq⟩
      refine
        { refl := fun _ => rfl
          symm := fun h => Eq.symm h
          trans := fun h₁ h₂ => Eq.trans h₁ h₂
          label := fun {a b} h =>
            match a, b, h with
            | .v0, .v0, _ => rfl
            | .v0, .v1, _ => rfl
            | .v1, .v0, _ => rfl
            | .v1, .v1, _ => rfl
            | .v2, .v2, _ => rfl
          fwd := fun {a b a'} h hE =>
            match a, b, a', h, hE with
            | .v2, .v2, .v0, _, _ => ⟨.v0, trivial, rfl⟩ }
    · intro hBisim
      cases hBisim with
      | intro R hR =>
        have hL : cm1q x = cm1q y := hR.1.label hR.2
        match x, y, hL with
        | .v0, .v0, _ => rfl
        | .v0, .v1, _ => rfl
        | .v1, .v0, _ => rfl
        | .v1, .v1, _ => rfl
        | .v2, .v2, _ => rfl

theorem cm1_path1_identifies_v0_v1 :
    FwdBisimEq (symCl (pushRel cm1π cm1E)) cm1qW (cm1π .v0) (cm1π .v1) :=
  (fwdBisimEq_isFwdBisim (symCl (pushRel cm1π cm1E)) cm1qW).refl Bit.b0

theorem cm1_path1_stable_2states (u v : Bit) :
    FwdBisimEq (symCl (pushRel cm1π cm1E)) cm1qW u v ↔ u = v := by
  constructor
  · intro h
    cases h with
    | intro R hR =>
      have hL : cm1qW u = cm1qW v := hR.1.label hR.2
      match u, v, hL with
      | .b0, .b0, _ => rfl
      | .b1, .b1, _ => rfl
  · intro h
    cases h
    exact (fwdBisimEq_isFwdBisim _ _).refl u

theorem cm1_path2_separates_v0_v1 :
    ¬ FwdBisimEq (symCl cm1E) cm1q .v0 .v1 := by
  intro h
  cases h with
  | intro R hR =>
    have hEdge : symCl cm1E .v0 .v2 := Or.inr trivial
    cases hR.1.fwd hR.2 hEdge with
    | intro y' hy' =>
      cases hy'.1 with
      | inl hf => cases y' <;> exact hf
      | inr hb => cases y' <;> exact hb

theorem cm1_path2_stable_3states (x y : Idx3) :
    FwdBisimEq (symCl cm1E) cm1q x y ↔ x = y := by
  constructor
  · intro h
    cases h with
    | intro R hR =>
      have hL : cm1q x = cm1q y := hR.1.label hR.2
      match x, y, hL with
      | .v0, .v0, _ => rfl
      | .v0, .v1, _ => exact False.elim (cm1_path2_separates_v0_v1 ⟨R, hR⟩)
      | .v1, .v0, _ => exact False.elim (cm1_path2_separates_v0_v1 ⟨R, hR.1, hR.1.symm hR.2⟩)
      | .v1, .v1, _ => rfl
      | .v2, .v2, _ => rfl
  · intro h
    cases h
    exact (fwdBisimEq_isFwdBisim _ _).refl x

theorem no_inj_idx3_bit (f : Idx3 → Bit) : ¬ Inj f := by
  intro hInj
  cases h0 : f .v0 <;> cases h1 : f .v1 <;> cases h2 : f .v2
  · cases hInj .v0 .v1 (Eq.trans h0 (Eq.symm h1))
  · cases hInj .v0 .v1 (Eq.trans h0 (Eq.symm h1))
  · cases hInj .v0 .v2 (Eq.trans h0 (Eq.symm h2))
  · cases hInj .v1 .v2 (Eq.trans h1 (Eq.symm h2))
  · cases hInj .v1 .v2 (Eq.trans h1 (Eq.symm h2))
  · cases hInj .v0 .v2 (Eq.trans h0 (Eq.symm h2))
  · cases hInj .v0 .v1 (Eq.trans h0 (Eq.symm h1))
  · cases hInj .v0 .v1 (Eq.trans h0 (Eq.symm h1))

/-- CM-1 Consolidated Theorem: Forward bisimulation + symmetric closure permanently fork
    on `Idx3` into unjoinable 2-state (`Bit`) and 3-state (`Idx3`) simultaneous fixed points. -/
theorem three_node_sym_bisim_nonconfluent :
    RealizesQuot (FwdBisimEq cm1E cm1q) cm1q cm1π cm1qW ∧
    FwdBisimEq (symCl (pushRel cm1π cm1E)) cm1qW (cm1π .v0) (cm1π .v1) ∧
    ¬ FwdBisimEq (symCl cm1E) cm1q .v0 .v1 ∧
    (∀ u v, FwdBisimEq (symCl (pushRel cm1π cm1E)) cm1qW u v ↔ u = v) ∧
    (∀ x y, FwdBisimEq (symCl cm1E) cm1q x y ↔ x = y) ∧
    (∀ f : Idx3 → Bit, ¬ Inj f) :=
  ⟨cm1π_realizes_fwdQuot,
   cm1_path1_identifies_v0_v1,
   cm1_path2_separates_v0_v1,
   cm1_path1_stable_2states,
   cm1_path2_stable_3states,
   no_inj_idx3_bit⟩

/-! ## 3. Proof 3: CM-2 — Incomparable Maximal Algebraic Quotients of `Z/6` -/

inductive Z6 where
  | z0 | z1 | z2 | z3 | z4 | z5

inductive Z2 where
  | u0 | u1

inductive Z3 where
  | t0 | t1 | t2

def add6 : Z6 → Z6 → Z6
  | .z0, y => y
  | .z1, .z0 => .z1 | .z1, .z1 => .z2 | .z1, .z2 => .z3
  | .z1, .z3 => .z4 | .z1, .z4 => .z5 | .z1, .z5 => .z0
  | .z2, .z0 => .z2 | .z2, .z1 => .z3 | .z2, .z2 => .z4
  | .z2, .z3 => .z5 | .z2, .z4 => .z0 | .z2, .z5 => .z1
  | .z3, .z0 => .z3 | .z3, .z1 => .z4 | .z3, .z2 => .z5
  | .z3, .z3 => .z0 | .z3, .z4 => .z1 | .z3, .z5 => .z2
  | .z4, .z0 => .z4 | .z4, .z1 => .z5 | .z4, .z2 => .z0
  | .z4, .z3 => .z1 | .z4, .z4 => .z2 | .z4, .z5 => .z3
  | .z5, .z0 => .z5 | .z5, .z1 => .z0 | .z5, .z2 => .z1
  | .z5, .z3 => .z2 | .z5, .z4 => .z3 | .z5, .z5 => .z4

def add2 : Z2 → Z2 → Z2
  | .u0, y   => y
  | .u1, .u0 => .u1
  | .u1, .u1 => .u0

def add3 : Z3 → Z3 → Z3
  | .t0, y   => y
  | .t1, .t0 => .t1 | .t1, .t1 => .t2 | .t1, .t2 => .t0
  | .t2, .t0 => .t2 | .t2, .t1 => .t0 | .t2, .t2 => .t1

def mod2 : Z6 → Z2
  | .z0 => .u0 | .z1 => .u1 | .z2 => .u0
  | .z3 => .u1 | .z4 => .u0 | .z5 => .u1

def mod3 : Z6 → Z3
  | .z0 => .t0 | .z1 => .t1 | .z2 => .t2
  | .z3 => .t0 | .z4 => .t1 | .z5 => .t2

/-- Presentation `π6 : Idx3 → Z6` and IR-1 demand `q6 = (false, true, false)`. -/
def π6 : Idx3 → Z6
  | .v0 => .z0
  | .v1 => .z1
  | .v2 => .z2

def q6 : Idx3 → Bool
  | .v0 => false
  | .v1 => true
  | .v2 => false

def IsAddHom {A B : Type} (addA : A → A → A) (addB : B → B → B) (f : A → B) : Prop :=
  ∀ x y : A, f (addA x y) = addB (f x) (f y)

/-- IR-2b equation: additive inverse of `1` exists (`x + 1 = 0`). -/
def HasAddInvOfOne {G : Type} (addG : G → G → G) (zero one : G) : Prop :=
  ∃ x : G, addG x one = zero

structure IsSubgroup6 (H : Z6 → Prop) : Prop where
  mem_zero : H .z0
  mem_add  : ∀ {a b}, H a → H b → H (add6 a b)

theorem mod2_hom : IsAddHom add6 add2 mod2 := by
  intro x y; cases x <;> cases y <;> rfl

theorem mod3_hom : IsAddHom add6 add3 mod3 := by
  intro x y; cases x <;> cases y <;> rfl

theorem mod2_surj_on_X : Surj (fun x => mod2 (π6 x)) := by
  intro b; cases b
  · exact ⟨.v0, rfl⟩
  · exact ⟨.v1, rfl⟩

theorem mod3_surj_on_X : Surj (fun x => mod3 (π6 x)) := by
  intro t; cases t
  · exact ⟨.v0, rfl⟩
  · exact ⟨.v1, rfl⟩
  · exact ⟨.v2, rfl⟩

theorem mod2_factors_q6 : Factors (fun x => mod2 (π6 x)) q6 :=
  ⟨fun b => match b with | .u0 => false | .u1 => true, fun x => by cases x <;> rfl⟩

theorem mod3_factors_q6 : Factors (fun x => mod3 (π6 x)) q6 :=
  ⟨fun t => match t with | .t0 => false | .t1 => true | .t2 => false, fun x => by cases x <;> rfl⟩

theorem z2_solves_ir2b : HasAddInvOfOne add2 .u0 .u1 := ⟨.u1, rfl⟩
theorem z3_solves_ir2b : HasAddInvOfOne add3 .t0 .t1 := ⟨.t2, rfl⟩

/-- `Z/2` is irreducible for `q6`: any further quotient preserving `q6` is injective. -/
theorem z2_irreducible_for_q6 {G : Type} (f : Z2 → G)
    (hFac : Factors (fun x => f (mod2 (π6 x))) q6) :
    Inj f := by
  intro a b hab
  cases hFac with
  | intro d hd =>
    have h01 : f .u0 ≠ f .u1 := by
      intro hEq
      have hC : false = true :=
        Eq.trans (Eq.symm (hd .v0)) (Eq.trans (congrArg d hEq) (hd .v1))
      cases hC
    cases a <;> cases b
    · rfl
    · exact False.elim (h01 hab)
    · exact False.elim (h01 (Eq.symm hab))
    · rfl

/-- `Z/3` is irreducible for `q6`: any additive homomorphism out of `Z/3` preserving `q6`
    is injective (even into an arbitrary magma `(G, addG)`). -/
theorem z3_irreducible_for_q6 {G : Type} (addG : G → G → G) (f : Z3 → G)
    (hHom : IsAddHom add3 addG f)
    (hFac : Factors (fun x => f (mod3 (π6 x))) q6) :
    Inj f := by
  intro a b hab
  cases hFac with
  | intro d hd =>
    have h01 : f .t0 ≠ f .t1 := by
      intro hEq
      have hC : false = true :=
        Eq.trans (Eq.symm (hd .v0)) (Eq.trans (congrArg d hEq) (hd .v1))
      cases hC
    have h12 : f .t1 ≠ f .t2 := by
      intro hEq
      have hC : true = false :=
        Eq.trans (Eq.symm (hd .v1)) (Eq.trans (congrArg d hEq) (hd .v2))
      cases hC
    have h02 : f .t0 ≠ f .t2 := by
      intro hEq
      apply h01
      have hStep1 : f .t0 = addG (f .t0) (f .t0) := hHom .t0 .t0
      have hStep2 : addG (f .t0) (f .t0) = addG (f .t2) (f .t2) := by rw [hEq]
      have hStep3 : addG (f .t2) (f .t2) = f .t1 := Eq.symm (hHom .t2 .t2)
      exact Eq.trans hStep1 (Eq.trans hStep2 hStep3)
    cases a <;> cases b
    · rfl
    · exact False.elim (h01 hab)
    · exact False.elim (h02 hab)
    · exact False.elim (h01 (Eq.symm hab))
    · rfl
    · exact False.elim (h12 hab)
    · exact False.elim (h02 (Eq.symm hab))
    · exact False.elim (h12 (Eq.symm hab))
    · rfl

/-- `mod3` does not factor through `mod2` (even as a bare function). -/
theorem no_factor_mod3_through_mod2 :
    ¬ ∃ f : Z2 → Z3, ∀ x : Z6, f (mod2 x) = mod3 x := by
  intro h
  cases h with
  | intro f hf =>
    have h0 : f .u0 = .t0 := hf .z0
    have h2 : f .u0 = .t2 := hf .z2
    have hC : Z3.t0 = Z3.t2 := Eq.trans (Eq.symm h0) h2
    cases hC

/-- `mod2` does not factor through `mod3` as an additive homomorphism. -/
theorem no_hom_factor_mod2_through_mod3 :
    ¬ ∃ g : Z3 → Z2, IsAddHom add3 add2 g ∧ ∀ x : Z6, g (mod3 x) = mod2 x := by
  intro h
  cases h with
  | intro g hg =>
    have h1 : g .t1 = .u1 := hg.2 .z1
    have h2 : g .t2 = .u0 := hg.2 .z2
    have hHom22 : g .t1 = add2 (g .t2) (g .t2) := hg.1 .t2 .t2
    rw [h1, h2] at hHom22
    cases hHom22

/-- Homomorphic join failure: any homomorphism `φ : Z6 → G` factoring through both
    `mod2` (`φ z2 = φ z0`) and `mod3` (`φ z3 = φ z0`) collides `v1` and `v0`, destroying IR-1. -/
theorem z6_hom_join_destroys_ir1 {G : Type} (addG : G → G → G) (φ : Z6 → G)
    (hHom : IsAddHom add6 addG φ)
    (hMod2 : φ .z2 = φ .z0) (hMod3 : φ .z3 = φ .z0) :
    KernelO (fun x => φ (π6 x)) q6 .v1 .v0 ∧ ¬ Factors (fun x => φ (π6 x)) q6 := by
  have h00 : addG (φ .z0) (φ .z0) = φ .z0 := Eq.symm (hHom .z0 .z0)
  have hz4 : φ .z4 = φ .z0 := by
    have h1 : φ .z4 = addG (φ .z2) (φ .z2) := hHom .z2 .z2
    have h2 : addG (φ .z2) (φ .z2) = addG (φ .z0) (φ .z0) := by rw [hMod2]
    exact Eq.trans h1 (Eq.trans h2 h00)
  have hz1 : φ .z1 = φ .z0 := by
    have h1 : φ .z1 = addG (φ .z4) (φ .z3) := hHom .z4 .z3
    have h2 : addG (φ .z4) (φ .z3) = addG (φ .z0) (φ .z0) := by rw [hz4, hMod3]
    exact Eq.trans h1 (Eq.trans h2 h00)
  have hK : KernelO (fun x => φ (π6 x)) q6 .v1 .v0 :=
    ⟨hz1, fun h => by cases h⟩
  exact ⟨hK, O_blocks_factors hK⟩

/-- Subgroup join failure: any subgroup `H ≤ Z6` containing `ker(mod2)` and `ker(mod3)`
    contains `z1 = add6 z4 z3` (collapsing `π6 v1 - π6 v0`). -/
theorem z6_subgroup_join_contains_z1 {H : Z6 → Prop} (hH : IsSubgroup6 H)
    (hK2 : ∀ x, mod2 x = .u0 → H x)
    (hK3 : ∀ x, mod3 x = .t0 → H x) :
    H .z1 :=
  hH.mem_add (hK2 .z4 rfl) (hK3 .z3 rfl)

/-- CM-2 Consolidated Theorem: `Z/2` and `Z/3` are irreducible, codomain-surjective (`no_dup`),
    IR-1- and IR-2b-adequate incomparable homomorphic quotients of `Z/6` whose join destroys IR-1. -/
theorem z6_maximal_quotients_incomparable :
    IsAddHom add6 add2 mod2 ∧
    IsAddHom add6 add3 mod3 ∧
    Surj (fun x => mod2 (π6 x)) ∧
    Surj (fun x => mod3 (π6 x)) ∧
    Factors (fun x => mod2 (π6 x)) q6 ∧
    Factors (fun x => mod3 (π6 x)) q6 ∧
    HasAddInvOfOne add2 .u0 .u1 ∧
    HasAddInvOfOne add3 .t0 .t1 ∧
    (∀ (G : Type) (f : Z2 → G), Factors (fun x => f (mod2 (π6 x))) q6 → Inj f) ∧
    (∀ (G : Type) (addG : G → G → G) (f : Z3 → G),
      IsAddHom add3 addG f → Factors (fun x => f (mod3 (π6 x))) q6 → Inj f) ∧
    (¬ ∃ f : Z2 → Z3, ∀ x, f (mod2 x) = mod3 x) ∧
    (¬ ∃ g : Z3 → Z2, IsAddHom add3 add2 g ∧ ∀ x, g (mod3 x) = mod2 x) ∧
    (∀ (G : Type) (addG : G → G → G) (φ : Z6 → G),
      IsAddHom add6 addG φ → φ .z2 = φ .z0 → φ .z3 = φ .z0 →
      KernelO (fun x => φ (π6 x)) q6 .v1 .v0 ∧ ¬ Factors (fun x => φ (π6 x)) q6) ∧
    (∀ (H : Z6 → Prop), IsSubgroup6 H →
      (∀ x, mod2 x = .u0 → H x) → (∀ x, mod3 x = .t0 → H x) → H .z1) :=
  ⟨mod2_hom, mod3_hom,
   mod2_surj_on_X, mod3_surj_on_X,
   mod2_factors_q6, mod3_factors_q6,
   z2_solves_ir2b, z3_solves_ir2b,
   fun _ f h => z2_irreducible_for_q6 f h,
   fun _ addG f hH hF => z3_irreducible_for_q6 addG f hH hF,
   no_factor_mod3_through_mod2,
   no_hom_factor_mod2_through_mod3,
   fun _ addG φ hH h2 h3 => z6_hom_join_destroys_ir1 addG φ hH h2 h3,
   fun _ hH h2 h3 => z6_subgroup_join_contains_z1 hH h2 h3⟩

/-! ## 4. Axiom Audit Census (run locally with `lean`) -/

#print axioms residual_fixpoint_eq_image
#print axioms missing_image_iff_residual_kernelO
#print axioms residual_surj_iff_bicyclic_collapse
#print axioms twoway_bisim_sym_confluent
#print axioms three_node_sym_bisim_nonconfluent
#print axioms z6_maximal_quotients_incomparable

end Target3ConfluenceBoundary

/-! Target 4. The filled face 012 and the hollow cycle 234 meet at vertex 2.
The second test uses the cellular differential of degree two for RP². -/
namespace Target4Holonomy

open Target3ConfluenceBoundary

def neg3 : Z3 → Z3
  | .t0 => .t0
  | .t1 => .t2
  | .t2 => .t1

def delta (x y : Z3) := add3 y (neg3 x)

structure Edges where
  e01 : Z3
  e12 : Z3
  e02 : Z3
  e23 : Z3
  e34 : Z3
  e24 : Z3

def gradient (a b c d e : Z3) : Edges :=
  ⟨delta a b, delta b c, delta a c, delta c d, delta d e, delta c e⟩

def Exact (w : Edges) := ∃ a b c d e, gradient a b c d e = w
def Closed (w : Edges) := add3 w.e01 w.e12 = w.e02
def Filled (w : Edges) := Closed w ∧ add3 w.e23 w.e34 = w.e24

private theorem telescope (x y z : Z3) :
    add3 (delta x y) (delta y z) = delta x z := by
  cases x <;> cases y <;> cases z <;> rfl

/-- Gauge fixing sets the potential at the common vertex to zero. -/
theorem exact_iff_filled (w : Edges) : Exact w ↔ Filled w := by
  constructor
  · rintro ⟨a,b,c,d,e,rfl⟩
    exact ⟨telescope a b c,telescope c d e⟩
  · rcases w with ⟨a,b,c,d,e,f⟩
    change (add3 a b = c ∧ add3 d e = f) → _
    rintro ⟨rfl,rfl⟩
    refine ⟨neg3 (add3 a b),neg3 b,.t0,d,add3 d e,?_⟩
    have hab : delta (neg3 (add3 a b)) (neg3 b) = a := by cases a <;> cases b <;> rfl
    have h0 (x : Z3) : delta (neg3 x) .t0 = x := by cases x <;> rfl
    have h1 (x : Z3) : delta .t0 x = x := by cases x <;> rfl
    have hde : delta d (add3 d e) = e := by cases d <;> cases e <;> rfl
    unfold gradient
    rw [hab,h0,h0,h1,hde,h1]

def witness : Edges := ⟨.t0,.t0,.t0,.t1,.t0,.t0⟩

theorem obstruction_moves_on_filling :
    Closed witness ∧ ¬ Exact witness ∧ ¬ Filled witness := by
  have h : ¬ Filled witness := fun hf => Z3.noConfusion hf.2
  exact ⟨rfl, (fun he => h ((exact_iff_filled _).mp he)), h⟩

def values : List Z3 := [.t0,.t1,.t2]
def cochains : List Edges :=
  values.flatMap fun a => values.flatMap fun b => values.flatMap fun c =>
  values.flatMap fun d => values.flatMap fun e => values.map fun f => ⟨a,b,c,d,e,f⟩

private def eq3 (x y : Z3) : Decidable (x = y) := by
  cases x <;> cases y <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

instance (w : Edges) : Decidable (Closed w) := eq3 _ _
instance (w : Edges) : Decidable (Filled w) :=
  letI := eq3 (add3 w.e23 w.e34) w.e24
  show Decidable (Closed w ∧ add3 w.e23 w.e34 = w.e24) from inferInstance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem wedge_counts :
    cochains.length = 729 ∧
    cochains.countP (fun w => decide (Closed w)) = 243 ∧
    cochains.countP (fun w => decide (Filled w)) = 81 :=
  ⟨rfl,rfl,rfl⟩

theorem degree_two_kernel :
    (∃ x : Z2, x ≠ .u0 ∧ add2 x x = .u0) ∧
    (∀ y : Z3, add3 y y = .t0 → y = .t0) := by
  refine ⟨⟨.u1, (fun h => by cases h),rfl⟩,?_⟩
  intro y h
  cases y <;> cases h <;> rfl

#print axioms exact_iff_filled
#print axioms obstruction_moves_on_filling
#print axioms wedge_counts
#print axioms degree_two_kernel
end Target4Holonomy

/-! Target 5. Classical bounds, Gram inequalities and a scaled two-qubit example. -/

namespace Target5QuantumBoundary

/-! ## 0. Shared Spine & Minimal Ordered Commutative Ring Interface -/

def Factors {X R Q : Type} (π : X → R) (need : X → Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (π x) = need x

def KernelO {X R Q : Type} (π : X → R) (need : X → Q) (a b : X) : Prop :=
  π a = π b ∧ need a ≠ need b

theorem O_blocks_factors {X R Q : Type} {π : X → R} {need : X → Q} {a b : X}
    (h : KernelO π need a b) : ¬ Factors π need := by
  intro hF
  cases hF with
  | intro d hd =>
    apply h.2
    exact Eq.trans (Eq.symm (hd a)) (Eq.trans (congrArg d h.1) (hd b))

/-- Minimal ordered commutative ring with canonical `Int`-homomorphism `ofInt`.
    Applies uniformly to `Int`, `Rat`, and `Real` without importing Mathlib or `Real`. -/
structure OrderedCommRing (K : Type) where
  zero         : K
  one          : K
  add          : K → K → K
  neg          : K → K
  mul          : K → K → K
  le           : K → K → Prop
  ofInt        : Int → K
  add_comm     : ∀ a b, add a b = add b a
  add_assoc    : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add     : ∀ a, add zero a = a
  add_neg      : ∀ a, add a (neg a) = zero
  mul_comm     : ∀ a b, mul a b = mul b a
  mul_assoc    : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul      : ∀ a, mul one a = a
  mul_add      : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  le_refl      : ∀ a, le a a
  le_trans     : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm  : ∀ {a b}, le a b → le b a → a = b
  add_le_add   : ∀ {a b c d}, le a b → le c d → le (add a c) (add b d)
  mul_nonneg   : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  sq_nonneg    : ∀ a, le zero (mul a a)
  zero_ne_one  : zero ≠ one
  ofInt_zero   : ofInt 0 = zero
  ofInt_one    : ofInt 1 = one
  ofInt_add    : ∀ m n, ofInt (m + n) = add (ofInt m) (ofInt n)
  ofInt_mul    : ∀ m n, ofInt (m * n) = mul (ofInt m) (ofInt n)
  ofInt_nonneg : ∀ n : Nat, le zero (ofInt (Int.ofNat n))

namespace OCR

variable {K : Type} (R : OrderedCommRing K)

theorem add_zero (a : K) : R.add a R.zero = a :=
  Eq.trans (R.add_comm a R.zero) (R.zero_add a)

theorem neg_add (a : K) : R.add (R.neg a) a = R.zero :=
  Eq.trans (R.add_comm (R.neg a) a) (R.add_neg a)

theorem mul_one (a : K) : R.mul a R.one = a :=
  Eq.trans (R.mul_comm a R.one) (R.one_mul a)

theorem add_mul (a b c : K) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.mul_add, R.mul_comm c a, R.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : R.add a b = R.add a c) : b = c := by
  have h1 : R.add (R.neg a) (R.add a b) = R.add (R.neg a) (R.add a c) :=
    congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, neg_add R a, R.zero_add, R.zero_add] at h1
  exact h1

theorem zero_mul (a : K) : R.mul R.zero a = R.zero := by
  apply add_left_cancel R (a := R.mul R.zero a)
  rw [← add_mul R, R.zero_add, add_zero R]

theorem mul_zero (a : K) : R.mul a R.zero = R.zero :=
  Eq.trans (R.mul_comm a R.zero) (zero_mul R a)

theorem neg_unique {a b : K} (h : R.add a b = R.zero) : b = R.neg a := by
  apply add_left_cancel R (a := a)
  exact Eq.trans h (Eq.symm (R.add_neg a))

theorem neg_neg (a : K) : R.neg (R.neg a) = a :=
  Eq.symm (neg_unique R (neg_add R a))

theorem neg_add_distrib (a b : K) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  symm
  apply neg_unique R
  rw [R.add_assoc, ← R.add_assoc b (R.neg a) (R.neg b), R.add_comm b (R.neg a),
      R.add_assoc (R.neg a) b (R.neg b), R.add_neg b, add_zero R, R.add_neg a]

theorem mul_neg (a b : K) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply neg_unique R
  rw [← R.mul_add, R.add_neg, mul_zero R]

theorem neg_mul (a b : K) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg R, R.mul_comm]

theorem neg_mul_neg (a b : K) : R.mul (R.neg a) (R.neg b) = R.mul a b := by
  rw [neg_mul R, mul_neg R, neg_neg R]

theorem ofInt_neg_one : R.ofInt (-1) = R.neg R.one := by
  apply neg_unique R
  rw [← R.ofInt_one, ← R.ofInt_add]
  exact R.ofInt_zero

theorem ofInt_two_mul (a : K) : R.mul (R.ofInt 2) a = R.add a a := by
  have h2 : R.ofInt 2 = R.add R.one R.one := by
    rw [← R.ofInt_one, ← R.ofInt_add]
    rfl
  rw [h2, add_mul R, R.one_mul]

theorem le_of_sub_nonneg {a b : K} (h : R.le R.zero (R.add b (R.neg a))) : R.le a b := by
  have h1 := R.add_le_add h (R.le_refl a)
  rw [R.zero_add, R.add_assoc, neg_add R a, add_zero R] at h1
  exact h1

theorem le_of_add_neg_le_zero {a b : K} (h : R.le R.zero (R.add a (R.neg b))) : R.le b a :=
  le_of_sub_nonneg R h

theorem neg_le_self_of_nonneg {a : K} (h : R.le R.zero a) : R.le (R.neg a) a := by
  have h1 := R.add_le_add (R.le_refl (R.neg a)) h
  rw [add_zero R, neg_add R a] at h1
  exact R.le_trans h1 h

/-- In any nontrivial `OrderedCommRing`, `0 ≤ ofInt (-15)` is impossible. -/
theorem not_nonneg_neg15 : ¬ R.le R.zero (R.ofInt (-15)) := by
  intro hNeg15
  have h15_le_0 : R.le (R.ofInt 15) R.zero := by
    have h1 := R.add_le_add (R.le_refl (R.ofInt 15)) hNeg15
    rw [add_zero R, ← R.ofInt_add] at h1
    change R.le (R.ofInt 15) (R.ofInt 0) at h1
    rw [R.ofInt_zero] at h1
    exact h1
  have h1_le_15 : R.le R.one (R.ofInt 15) := by
    have h1 := R.add_le_add (R.le_refl R.one) (R.ofInt_nonneg 14)
    rw [add_zero R, ← R.ofInt_one, ← R.ofInt_add] at h1
    rw [← R.ofInt_one]
    exact h1
  have h1_le_0 : R.le R.one R.zero := R.le_trans h1_le_15 h15_le_0
  have h0_le_1 : R.le R.zero R.one := by
    rw [← R.ofInt_one]
    exact R.ofInt_nonneg 1
  exact R.zero_ne_one (R.le_antisymm h0_le_1 h1_le_0)

/-- Rearrangement helper: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
theorem add4_swap (a b c d : K) :
    R.add (R.add a b) (R.add c d) = R.add (R.add a c) (R.add b d) := by
  rw [R.add_assoc, ← R.add_assoc b c d, R.add_comm b c, R.add_assoc c b d, ← R.add_assoc]

end OCR

/-! ## 1. Proof 1: Classical CHSH Bound & `H^1(C4; Z/2)` Obstruction -/

inductive Sign where
  | neg | pos

def signInt : Sign → Int
  | .neg => -1
  | .pos => 1

structure DetAssign where
  a0 : Sign
  a1 : Sign
  b0 : Sign
  b1 : Sign

/-- Deterministic CHSH score `S = a0*b0 + a0*b1 + a1*b0 - a1*b1`. -/
def chshDet (d : DetAssign) : Int :=
  signInt d.a0 * signInt d.b0 + signInt d.a0 * signInt d.b1 +
  signInt d.a1 * signInt d.b0 - signInt d.a1 * signInt d.b1

/-- Exhaustive 16-case proof: every local deterministic assignment satisfies `S ∈ {-2, +2}`. -/
theorem chshDet_eq_pm2 (d : DetAssign) : chshDet d = 2 ∨ chshDet d = -2 := by
  cases d with
  | mk a0 a1 b0 b1 =>
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;>
      first | exact Or.inl rfl | exact Or.inr rfl

/-- Scale-25 deterministic bound closing the unproved classical constant `50` in TOE. -/
theorem chshDet_scale25_bound (d : DetAssign) :
    -50 ≤ 25 * chshDet d ∧ 25 * chshDet d ≤ 50 := by
  cases chshDet_eq_pm2 d with
  | inl h2 => rw [h2]; decide
  | inr hm2 => rw [hm2]; decide

/-- Universal convex-mixture CHSH bound over any `OrderedCommRing K`:
    for any finite nonnegative weighting `ws`, `-2*W ≤ weightedChsh ≤ 2*W`. -/
def totalWeight {K : Type} (R : OrderedCommRing K) : List (K × DetAssign) → K
  | [] => R.zero
  | (w, _) :: rest => R.add w (totalWeight R rest)

def weightedChsh {K : Type} (R : OrderedCommRing K) : List (K × DetAssign) → K
  | [] => R.zero
  | (w, d) :: rest => R.add (R.mul w (R.ofInt (chshDet d))) (weightedChsh R rest)

def AllNonnegWeights {K : Type} (R : OrderedCommRing K) : List (K × DetAssign) → Prop
  | [] => True
  | (w, _) :: rest => R.le R.zero w ∧ AllNonnegWeights R rest

theorem weightedChsh_bounds {K : Type} (R : OrderedCommRing K) :
    ∀ ws : List (K × DetAssign), AllNonnegWeights R ws →
      R.le (R.neg (R.mul (R.ofInt 2) (totalWeight R ws))) (weightedChsh R ws) ∧
      R.le (weightedChsh R ws) (R.mul (R.ofInt 2) (totalWeight R ws))
  | [], _ => by
    show R.le (R.neg (R.mul (R.ofInt 2) R.zero)) R.zero ∧ R.le R.zero (R.mul (R.ofInt 2) R.zero)
    rw [OCR.mul_zero R]
    have hNeg0 : R.neg R.zero = R.zero :=
      Eq.symm (OCR.neg_unique R (R.zero_add R.zero))
    rw [hNeg0]
    exact ⟨R.le_refl R.zero, R.le_refl R.zero⟩
  | (w, d) :: rest, ⟨hw, hrest⟩ => by
    have ih := weightedChsh_bounds R rest hrest
    have h2w_nn : R.le R.zero (R.mul (R.ofInt 2) w) :=
      R.mul_nonneg (R.ofInt_nonneg 2) hw
    have hTerm : R.le (R.neg (R.mul (R.ofInt 2) w)) (R.mul w (R.ofInt (chshDet d))) ∧
                 R.le (R.mul w (R.ofInt (chshDet d))) (R.mul (R.ofInt 2) w) := by
      cases chshDet_eq_pm2 d with
      | inl h2 =>
        rw [h2, R.mul_comm w (R.ofInt 2)]
        exact ⟨OCR.neg_le_self_of_nonneg R h2w_nn, R.le_refl _⟩
      | inr hm2 =>
        rw [hm2]
        have hm2_eq : R.ofInt (-2) = R.neg (R.ofInt 2) := by
          apply OCR.neg_unique R
          rw [← R.ofInt_add]
          exact R.ofInt_zero
        rw [hm2_eq, OCR.mul_neg R, R.mul_comm w (R.ofInt 2)]
        exact ⟨R.le_refl _, OCR.neg_le_self_of_nonneg R h2w_nn⟩
    constructor
    · have hL := R.add_le_add hTerm.1 ih.1
      rw [← OCR.neg_add_distrib R, ← R.mul_add] at hL
      exact hL
    · have hU := R.add_le_add hTerm.2 ih.2
      rw [← R.mul_add] at hU
      exact hU

/-! ### `Z/2` Cohomology on the CHSH Measurement Nerve `C4` -/

/-- `C^0(C4; Z/2)`: bit assignment to vertices `(A0, B0, A1, B1)`. -/
structure C0 where
  a0 : Bool
  b0 : Bool
  a1 : Bool
  b1 : Bool

/-- `C^1(C4; Z/2)`: parity cochain on edges `(A0-B0, B0-A1, A1-B1, B1-A0)`. -/
structure C1 where
  e0 : Bool
  e1 : Bool
  e2 : Bool
  e3 : Bool

/-- Coboundary `d0 : C^0(C4; Z/2) → C^1(C4; Z/2)`. -/
def d0C4 (f : C0) : C1 :=
  ⟨xor f.a0 f.b0, xor f.b0 f.a1, xor f.a1 f.b1, xor f.b1 f.a0⟩

/-- Cycle holonomy around `C4` in `Z/2`. -/
def holonomyC4 (w : C1) : Bool :=
  xor (xor (xor w.e0 w.e1) w.e2) w.e3

def IsExactC4 (w : C1) : Prop :=
  ∃ f : C0, d0C4 f = w

/-- Exact `Z/2` 1-cochains on `C4` have vanishing cycle holonomy. -/
theorem exact_implies_holonomy_zero (w : C1) (h : IsExactC4 w) :
    holonomyC4 w = false := by
  cases h with
  | intro f hf =>
    cases hf
    cases f with
    | mk a0 b0 a1 b1 =>
      cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> rfl

/-- PR-box parity cochain `(0, 0, 1, 0)`: `A0⊕B0=0, B0⊕A1=0, A1⊕B1=1, B1⊕A0=0`. -/
def prCochain : C1 := ⟨false, false, true, false⟩

/-- `H^1(C4; Z/2)` obstruction: the PR cochain is closed (no 2-cells) and nonexact. -/
theorem pr_not_exact : ¬ IsExactC4 prCochain := by
  intro hEx
  have h0 : holonomyC4 prCochain = false := exact_implies_holonomy_zero prCochain hEx
  cases h0

/-- Every global section `f : C0` violates at least one of the 4 PR parity constraints. -/
theorem pr_no_global_section (f : C0) :
    ¬ (xor f.a0 f.b0 = false ∧ xor f.b0 f.a1 = false ∧
       xor f.a1 f.b1 = true  ∧ xor f.b1 f.a0 = false) := by
  intro h
  apply pr_not_exact
  refine ⟨f, ?_⟩
  rcases h with ⟨h0, h1, h2, h3⟩
  show C1.mk (xor f.a0 f.b0) (xor f.b0 f.a1) (xor f.a1 f.b1) (xor f.b1 f.a0) =
       C1.mk false false true false
  rw [h0, h1, h2, h3]

theorem classical_chsh_bound_and_c4_cohomology :
    (∀ d : DetAssign, chshDet d = 2 ∨ chshDet d = -2) ∧
    (∀ d : DetAssign, -50 ≤ 25 * chshDet d ∧ 25 * chshDet d ≤ 50) ∧
    (∀ w : C1, IsExactC4 w → holonomyC4 w = false) ∧
    ¬ IsExactC4 prCochain ∧
    (∀ f : C0, ¬ (xor f.a0 f.b0 = false ∧ xor f.b0 f.a1 = false ∧
                  xor f.a1 f.b1 = true  ∧ xor f.b1 f.a0 = false)) :=
  ⟨chshDet_eq_pm2, chshDet_scale25_bound, exact_implies_holonomy_zero,
   pr_not_exact, pr_no_global_section⟩

/-! ## 2. Proof 2: Universal Quantum SOS Bounds & Broken TOE Refutation -/

/-- Abstract symmetric bilinear positive-semidefinite inner-product space over `K`.
    Imposes NO dimension bound (covers both finite- and infinite-dimensional Hilbert spaces). -/
structure GramSpace {K : Type} (R : OrderedCommRing K) (V : Type) where
  vadd        : V → V → V
  smul        : K → V → V
  ip          : V → V → K
  ip_symm     : ∀ x y, ip x y = ip y x
  ip_add_left : ∀ x y z, ip (vadd x y) z = R.add (ip x z) (ip y z)
  ip_smul_left : ∀ c x y, ip (smul c x) y = R.mul c (ip x y)
  ip_nonneg   : ∀ x, R.le R.zero (ip x x)

namespace Gram

variable {K V : Type} {R : OrderedCommRing K} (G : GramSpace R V)

theorem ip_add_right (x y z : V) :
    G.ip x (G.vadd y z) = R.add (G.ip x y) (G.ip x z) := by
  rw [G.ip_symm x (G.vadd y z), G.ip_add_left, G.ip_symm y x, G.ip_symm z x]

theorem ip_smul_right (c : K) (x y : V) :
    G.ip x (G.smul c y) = R.mul c (G.ip x y) := by
  rw [G.ip_symm x (G.smul c y), G.ip_smul_left, G.ip_symm y x]

theorem ip_self_add (x y : V) :
    G.ip (G.vadd x y) (G.vadd x y) =
    R.add (R.add (G.ip x x) (G.ip y y)) (R.mul (R.ofInt 2) (G.ip x y)) := by
  rw [G.ip_add_left, ip_add_right G, ip_add_right G, G.ip_symm y x,
      R.add_comm (G.ip x y) (G.ip y y), OCR.add4_swap R, OCR.ofInt_two_mul R]

theorem ip_self_smul (c : K) (x : V) :
    G.ip (G.smul c x) (G.smul c x) = R.mul (R.mul c c) (G.ip x x) := by
  rw [G.ip_smul_left, ip_smul_right G, R.mul_assoc]

theorem ip_smul_smul (c₁ c₂ : K) (x₁ x₂ : V) :
    G.ip (G.smul c₁ x₁) (G.smul c₂ x₂) = R.mul (R.mul c₁ c₂) (G.ip x₁ x₂) := by
  rw [G.ip_smul_left, ip_smul_right G, R.mul_assoc]

/-- Quadratic expansion of `‖c₁•x₁ + c₂•x₂‖²`. -/
theorem ip_self_lin2 (c₁ c₂ : K) (x₁ x₂ : V) :
    G.ip (G.vadd (G.smul c₁ x₁) (G.smul c₂ x₂)) (G.vadd (G.smul c₁ x₁) (G.smul c₂ x₂)) =
    R.add (R.add (R.mul (R.mul c₁ c₁) (G.ip x₁ x₁)) (R.mul (R.mul c₂ c₂) (G.ip x₂ x₂)))
          (R.mul (R.mul (R.ofInt 2) (R.mul c₁ c₂)) (G.ip x₁ x₂)) := by
  rw [ip_self_add G, ip_self_smul G, ip_self_smul G, ip_smul_smul G,
      ← R.mul_assoc (R.ofInt 2) (R.mul c₁ c₂)]

/-- Quadratic expansion of `‖(c₁•x₁ + c₂•x₂) + c₃•x₃‖²`. -/
theorem ip_self_lin3 (c₁ c₂ c₃ : K) (x₁ x₂ x₃ : V) :
    let w := G.vadd (G.vadd (G.smul c₁ x₁) (G.smul c₂ x₂)) (G.smul c₃ x₃)
    G.ip w w =
    R.add
      (R.add
        (R.add (R.mul (R.mul c₁ c₁) (G.ip x₁ x₁)) (R.mul (R.mul c₂ c₂) (G.ip x₂ x₂)))
        (R.mul (R.mul c₃ c₃) (G.ip x₃ x₃)))
      (R.add
        (R.mul (R.mul (R.ofInt 2) (R.mul c₁ c₂)) (G.ip x₁ x₂))
        (R.add
          (R.mul (R.mul (R.ofInt 2) (R.mul c₁ c₃)) (G.ip x₁ x₃))
          (R.mul (R.mul (R.ofInt 2) (R.mul c₂ c₃)) (G.ip x₂ x₃)))) := by
  intro w
  dsimp [w]
  rw [ip_self_add G, ip_self_lin2 G, ip_self_smul G,
      G.ip_add_left, ip_smul_smul G, ip_smul_smul G,
      R.mul_add, ← R.mul_assoc (R.ofInt 2) (R.mul c₁ c₃),
      ← R.mul_assoc (R.ofInt 2) (R.mul c₂ c₃)]
  rw [R.add_assoc _ _ (R.mul (R.mul c₃ c₃) (G.ip x₃ x₃)),
      R.add_comm _ (R.mul (R.mul c₃ c₃) (G.ip x₃ x₃)),
      ← R.add_assoc _ (R.mul (R.mul c₃ c₃) (G.ip x₃ x₃)), R.add_assoc _ _ (R.add _ _)]

end Gram

/-- A quantum CHSH realization: 4 unit vectors `u0, u1, v0, v1` in any `GramSpace`. -/
structure QuantumCHSH {K V : Type} (R : OrderedCommRing K) (G : GramSpace R V) where
  u0 : V
  u1 : V
  v0 : V
  v1 : V
  u0_unit : G.ip u0 u0 = R.one
  u1_unit : G.ip u1 u1 = R.one
  v0_unit : G.ip v0 v0 = R.one
  v1_unit : G.ip v1 v1 = R.one

def QuantumCHSH.E00 {K V : Type} {R : OrderedCommRing K} {G : GramSpace R V}
    (Q : QuantumCHSH R G) : K := G.ip Q.u0 Q.v0
def QuantumCHSH.E01 {K V : Type} {R : OrderedCommRing K} {G : GramSpace R V}
    (Q : QuantumCHSH R G) : K := G.ip Q.u0 Q.v1
def QuantumCHSH.E10 {K V : Type} {R : OrderedCommRing K} {G : GramSpace R V}
    (Q : QuantumCHSH R G) : K := G.ip Q.u1 Q.v0
def QuantumCHSH.E11 {K V : Type} {R : OrderedCommRing K} {G : GramSpace R V}
    (Q : QuantumCHSH R G) : K := G.ip Q.u1 Q.v1

def QuantumCHSH.chsh {K V : Type} {R : OrderedCommRing K} {G : GramSpace R V}
    (Q : QuantumCHSH R G) : K :=
  R.add (R.add Q.E00 Q.E01) (R.add Q.E10 (R.neg Q.E11))

/-- Unit-vector Cauchy-Schwarz projection lemma: `‖w - ⟨u,w⟩•u‖² = ‖w‖² - ⟨u,w⟩² ≥ 0`. -/
theorem unit_proj_nonneg {K V : Type} {R : OrderedCommRing K} (G : GramSpace R V)
    (u w : V) (hu : G.ip u u = R.one) :
    R.le R.zero (R.add (G.ip w w) (R.neg (R.mul (G.ip u w) (G.ip u w)))) := by
  let t := G.ip u w
  have h := G.ip_nonneg (G.vadd (G.smul R.one w) (G.smul (R.neg t) u))
  rw [Gram.ip_self_lin2 G, hu, R.one_mul, R.one_mul, OCR.mul_one R, OCR.neg_mul_neg R,
      OCR.mul_neg R, OCR.mul_neg R, R.one_mul, G.ip_symm w u] at h
  change R.le R.zero (R.add (R.add (G.ip w w) (R.mul t t))
                      (R.mul (R.neg (R.mul (R.ofInt 2) t)) t)) at h
  rw [OCR.neg_mul R, R.mul_assoc, OCR.ofInt_two_mul R, OCR.neg_add_distrib R,
      R.add_assoc (G.ip w w), ← R.add_assoc (R.mul t t),
      R.add_neg (R.mul t t), R.zero_add] at h
  exact h

/-- Theorem 2A (Exact Squared Tsirelson Bound, no `sqrt 2`):
    For every quantum CHSH realization in any dimension, `S^2 ≤ 8`. -/
theorem tsirelson_squared_bound {K V : Type} {R : OrderedCommRing K}
    {G : GramSpace R V} (Q : QuantumCHSH R G) :
    R.le (R.mul Q.chsh Q.chsh) (R.ofInt 8) := by
  let w0 := G.vadd (G.smul R.one Q.v0) (G.smul R.one Q.v1)
  let w1 := G.vadd (G.smul R.one Q.v0) (G.smul (R.ofInt (-1)) Q.v1)
  let p := R.add Q.E00 Q.E01
  let q := R.add Q.E10 (R.neg Q.E11)
  have hp : G.ip Q.u0 w0 = p := by
    dsimp [w0, p, QuantumCHSH.E00, QuantumCHSH.E01]
    rw [Gram.ip_add_right G, Gram.ip_smul_right G, Gram.ip_smul_right G, R.one_mul, R.one_mul]
  have hq : G.ip Q.u1 w1 = q := by
    dsimp [w1, q, QuantumCHSH.E10, QuantumCHSH.E11]
    rw [Gram.ip_add_right G, Gram.ip_smul_right G, Gram.ip_smul_right G,
        R.one_mul, OCR.ofInt_neg_one R, OCR.neg_mul R, R.one_mul]
  have hw0 : G.ip w0 w0 = R.add (R.ofInt 2) (R.mul (R.ofInt 2) (G.ip Q.v0 Q.v1)) := by
    dsimp [w0]
    rw [Gram.ip_self_lin2 G, Q.v0_unit, Q.v1_unit, R.one_mul, R.one_mul,
        OCR.mul_one R, ← R.ofInt_one, ← R.ofInt_add]
    rfl
  have hw1 : G.ip w1 w1 = R.add (R.ofInt 2) (R.neg (R.mul (R.ofInt 2) (G.ip Q.v0 Q.v1))) := by
    dsimp [w1]
    rw [Gram.ip_self_lin2 G, Q.v0_unit, Q.v1_unit, R.one_mul, OCR.mul_one R,
        ← R.ofInt_mul, OCR.mul_one R, R.one_mul,
        OCR.ofInt_neg_one R, OCR.mul_neg R, OCR.mul_one R, OCR.neg_mul R]
    change R.add (R.add R.one (R.ofInt 1)) (R.neg (R.mul (R.ofInt 2) (G.ip Q.v0 Q.v1))) = _
    rw [← R.ofInt_one, ← R.ofInt_add]
    rfl
  have hN0 := unit_proj_nonneg G Q.u0 w0 Q.u0_unit
  have hN1 := unit_proj_nonneg G Q.u1 w1 Q.u1_unit
  rw [hp, hw0] at hN0
  rw [hq, hw1] at hN1
  have hSum := R.add_le_add hN0 hN1
  rw [R.zero_add, OCR.add4_swap R, OCR.add4_swap R (R.ofInt 2), R.add_neg, OCR.add_zero R,
      ← R.ofInt_add] at hSum
  -- `hSum : 0 ≤ 4 + (-(p*p) + -(q*q))`
  have h2Sum := R.mul_nonneg (R.ofInt_nonneg 2) hSum
  rw [R.mul_add, ← R.ofInt_mul] at h2Sum
  have hSq := R.sq_nonneg (R.add p (R.neg q))
  have hTot := R.add_le_add h2Sum hSq
  rw [R.zero_add] at hTot
  -- Show `2 * (-(p*p) + -(q*q)) + (p - q)^2 = -((p + q)^2)`
  have hId : R.add (R.add (R.ofInt 8) (R.mul (R.ofInt 2) (R.add (R.neg (R.mul p p)) (R.neg (R.mul q q)))))
                   (R.mul (R.add p (R.neg q)) (R.add p (R.neg q))) =
             R.add (R.ofInt 8) (R.neg (R.mul (R.add p q) (R.add p q))) := by
    have hDiff : R.mul (R.add p (R.neg q)) (R.add p (R.neg q)) =
                 R.add (R.add (R.mul p p) (R.mul q q)) (R.neg (R.mul (R.ofInt 2) (R.mul p q))) := by
      rw [OCR.add_mul R, R.mul_add p p (R.neg q), R.mul_add (R.neg q) p (R.neg q),
          OCR.neg_mul_neg R, OCR.neg_mul R q p, OCR.mul_neg R p q, R.mul_comm q p,
          R.add_comm (R.neg (R.mul p q)) (R.mul q q), OCR.add4_swap R,
          ← OCR.neg_add_distrib R, ← OCR.ofInt_two_mul R]
    have hPlus : R.mul (R.add p q) (R.add p q) =
                 R.add (R.add (R.mul p p) (R.mul q q)) (R.mul (R.ofInt 2) (R.mul p q)) := by
      rw [OCR.add_mul R, R.mul_add p p q, R.mul_add q p q, R.mul_comm q p,
          R.add_comm (R.mul p q) (R.mul q q), OCR.add4_swap R,
          ← OCR.ofInt_two_mul R]
    rw [R.add_assoc, hDiff, hPlus, OCR.neg_add_distrib R,
        ← OCR.neg_add_distrib R (R.mul p p) (R.mul q q),
        OCR.ofInt_two_mul R, R.add_assoc,
        ← R.add_assoc (R.neg (R.add (R.mul p p) (R.mul q q)))
                      (R.add (R.mul p p) (R.mul q q)),
        OCR.neg_add R, R.zero_add]
  change R.le R.zero (R.add (R.add (R.ofInt 8)
    (R.mul (R.ofInt 2) (R.add (R.neg (R.mul p p)) (R.neg (R.mul q q)))))
    (R.mul (R.add p (R.neg q)) (R.add p (R.neg q)))) at hTot
  rw [hId] at hTot
  exact OCR.le_of_sub_nonneg R hTot

/-- Exact 2-term SOS expansion for the tilted CHSH witness:
    `6 * ‖5v0 + 5v1 - 8u0‖² + ‖15v0 - 10v1 - 16u1‖² = 1265 - 480*(E00+E01+E10) + 320*E11`. -/
theorem tilted_chsh_sos_identity {K V : Type} {R : OrderedCommRing K}
    {G : GramSpace R V} (Q : QuantumCHSH R G) :
    let x1 := G.vadd (G.vadd (G.smul (R.ofInt 5) Q.v0) (G.smul (R.ofInt 5) Q.v1))
                     (G.smul (R.ofInt (-8)) Q.u0)
    let x2 := G.vadd (G.vadd (G.smul (R.ofInt 15) Q.v0) (G.smul (R.ofInt (-10)) Q.v1))
                     (G.smul (R.ofInt (-16)) Q.u1)
    R.add (R.mul (R.ofInt 6) (G.ip x1 x1)) (G.ip x2 x2) =
    R.add (R.ofInt 1265)
      (R.add
        (R.add (R.mul (R.ofInt (-480)) Q.E00) (R.mul (R.ofInt (-480)) Q.E01))
        (R.add (R.mul (R.ofInt (-480)) Q.E10) (R.mul (R.ofInt 320) Q.E11))) := by
  intro x1 x2
  let b := G.ip Q.v0 Q.v1
  have hx1 : G.ip x1 x1 =
      R.add (R.add (R.ofInt 114) (R.mul (R.ofInt 50) b))
            (R.add (R.mul (R.ofInt (-80)) Q.E00) (R.mul (R.ofInt (-80)) Q.E01)) := by
    dsimp [x1, b, QuantumCHSH.E00, QuantumCHSH.E01]
    rw [Gram.ip_self_lin3 G, Q.v0_unit, Q.v1_unit, Q.u0_unit,
        G.ip_symm Q.v0 Q.u0, G.ip_symm Q.v1 Q.u0]
    repeat rw [OCR.mul_one R]
    repeat rw [← R.ofInt_mul]
    repeat rw [← R.ofInt_add]
    rw [← R.add_assoc]
    rfl
  have hx2 : G.ip x2 x2 =
      R.add (R.add (R.ofInt 581) (R.mul (R.ofInt (-300)) b))
            (R.add (R.mul (R.ofInt (-480)) Q.E10) (R.mul (R.ofInt 320) Q.E11)) := by
    dsimp [x2, b, QuantumCHSH.E10, QuantumCHSH.E11]
    rw [Gram.ip_self_lin3 G, Q.v0_unit, Q.v1_unit, Q.u1_unit,
        G.ip_symm Q.v0 Q.u1, G.ip_symm Q.v1 Q.u1]
    repeat rw [OCR.mul_one R]
    repeat rw [← R.ofInt_mul]
    repeat rw [← R.ofInt_add]
    rw [← R.add_assoc]
    rfl
  rw [hx1, hx2, R.mul_add, R.mul_add, R.mul_add,
      ← R.ofInt_mul, ← R.mul_assoc, ← R.ofInt_mul,
      ← R.mul_assoc, ← R.ofInt_mul, ← R.mul_assoc, ← R.ofInt_mul]
  rw [OCR.add4_swap R, OCR.add4_swap R (R.ofInt (6 * 114)), ← R.ofInt_add,
      ← OCR.add_mul R, ← R.ofInt_add]
  change R.add (R.add (R.ofInt 1265) (R.mul (R.ofInt 0) b)) _ = _
  rw [R.ofInt_zero, OCR.zero_mul R, OCR.add_zero R]
  rfl

/-- Theorem 2B (Universal Tilted Quantum Inequality):
    Every quantum CHSH realization in any dimension satisfies
    `0 ≤ 1265 - 480*(E00 + E01 + E10) + 320*E11`. -/
theorem tilted_chsh_quantum_nonneg {K V : Type} {R : OrderedCommRing K}
    {G : GramSpace R V} (Q : QuantumCHSH R G) :
    R.le R.zero
      (R.add (R.ofInt 1265)
        (R.add
          (R.add (R.mul (R.ofInt (-480)) Q.E00) (R.mul (R.ofInt (-480)) Q.E01))
          (R.add (R.mul (R.ofInt (-480)) Q.E10) (R.mul (R.ofInt 320) Q.E11)))) := by
  let x1 := G.vadd (G.vadd (G.smul (R.ofInt 5) Q.v0) (G.smul (R.ofInt 5) Q.v1))
                   (G.smul (R.ofInt (-8)) Q.u0)
  let x2 := G.vadd (G.vadd (G.smul (R.ofInt 15) Q.v0) (G.smul (R.ofInt (-10)) Q.v1))
                   (G.smul (R.ofInt (-16)) Q.u1)
  have hNonneg : R.le R.zero (R.add (R.mul (R.ofInt 6) (G.ip x1 x1)) (G.ip x2 x2)) := by
    have h1 := R.mul_nonneg (R.ofInt_nonneg 6) (G.ip_nonneg x1)
    have h2 := G.ip_nonneg x2
    have h := R.add_le_add h1 h2
    rw [R.zero_add] at h
    exact h
  rw [tilted_chsh_sos_identity Q] at hNonneg
  exact hNonneg

/-- A `QuantumCHSH` realization in a `GramSpace` cannot have `5E = (4, 4, 4, -2)`. -/
theorem broken_toe_chsh_impossible {K V : Type} {R : OrderedCommRing K}
    {G : GramSpace R V} (Q : QuantumCHSH R G)
    (h00 : R.mul (R.ofInt 5) Q.E00 = R.ofInt 4)
    (h01 : R.mul (R.ofInt 5) Q.E01 = R.ofInt 4)
    (h10 : R.mul (R.ofInt 5) Q.E10 = R.ofInt 4)
    (h11 : R.mul (R.ofInt 5) Q.E11 = R.ofInt (-2)) : False := by
  have h := tilted_chsh_quantum_nonneg Q
  have hm480 : R.ofInt (-480) = R.mul (R.ofInt (-96)) (R.ofInt 5) := by
    rw [← R.ofInt_mul]
    rfl
  have hp320 : R.ofInt 320 = R.mul (R.ofInt 64) (R.ofInt 5) := R.ofInt_mul 64 5
  rw [hm480, hp320, R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc,
      h00, h01, h10, h11,
      ← R.ofInt_mul, ← R.ofInt_mul,
      ← R.ofInt_add, ← R.ofInt_add, ← R.ofInt_add, ← R.ofInt_add] at h
  exact OCR.not_nonneg_neg15 R h

/-! ## 3. Proof 3: Exact Rational Two-Qubit Realization & Non-Cartesian `KernelO` -/

/-- Two-state qubit basis (no `Nat`-indexing). -/
inductive Bit where
  | b0 | b1

abbrev Qubit2 := Bit × Bit

def Mat2 := Bit → Bit → Int
def Mat4 := Qubit2 → Qubit2 → Int

def mul2 (A B : Mat2) : Mat2 := fun i j =>
  A i .b0 * B .b0 j + A i .b1 * B .b1 j

def kron (A B : Mat2) : Mat4 := fun p q =>
  A p.1 q.1 * B p.2 q.2

def mul4 (A B : Mat4) : Mat4 := fun p q =>
  A p (.b0, .b0) * B (.b0, .b0) q + A p (.b0, .b1) * B (.b0, .b1) q +
  A p (.b1, .b0) * B (.b1, .b0) q + A p (.b1, .b1) * B (.b1, .b1) q

def tr4 (A : Mat4) : Int :=
  A (.b0, .b0) (.b0, .b0) + A (.b0, .b1) (.b0, .b1) +
  A (.b1, .b0) (.b1, .b0) + A (.b1, .b1) (.b1, .b1)

def I2 : Mat2
  | .b0, .b0 => 1 | .b1, .b1 => 1 | .b0, .b1 => 0 | .b1, .b0 => 0

def X2 : Mat2
  | .b0, .b1 => 1 | .b1, .b0 => 1 | .b0, .b0 => 0 | .b1, .b1 => 0

def Z2 : Mat2
  | .b0, .b0 => 1 | .b1, .b1 => -1 | .b0, .b1 => 0 | .b1, .b0 => 0

/-- Scaled observables (scale 5): `A0 = 5X`, `A1 = 5Z`, `B0 = 3X + 4Z`, `B1 = 4X - 3Z`. -/
def A0_5 : Mat2 := fun i j => 5 * X2 i j
def A1_5 : Mat2 := fun i j => 5 * Z2 i j
def B0_5 : Mat2 := fun i j => 3 * X2 i j + 4 * Z2 i j
def B1_5 : Mat2 := fun i j => 4 * X2 i j - 3 * Z2 i j

/-- Scaled Bell density matrix `rho2 = 2 * |Φ+⟩⟨Φ+|` on `Bit × Bit`. -/
def rho2 : Mat4 := fun p q => I2 p.1 p.2 * I2 q.1 q.2

/-- Scale-10 spectral projectors `5*I2 ± M_5`. -/
def proj10 (M : Mat2) (s : Sign) : Mat2 := fun i j =>
  5 * I2 i j + signInt s * M i j

/-- Scale-200 Born probability `Tr(rho2 * (proj10 A sA ⊗ proj10 B sB)) = 200 * P(sA,sB)`. -/
def bornProb200 (A B : Mat2) (sA sB : Sign) : Int :=
  tr4 (mul4 rho2 (kron (proj10 A sA) (proj10 B sB)))

def contextSum200 (A B : Mat2) : Int :=
  bornProb200 A B .pos .pos + bornProb200 A B .pos .neg +
  bornProb200 A B .neg .pos + bornProb200 A B .neg .neg

/-- Scaled observable involutions: `M_5^2 = 25 * I2`. -/
theorem pyth_observables_involution (i j : Bit) :
    mul2 A0_5 A0_5 i j = 25 * I2 i j ∧
    mul2 A1_5 A1_5 i j = 25 * I2 i j ∧
    mul2 B0_5 B0_5 i j = 25 * I2 i j ∧
    mul2 B1_5 B1_5 i j = 25 * I2 i j := by
  cases i <;> cases j <;> decide

/-- Pure state checks: `Tr(rho2) = 2` and `rho2^2 = 2 * rho2`. -/
theorem rho2_pure_state :
    tr4 rho2 = 2 ∧ ∀ p q : Qubit2, mul4 rho2 rho2 p q = 2 * rho2 p q := by
  refine ⟨rfl, ?_⟩
  intro p q
  cases p with
  | mk p1 p2 =>
    cases q with
    | mk q1 q2 =>
      cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> decide

/-- Zero single-party marginals (uniform `1/2` local outcomes). -/
theorem pyth_zero_marginals :
    tr4 (mul4 rho2 (kron A0_5 I2)) = 0 ∧
    tr4 (mul4 rho2 (kron A1_5 I2)) = 0 ∧
    tr4 (mul4 rho2 (kron I2 B0_5)) = 0 ∧
    tr4 (mul4 rho2 (kron I2 B1_5)) = 0 := by
  decide

/-- Scale-25 correlators `(15, 20, 20, -15)` (doubled by `rho2` to `(30, 40, 40, -30)`),
    exact CHSH score `S25 = 70 > 50`, and satisfaction of the tilted quantum inequality
    `96*(15 + 20 + 20) - 64*(-15) = 6240 ≤ 6325`. -/
theorem pyth_correlators_and_score :
    tr4 (mul4 rho2 (kron A0_5 B0_5)) = 30 ∧
    tr4 (mul4 rho2 (kron A0_5 B1_5)) = 40 ∧
    tr4 (mul4 rho2 (kron A1_5 B0_5)) = 40 ∧
    tr4 (mul4 rho2 (kron A1_5 B1_5)) = -30 ∧
    (15 + 20 + 20 - (-15) : Int) = 70 ∧
    (50 : Int) < 70 ∧
    (96 * (15 + 20 + 20) - 64 * (-15) : Int) ≤ 5 * 1265 := by
  decide

/-- All 16 Born probabilities are strictly positive (`≥ 10` at scale 200, i.e. `≥ 1/20`)
    and sum to `200` (probability `1`) in every context `(x, y)`. -/
theorem pyth_born_probs_valid :
    (∀ sA sB : Sign,
      0 < bornProb200 A0_5 B0_5 sA sB ∧
      0 < bornProb200 A0_5 B1_5 sA sB ∧
      0 < bornProb200 A1_5 B0_5 sA sB ∧
      0 < bornProb200 A1_5 B1_5 sA sB) ∧
    contextSum200 A0_5 B0_5 = 200 ∧
    contextSum200 A0_5 B1_5 = 200 ∧
    contextSum200 A1_5 B0_5 = 200 ∧
    contextSum200 A1_5 B1_5 = 200 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro sA sB
    cases sA <;> cases sB <;> decide
  · decide
  · decide
  · decide
  · decide

/-! ### Non-Cartesian `KernelO` Marginal Collision -/

inductive SampleBox where
  | product
  | sharedCoin
  | pythagoreanQuantum
  | brokenToeNS
  | prBox

/-- Single-party biases at scale 5. The quantum row is computed from the matrices. -/
def marginalReport : SampleBox → Int × Int × Int × Int
  | .pythagoreanQuantum =>
    (tr4 (mul4 rho2 (kron A0_5 I2)) / 2, tr4 (mul4 rho2 (kron A1_5 I2)) / 2,
     tr4 (mul4 rho2 (kron I2 B0_5)) / 2, tr4 (mul4 rho2 (kron I2 B1_5)) / 2)
  | .product | .sharedCoin | .brokenToeNS | .prBox => (0, 0, 0, 0)

/-- Scale-25 joint correlators in order `(E00, E01, E10, E11)`. -/
def jointCorr25 : SampleBox → Int × Int × Int × Int
  | .product            => (0, 0, 0, 0)
  | .sharedCoin         => (25, 25, 25, 25)
  | .pythagoreanQuantum =>
    (tr4 (mul4 rho2 (kron A0_5 B0_5)) / 2, tr4 (mul4 rho2 (kron A0_5 B1_5)) / 2,
     tr4 (mul4 rho2 (kron A1_5 B0_5)) / 2, tr4 (mul4 rho2 (kron A1_5 B1_5)) / 2)
  | .brokenToeNS        => (20, 20, 20, -10)
  | .prBox              => (25, 25, 25, -25)

/-- The trace calculations give the quantum sample's two reports.
The factor of two in the traces comes from the normalization of `rho2`. -/
theorem pythagorean_sample_from_matrices :
    marginalReport .pythagoreanQuantum = (0, 0, 0, 0) ∧
    jointCorr25 .pythagoreanQuantum = (15, 20, 20, -15) :=
  ⟨rfl, rfl⟩

/-- Realizability at the supplied scale in the given Gram model. -/
def GramRealizesScaled {K V : Type} {R : OrderedCommRing K} (G : GramSpace R V)
    (scale : Int) (corr : Int × Int × Int × Int) : Prop :=
  let (a, b, c, d) := corr
  ∃ Q : QuantumCHSH R G,
    R.mul (R.ofInt scale) Q.E00 = R.ofInt a ∧
    R.mul (R.ofInt scale) Q.E01 = R.ofInt b ∧
    R.mul (R.ofInt scale) Q.E10 = R.ofInt c ∧
    R.mul (R.ofInt scale) Q.E11 = R.ofInt d

theorem broken_sample_not_gram_realizable {K V : Type} {R : OrderedCommRing K}
    (G : GramSpace R V) :
    let (a, b, c, d) := jointCorr25 .brokenToeNS
    ¬ GramRealizesScaled G 5 (a / 5, b / 5, c / 5, d / 5) := by
  rintro ⟨Q, h00, h01, h10, h11⟩
  exact broken_toe_chsh_impossible Q h00 h01 h10 h11

/-- Non-Cartesian composition obstruction: uniform marginals cannot factor joint correlations
    (separating Cartesian product from both LHV shared coin and two-qubit quantum box). -/
theorem marginals_do_not_factor_joint :
    KernelO marginalReport jointCorr25 .product .sharedCoin ∧
    KernelO marginalReport jointCorr25 .product .pythagoreanQuantum ∧
    ¬ Factors marginalReport jointCorr25 := by
  have hLHV : KernelO marginalReport jointCorr25 .product .sharedCoin :=
    ⟨rfl, by decide⟩
  have hQ : KernelO marginalReport jointCorr25 .product .pythagoreanQuantum := by
    refine ⟨rfl, ?_⟩
    rw [pythagorean_sample_from_matrices.2]
    decide
  exact ⟨hLHV, hQ, O_blocks_factors hLHV⟩

/-- Consolidated Proof 3 theorem. -/
theorem pythagorean_two_qubit_rational_realization :
    (∀ i j : Bit,
      mul2 A0_5 A0_5 i j = 25 * I2 i j ∧
      mul2 A1_5 A1_5 i j = 25 * I2 i j ∧
      mul2 B0_5 B0_5 i j = 25 * I2 i j ∧
      mul2 B1_5 B1_5 i j = 25 * I2 i j) ∧
    (tr4 rho2 = 2 ∧ ∀ p q : Qubit2, mul4 rho2 rho2 p q = 2 * rho2 p q) ∧
    (tr4 (mul4 rho2 (kron A0_5 I2)) = 0 ∧
     tr4 (mul4 rho2 (kron A1_5 I2)) = 0 ∧
     tr4 (mul4 rho2 (kron I2 B0_5)) = 0 ∧
     tr4 (mul4 rho2 (kron I2 B1_5)) = 0) ∧
    (tr4 (mul4 rho2 (kron A0_5 B0_5)) = 30 ∧
     tr4 (mul4 rho2 (kron A0_5 B1_5)) = 40 ∧
     tr4 (mul4 rho2 (kron A1_5 B0_5)) = 40 ∧
     tr4 (mul4 rho2 (kron A1_5 B1_5)) = -30) ∧
    (∀ sA sB : Sign,
      0 < bornProb200 A0_5 B0_5 sA sB ∧
      0 < bornProb200 A0_5 B1_5 sA sB ∧
      0 < bornProb200 A1_5 B0_5 sA sB ∧
      0 < bornProb200 A1_5 B1_5 sA sB) ∧
    ¬ Factors marginalReport jointCorr25 :=
  ⟨pyth_observables_involution,
   rho2_pure_state,
   pyth_zero_marginals,
   ⟨pyth_correlators_and_score.1, pyth_correlators_and_score.2.1,
    pyth_correlators_and_score.2.2.1, pyth_correlators_and_score.2.2.2.1⟩,
   pyth_born_probs_valid.1,
   marginals_do_not_factor_joint.2.2⟩

/-! ## 4. Axiom Audit Census (run locally with `lean`) -/

#print axioms classical_chsh_bound_and_c4_cohomology
#print axioms weightedChsh_bounds
#print axioms tsirelson_squared_bound
#print axioms tilted_chsh_quantum_nonneg
#print axioms broken_toe_chsh_impossible
#print axioms pythagorean_two_qubit_rational_realization
#print axioms marginals_do_not_factor_joint
#print axioms pythagorean_sample_from_matrices
#print axioms broken_sample_not_gram_realizable

end Target5QuantumBoundary

/-! Cross-checks between the research targets and the original synthesis. -/
namespace CrossChecks

open Target2Contracts Target3ConfluenceBoundary

/-- Does the target admit a half of 1? The quotient resolves that equation
while identifying 0 and 3. The identity retains all six residues. -/
def halfMod3 : Receipt (∃ x, add3 x x = .t1) mod3 where
  resolved := isTrue ⟨.t2,rfl⟩
  preserved := isFalse fun h => Z6.noConfusion (h .z0 .z3 rfl)

def halfMod6 : Receipt (∃ x, add6 x x = .z1) (fun x : Z6 => x) where
  resolved := isFalse (by rintro ⟨x,h⟩; cases x <;> cases h)
  preserved := isTrue fun _ _ h => h

theorem independent_verdicts :
    halfMod3.bits = (true,false) ∧ halfMod6.bits = (false,true) :=
  ⟨rfl,rfl⟩

open Target5QuantumBoundary MinusOneToTOE.TOE

def score (box : SampleBox) : Int :=
  let (a,b,c,d) := jointCorr25 box
  a + b + c - d

/-- The original example and the matrix example agree on the reported score.
Their four joint correlations are different. -/
theorem score_collision :
    jointCorr25 .brokenToeNS =
      (chshCorr false false, chshCorr false true, chshCorr true false, chshCorr true true) ∧
    score .brokenToeNS = chshScore chshCorr ∧ score .pythagoreanQuantum = 70 ∧
    MinusOneToTOE.AlephCore.KernelO score jointCorr25 .brokenToeNS .pythagoreanQuantum ∧
    ¬ MinusOneToTOE.AlephCore.Factors score jointCorr25 := by
  have h : MinusOneToTOE.AlephCore.KernelO score jointCorr25 .brokenToeNS .pythagoreanQuantum :=
    ⟨rfl,by decide⟩
  exact ⟨rfl,rfl,rfl,h,MinusOneToTOE.AlephCore.O_blocks_factors h⟩

#print axioms independent_verdicts
#print axioms score_collision
end CrossChecks

end Historical
