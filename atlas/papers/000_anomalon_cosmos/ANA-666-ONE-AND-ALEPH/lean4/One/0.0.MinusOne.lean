import Init

/-!
# MinusOne.lean — The Missing Primitive Beneath the Dual Triad

Zero-axiom constructive Lean 4 core (`Init` only, no Mathlib, no `sorry`, no `funext`,
no `propext`, no `Classical.choice`, no `Quot.sound`, no `omega`).
AuthorityEffect: None.

## 3-Round RBG Adversarial Audit Summary

* **Round 1 (Red → Blue → Green):**
  - *Red attack on draft `CutSystem`*: (1) `CutSystem.Inc := True` was vacuous and never used
    by the testbed theorems (`R`, `D3`, `scopeObstruction` bypassed the primitive);
    (2) `GluePath` omitted symmetry, smuggling in a directed reachability preorder instead of
    endpoint components; (3) pure positive-cut tokens cannot state `g3_not_transitive`
    (`¬ D 10 11 ∧ ¬ D 11 12 ∧ D 10 12`) without either an ambient carrier or an ad hoc marker.
  - *Blue repair*: Upgrade to **Port-Linked Polarized Confrontation** (`Confrontation`),
    whose primitive data are exhibited confrontation tokens `Tok`, two typed static port roles
    (`Role.adm`, `Role.dem`), an exhibited two-valued verdict (`Polarity.hit | .miss`), and an
    explicitly declared port-gluing relation `Glue : Port Tok → Port Tok → Prop`.
    Endpoint recovery (`LocusEq`) is explicitly priced as the reflexive-symmetric-transitive
    closure of `Glue`, and `g3`'s middle locus (`11`) is recovered natively from the glued ports
    of the two exhibited `miss` tokens — no container and no isolated marker hack.
  - *Green verification*: `singleWitness`, `g3System`, `scopeSystem`, and Lawvere self-pairing
    are all instantiated natively as `Confrontation` values.

* **Round 2 (Red → Blue → Green):**
  - *Red attack on gluing stratification & additive falsifier*:
    (1) Must separate *wiring identity* (`LocusEq`) from *observational indistinguishability*
    (`¬ HasHit`), and isolate the exact gluing tiers separating `singleWitness`, `scopeSystem`,
    `g3System`, and Lawvere's diagonal;
    (2) Draft §5.4 Falsifier 2 compared `(1, 1, 0)` vs `(1, 0, 0)`, which do NOT have identical
    cut support (`{e0, e1}` vs `{e0}`), invalidating the equal-support falsifier.
  - *Blue repair*:
    (1) Prove the 4-tier gluing stratification:
        - Tier 0 (`Unlinked`): `singleWitness` (`Δ_support = 2`, asymmetric, refutes symmetric apartness).
        - Tier 1 (`RolePreserving`): automatically implies `IrreflHit`; hosts `scopeSystem`
          (Projection Obstruction) and `bipartiteTable` (full cover, no Lawvere diagonal).
        - Tier 2 (cross-role `dem ↔ adm` with `IrreflHit`): hosts `g3System` (non-transitive `¬ HasHit`).
        - Tier 3 (`SelfPairing` + `Polarity.flip`): breaks `RolePreserving`/`IrreflHit` to unlock
          `confrontation_lawvere_missing_image` (and categorifies to `PointedMagmoidalDiag`).
    (2) Repair Falsifier 2 over `Z3` on the 3-cycle `C3`: `omegaExact = (z1, z2, z0)` vs
        `omegaNonExact = (z1, z1, z0)` have **identical nonzero cut support `{i0, i1}`**, yet
        `omegaExact` is exact (`d0`-coboundary) while `omegaNonExact` is non-exact (`d1 ≠ 0`).
  - *Green verification*: Constructive biconditional bridge (`bridge_decidable_rep_iff`) plus
    `constant_report_induces_projection_obstruction`, plus 3-patch LGGR (`I = 6`, All-Green)
    and 2-edge coupled carrier soundness (nontrivial `K_e`, All-Green → `I = 0`).

* **Round 3 (Red → Blue → Green):**
  - *Red attack on kernel & axiom hygiene*: Eliminate all Mathlib tactics, `simp` over `Prop`,
    `omega`, `funext`, and `Quot`; verify every finite case split and `Int.natAbs` elimination
    reduces definitionally in Lean 4's core kernel.
  - *Blue/Green lock*: Master audit theorem `minusOne_master_audit` and `#print axioms` census.
-/

set_option autoImplicit false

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

/-! ### 2.3 Testbed 3: `scope_obstruction` (Native `Confrontation` + Functional `One.Kernel`) -/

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

/-- Functional `One.Kernel` obstruction and decoder impossibility (`O_blocks_factors`). -/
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
