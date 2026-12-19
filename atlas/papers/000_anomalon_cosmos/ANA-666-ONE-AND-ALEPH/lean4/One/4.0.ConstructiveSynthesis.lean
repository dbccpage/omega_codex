import Init

/-!
# MinusOneToTOE.lean — Complete Constructive Synthesis:
# `? → MinusOne → One → Aleph → PrimitiveDifference → Lift/Forget → Cohomology/LGGR → TOE`

Zero-axiom constructive Lean 4 core (`Init` only; zero Mathlib, zero `sorry`,
zero `axiom`, zero `propext`, zero `funext`, zero `Classical.choice`, zero `Quot.sound`,
zero `omega`). Every theorem reduces purely inside Lean 4's core kernel.

AuthorityEffect: None. Genesis: None.

## Architectural Spine & Priced Admission Ledger

```text
  ? (Sub-MinusOne)     : PreMark.Read (Yoneda before tokens), EmptyCarrier vs Mark
        │                + 4 Joint-Minimality Ablation Theorems (F02 resolved)
        ▼
  MINUS ONE            : Port-Linked Polarized Confrontation (Tok, Role, Polarity, Glue)
        │                + F01 Exclusive-Verdict Repair & 4-Way Epistemic Audit
        │                + F03 Metalanguage Scope Fence & Rehousing Invariance
        │                + Confrontation Representation & Uniqueness Theorem
        ▼
  ONE (IR-1)           : Exact Functorial Bridge (`bitConfrontation_obstruction_iff_kernelO`)
        │                + O_blocks_factors, Joint minimal repair, AuthIncompleteness
        │                + Lawvere MissingImage vs ProjectionObstruction & Magmoidal Diag
        ▼
  ALEPH (IR-3 / IR-4)  : Rule polarity (removeObstruction | addStructure),
        │                Myhill–Nerode Future closure, SymbolGame refusal PartialSection,
        │                Constructive fin_pigeonhole → forced minimal lift (Capacity),
        │                ProductLoss (Algebra), Deductive Closure & Safety (Erasure)
        ▼
  PRIMITIVE DIFFERENCE : Pointed Initiality of d2 (from singleWitness), 9-axis separations,
        │                Apartness Schema Prices (Cotrans ↔ WLEM, Stable ↔ DNE),
        │                DiffObs / ZeroRel & LU non-injectivity
        ▼
  LIFT / FORGET &      : Free Lift–Forget Word NF (L^m ∘ F^n), noPair, lf_loss,
  COHOMOLOGY / LGGR      Arithmetic Obstruction–Lift Ladder (Tally → Signed.Diff → Ratio),
        │                Z3 Equal-Support Falsifier, Diff.norm C3 Exactness & IR-1 ≠ IR-2,
        │                3-Patch LGGR (All-Green, I=6) & Coupled Soundness (All-Green → I=0)
        ▼
  TOE (TOEV0 + Fence)  : Relativistic path reunion (3²+4²=5², ¬ fits 10 6),
                         Contextual CHSH excess (70 - 50 = 20), Odd-loop F2 sign defect,
                         Noncommuting coupled operator (comm = (-80, 0)),
                         Quantum X/Z order control (XZ = -ZX), 5-class Loss audit,
                         Two-end floor ≠ Nat-indexed Hilbert host,
                         Typed Physical Obligations & Certificate ≠ Authority Firewall.
```

## 3-Round RBG Adversarial Audit Summary

* **Round 1 (Red → Blue → Green) — Sub-MinusOne (`?`), F01, F02, F03, & Representation:**
  - *Red attacks*:
    - (F01) Old `PrimitiveProjectionObstruction` allowed a single clashing locus (`HasHit ∧ HasMiss`)
      to spoof a projection obstruction without two distinct loci.
    - (F02) Joint minimality of `(Tok, Role, Polarity, Glue)` had never been proved.
    - (F03) Avoiding a carrier of individuals still uses `Tok : Type u` in the host metalanguage.
    - (Rep) Needed the Confrontation Representation Theorem to prove expressive adequacy and
      uniqueness up to presentation equivalence.
  - *Blue repairs*:
    (1) Placed `PreMark.Read` + `EmptyCarrier`/`Mark` at `?` strictly below `MinusOne`, and proved
        four ablation theorems (`ablation_no_tok`, `ablation_single_role`, `ablation_no_polarity`,
        `ablation_no_glue`).
    (2) Exposed F01 via `incoherent_self_clash_spoofs_raw_collision`, defined `ExclusiveHit`/`ExclusiveMiss`,
        proved `coherent_no_clash`, and upgraded `PrimitiveProjectionObstruction` so it unconditionally
        forces `¬ LocusEq S.Glue a₁ a₂` (`primitive_obstruction_forces_distinct_loci`).
    (3) Formalized `ConfrontationIso` rehousing invariance (F03) and proved the constructive
        Confrontation Representation & Uniqueness Theorem (`canonical_sound_and_complete`,
        `canonical_covers_supported`, `confrontation_representation_unique`, `redundant_token_invisible`).
  - *Green verification*: All 4 epistemic states, 4 gluing tiers, and uniqueness compile with zero axioms.

* **Round 2 (Red → Blue → Green) — Exact Bridges `MinusOne → One → Aleph → PrimDiff → Lift/Forget → TOE`:**
  - *Red attacks*:
    (1) Need an exact biconditional functorial bridge between `MinusOne` and `One.Kernel`.
    (2) `Aleph.Capacity.fin_pigeonhole` and `One.Dual.Cycle.ir1_does_not_determine_ir2` in source files
        used `omega`, `funext`, and `Classical.choice`; rewriting on `↔` via `rw` silently introduces `propext`.
    (3) `PointedRelations.d2_initial` used `funext` via `hom_ext`.
  - *Blue repairs*:
    (1) Built `bitConfrontation π q` and proved `bitConfrontation_obstruction_iff_kernelO` (zero axioms).
    (2) Eliminated `omega`, `funext`, `Classical.choice`, and ALL `rw` over `↔` (`propext`-free!)
        using `Iff.trans`, `dif_pos`/`dif_neg`, and canonicalized signed differences (`Diff.norm`,
        `norm_eq_iff`, `natHalf_double`) on `C0`/`C1` triples.
    (3) Replaced `hom_ext` with extensional `HomEq` so `singleWitnessPtd_initial` and `d2_initial`
        require zero `funext`.

* **Round 3 (Red → Blue → Green) — Kernel Hygiene, TOE Couplings, & Sovereign Firewall:**
  - *Red attacks*: Guard against `TOEV0` pretending to derive physical GR/QM/continuum ontology or
    laundering verification certificates into authorization.
  - *Blue/Green lock*: Fenced `TOEV0.Target` via data-bearing `Obligation` (no default instances),
    proved `ends_blocks_hilbert_hosts`, `certificate_gap`, `open_fiber_supplies_no_authority`,
    and locked the entire chain in `grand_synthesis_audit` with a complete `#print axioms` census.
-/

set_option autoImplicit false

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
    SECTION 2 : `MinusOne → One` — EXACT FUNCTORIAL BRIDGE, `One.Kernel` (IR-1),
    AUTHORIZATION INCOMPLETENESS, & LAWVERE / PROJECTION SEPARATION
============================================================================ -/

namespace One

open MinusOne

/-- Functional `One.Kernel` obstruction: equal report, unequal demand. -/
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

/-! ### 2.1 Exact Functorial Bridge: `MinusOne ↔ One.Kernel` -/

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

/-- Exact Functorial Bridge (`MinusOne ↔ One.Kernel`):
    For EVERY carrier `X` (including `Empty`), a `PrimitiveProjectionObstruction` in
    the Tier-1 coherent confrontation `bitConfrontation π q` exists IF AND ONLY IF
    a `One.Kernel.KernelO` witness exists! Zero axioms (zero `propext`). -/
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

end One

/-! ============================================================================
    SECTION 3 : `One → Aleph` — RULES, MYHILL–NERODE DYNAMICS (IR-3),
    CONSTRUCTIVE CAPACITY PIGEONHOLE, PRODUCT LOSS, & ERASURE CLOSURE (IR-4)
============================================================================ -/

namespace Aleph

open _root_.MinusOneToTOE.One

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
    forcing an explicit `One.KernelO` obstruction and blocking all decoders. -/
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

open MinusOne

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

open MinusOne _root_.MinusOneToTOE.One

/-! ### 5.1 Free Lift–Forget Word Algebra (`One.Dual.Words`) -/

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

open _root_.MinusOneToTOE.One LiftForgetAndCohomology

/-! ### 6.1 Relativistic Path Reunion (`One.LocalCuts.reunion`) -/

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

/-! ### 6.2 Three-Channel Defect Coupling & Quantum X/Z Order Control (`One.TOEV0`) -/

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

/-! ### 6.3 Five-Class Loss Audit (`One.TOEV0.Loss`) -/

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
        (∃ qp : MinusOne.Port (Bool × Bool), One.BitDem qp ∧
          MinusOne.PrimitiveProjectionObstruction (One.bitConfrontation π q) One.BitRep qp) ↔
        ∃ a b : Bool, One.KernelO π q a b) ∧
      ¬ One.Factors One.contentOnly One.scopeOf ∧
      ¬ One.Factors One.selfReceipt One.toyValid ∧
      (One.MissingImage (fun _ _ : Bool => false) (fun _ => true) ∧
        ¬ One.ProjectionObstruction (fun g : Bool → Bool => g) (fun g => g false)) ∧
      ((∀ g : Bool → Unit, ¬ One.MissingImage (fun _ _ : Bool => ()) g) ∧
        One.ProjectionObstruction (fun _ : Bool => ()) (fun b : Bool => b))) ∧
    -- [3] One → Aleph: Constructive pigeonhole + ProductLoss + Erasure unfounded cycle
    ((∀ f : Fin 3 → Fin 2, ∃ i j : Fin 3, i ≠ j ∧ f i = f j) ∧
      ¬ One.Factors (fun s : Nat × Nat × Nat => (Aleph.dot3 (1, 1, 0) s, Aleph.dot3 (1, 0, 1) s))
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
          One.Factors LiftForgetAndCohomology.d0N need ↔
          One.Factors LiftForgetAndCohomology.d0Ntwice need) ∧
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
      ¬ One.Factors TOE.Decision.certified TOE.Decision.permitted ∧
      ¬ (∀ (OpenFiber Authority : Prop), OpenFiber → Authority)) :=
  ⟨⟨SubMinusOne.no_empty_reader, SubMinusOne.mark_ne_empty, SubMinusOne.no_anonymous_choice⟩,
   ⟨MinusOne.incoherent_self_clash_spoofs_raw_collision,
    MinusOne.single_oriented_witness_consistent,
    MinusOne.g3_not_transitive⟩,
   ⟨fun π q => One.bitConfrontation_obstruction_iff_kernelO π q,
    One.scope_not_decodable,
    One.self_receipt_blocks_authorization,
    One.missing_image_without_projection_obstruction,
    One.projection_obstruction_without_missing_image⟩,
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
#print axioms One.bitConfrontation_obstruction_iff_kernelO
#print axioms One.bridge_decidable_rep_iff
#print axioms One.constant_report_induces_projection_obstruction
#print axioms One.magmoidal_lawvere_fixed_point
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
