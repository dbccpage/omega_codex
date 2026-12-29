```markdown
# `0.0.0.0.0.MinusOne.lean`

```lean
import Init

/-!
# Aleph.MinusOne — Port-Linked Polarized Confrontation

This module defines port gluing, coherent verdicts and the conditions
under which a shared demand distinguishes two observationally equivalent loci.
The theorem-level axiom census lists the trust base.

Provenance: consolidated from
`atlas/ANA-000-ALEPH/lean4/AlephCore/0.0.MinusOne.lean` (historical staging path, retired 2026-12-27)
and `One/4.0.ConstructiveSynthesis.lean` (canonical target: `fm/lean/Aleph/Core/4.0.ConstructiveSynthesis.lean`; `F01` exclusive-verdict repair,
`4`-tier gluing stratification, Lawvere self-pairing theorem, and exact
`bitConfrontation` bridge into functional `KernelO`).

AuthorityEffect: None.
Terms: exhibited confrontation tokens `Tok`, two static port roles (`Role.adm`,
`Role.dem`), two-valued verdict (`Polarity.hit | .miss`), and an explicitly
declared port-gluing relation `Glue : Port Tok → Port Tok → Prop`.

Host Terms, priced: Lean universes `Type u`, `Prop`, dependent functions,
identity, and inductives (`Role`, `Polarity`, and `Bool` in the bit bridge
and projection-obstruction testbeds). `Confrontation` is a Lean-internal
model of the occurrence/confrontation primitive, not a pre-Lean bottom:
`Tok` is a Lean type, `verdict` is a total function, and `Glue` is
`Prop`-valued, so partial formation of confrontations is modelled, not
achieved. Anthology copies of this material under other names (a
`BottomMost`/`Seam` assembly, duplicate finite `MinusOneResearch` roots)
are not owners and are not added.
-/

set_option autoImplicit false

namespace Aleph.MinusOne

universe u v w

/-! ## Section 1: Primitive Confrontation & Priced Gluing Contracts -/

/-- Two static, oriented roles on a confrontation token. No temporal order is assumed. -/
inductive Role where
  | adm
  | dem
  deriving DecidableEq, Repr

/-- A port occurrence belongs strictly to a token and carries one of the two roles. -/
structure Port (Tok : Type u) where
  tok  : Tok
  role : Role
  deriving DecidableEq, Repr

/-- Exhibited confrontation polarity. Unconfronted pairs simply have no token (open-world). -/
inductive Polarity where
  | hit
  | miss
  deriving DecidableEq, Repr

/-- Fixed-point-free polarity twist. -/
def Polarity.flip : Polarity → Polarity
  | .hit  => .miss
  | .miss => .hit

theorem Polarity.flip_fpf (p : Polarity) : p.flip ≠ p := by
  cases p <;> intro h <;> cases h

theorem Polarity.flip_involutive (p : Polarity) : p.flip.flip = p := by
  cases p <;> rfl

/-- Raw MinusOne primitive: exhibited polarized confrontation tokens plus `Glue`. -/
structure Confrontation : Type (u + 1) where
  Tok     : Type u
  verdict : Tok → Polarity
  Glue    : Port Tok → Port Tok → Prop

/-- Explicitly priced endpoint recovery: reflexive-symmetric-transitive closure of `Glue`.
    Recovers wiring identity, NOT observational equivalence. -/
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

/-- Tier 0: No port gluing at all (isolated tokens). -/
def Unlinked (S : Confrontation.{u}) : Prop :=
  ∀ p q : Port S.Tok, ¬ S.Glue p q

/-- Tier 1: Gluing only links ports of the same role (strict bipartite separation). -/
def RolePreserving (S : Confrontation.{u}) : Prop :=
  ∀ p q : Port S.Tok, S.Glue p q → p.role = q.role

/-- Tier 2 contract: No `hit` token has its `adm` and `dem` ports glued into one locus. -/
def IrreflHit (S : Confrontation.{u}) : Prop :=
  ∀ t : S.Tok, S.verdict t = .hit → ¬ LocusEq S.Glue ⟨t, .adm⟩ ⟨t, .dem⟩

/-- Outcome-determinacy contract: glued port-pairs cannot carry opposite verdicts. -/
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
  · intro h
    cases h
    exact .refl _

theorem rolePreserving_preserves_role {S : Confrontation.{u}} (hrp : RolePreserving S)
    {p q : Port S.Tok} (h : LocusEq S.Glue p q) : p.role = q.role :=
  locusEq_invariant S.Glue (fun x => x.role) hrp h

theorem rolePreserving_implies_irreflHit {S : Confrontation.{u}} (hrp : RolePreserving S) :
    IrreflHit S := by
  intro t _ hEq
  have hr : Role.adm = Role.dem := rolePreserving_preserves_role hrp hEq
  cases hr

theorem coherent_opposite_verdict_separates_adm {S : Confrontation.{u}} (hCoh : Coherent S)
    {t₁ t₂ : S.Tok}
    (hdem : LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩)
    (hne : S.verdict t₁ ≠ S.verdict t₂) :
    ¬ LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ := by
  intro hadm
  exact hne (hCoh t₁ t₂ hadm hdem)

/-! ## Section 2: Incidence, Exclusive Verdicts (F01 Repair), and Obstruction -/

def HasHit (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .hit ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

def HasMiss (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  ∃ t : S.Tok, S.verdict t = .miss ∧
    LocusEq S.Glue ⟨t, .adm⟩ a ∧ LocusEq S.Glue ⟨t, .dem⟩ d

/-- F01 repair: exclusive verdicts rule out a single clashing locus spoofing a collision. -/
def ExclusiveHit (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  HasHit S a d ∧ ¬ HasMiss S a d

def ExclusiveMiss (S : Confrontation.{u}) (a d : Port S.Tok) : Prop :=
  HasMiss S a d ∧ ¬ HasHit S a d

theorem coherent_no_clash {S : Confrontation.{u}} (hCoh : Coherent S)
    {a d : Port S.Tok} (hh : HasHit S a d) (hm : HasMiss S a d) : False := by
  cases hh with
  | intro t₁ h₁ =>
    cases hm with
    | intro t₂ h₂ =>
      have hadm : LocusEq S.Glue ⟨t₁, .adm⟩ ⟨t₂, .adm⟩ := .trans h₁.2.1 h₂.2.1.symm
      have hdem : LocusEq S.Glue ⟨t₁, .dem⟩ ⟨t₂, .dem⟩ := .trans h₁.2.2 h₂.2.2.symm
      have hv : S.verdict t₁ = S.verdict t₂ := hCoh t₁ t₂ hadm hdem
      have hbad : Polarity.hit = Polarity.miss := Eq.trans h₁.1.symm (Eq.trans hv h₂.1)
      cases hbad

theorem coherent_hasHit_to_exclusive {S : Confrontation.{u}} (hCoh : Coherent S)
    {a d : Port S.Tok} (hh : HasHit S a d) : ExclusiveHit S a d :=
  ⟨hh, fun hm => coherent_no_clash hCoh hh hm⟩

theorem coherent_hasMiss_to_exclusive {S : Confrontation.{u}} (hCoh : Coherent S)
    {a d : Port S.Tok} (hm : HasMiss S a d) : ExclusiveMiss S a d :=
  ⟨hm, fun hh => coherent_no_clash hCoh hh hm⟩

theorem irreflHit_forbids_self_hit {S : Confrontation.{u}} (hirr : IrreflHit S)
    (a : Port S.Tok) : ¬ HasHit S a a := by
  intro h
  cases h with
  | intro t ht =>
    exact hirr t ht.1 (.trans ht.2.1 ht.2.2.symm)

def ProfileCollision (S : Confrontation.{u}) (Rep : Port S.Tok → Prop)
    (a₁ a₂ : Port S.Tok) : Prop :=
  ∀ r : Port S.Tok, Rep r →
    (HasHit S a₁ r ↔ HasHit S a₂ r) ∧ (HasMiss S a₁ r ↔ HasMiss S a₂ r)

/-- Exclusive-verdict primitive projection obstruction (pre-map, pre-equality). -/
def PrimitiveProjectionObstruction (S : Confrontation.{u})
    (Rep : Port S.Tok → Prop) (q : Port S.Tok) : Prop :=
  ∃ a₁ a₂ : Port S.Tok,
    ProfileCollision S Rep a₁ a₂ ∧ ExclusiveHit S a₁ q ∧ ExclusiveMiss S a₂ q

/-- Upgraded F01 soundness: forces two distinct recovered loci `¬ LocusEq S.Glue a₁ a₂`. -/
theorem primitive_obstruction_forces_distinct_loci {S : Confrontation.{u}}
    {Rep : Port S.Tok → Prop} {q : Port S.Tok}
    (h : PrimitiveProjectionObstruction S Rep q) :
    ∃ a₁ a₂ : Port S.Tok,
      ¬ LocusEq S.Glue a₁ a₂ ∧ ProfileCollision S Rep a₁ a₂ ∧
      ExclusiveHit S a₁ q ∧ ExclusiveMiss S a₂ q := by
  cases h with
  | intro a₁ h1 =>
    cases h1 with
    | intro a₂ h2 =>
      refine ⟨a₁, a₂, ?_, h2.1, h2.2.1, h2.2.2⟩
      intro hEq
      cases h2.2.1.1 with
      | intro t ht =>
        have hm : HasMiss S a₁ q := by
          cases h2.2.2.1 with
          | intro t₂ ht₂ =>
            exact ⟨t₂, ht₂.1, .trans ht₂.2.1 hEq.symm, ht₂.2.2⟩
        exact h2.2.1.2 hm

/-! ## Section 3: Canonical Finite Witnesses (`singleWitness`, `g3System`, `SelfPairing`) -/

/-- One `hit` token, empty gluing (`Unlinked`). Minimal support (`adm` ≠ `dem`). -/
def singleWitness : Confrontation.{0} where
  Tok     := Unit
  verdict := fun _ => .hit
  Glue    := fun _ _ => False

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
  intro h
  cases h with
  | intro t ht =>
    have hEq : Port.mk t .adm = Port.mk () .dem :=
      (unlinked_locusEq_iff singleWitness_unlinked _ _).mp ht.2.1
    cases hEq

/-- No symmetric relation can coincide with `HasHit singleWitness`. -/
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

theorem g3_not_rolePreserving : ¬ RolePreserving g3System := by
  intro hrp
  have hr : Role.dem = Role.adm := hrp _ _ .share11
  cases hr

def g3Loc10 : Port G3Tok := ⟨.t01, .adm⟩
def g3Loc11 : Port G3Tok := ⟨.t01, .dem⟩
def g3Loc12 : Port G3Tok := ⟨.t12, .dem⟩

/-- Bare non-hit is non-transitive (`10–11` miss, `11–12` miss, `10–12` hit). -/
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

/-- Tier-3 diagonal cost: self-pairing supplying a token glued to `a` on both ports. -/
structure SelfPairing (S : Confrontation.{u}) (Rows : Port S.Tok → Prop) where
  diagTok : (a : Port S.Tok) → Rows a → S.Tok
  adm_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .adm⟩ a
  dem_eq  : ∀ a (ha : Rows a), LocusEq S.Glue ⟨diagTok a ha, .dem⟩ a

/-- A self-pairing reuses its two ports. Under hit-irreflexivity every
supplied diagonal token must therefore miss. -/
theorem selfPairing_misses_of_irreflHit {S : Confrontation.{u}} {Rows : Port S.Tok → Prop}
    (irrefl : IrreflHit S) (pairing : SelfPairing S Rows) (a : Port S.Tok) (ha : Rows a) :
    S.verdict (pairing.diagTok a ha) = .miss := by
  cases verdict : S.verdict (pairing.diagTok a ha) with
  | miss => rfl
  | hit => exact (irrefl _ verdict (.trans (pairing.adm_eq a ha) (pairing.dem_eq a ha).symm)).elim

def diagSpec {S : Confrontation.{u}} {Rows : Port S.Tok → Prop}
    (P : SelfPairing S Rows) (a : Port S.Tok) (ha : Rows a) : Polarity :=
  (S.verdict (P.diagTok a ha)).flip

/-- Tier-2/Tier-3 collapse lemma: if both `IrreflHit` (Tier 2) and `SelfPairing`
(Tier 3) hold, every diagonal token has verdict `.miss`. Consequently
`diagSpec` is identically `.hit` and `confrontation_lawvere_missing_image`
reduces to `irreflHit_forbids_self_hit`. Non-trivial Lawvere diagonalization
requires dropping `IrreflHit`. -/
theorem irreflHit_selfPairing_forces_miss (S : Confrontation.{u})
    (hirr : IrreflHit S) (Rows : Port S.Tok → Prop) (P : SelfPairing S Rows)
    (a : Port S.Tok) (ha : Rows a) :
    S.verdict (P.diagTok a ha) = .miss := by
  cases hv : S.verdict (P.diagTok a ha) with
  | miss => rfl
  | hit =>
    exact False.elim (hirr (P.diagTok a ha) hv (.trans (P.adm_eq a ha) (P.dem_eq a ha).symm))

theorem confrontation_lawvere_missing_image
    (S : Confrontation.{u}) (hCoh : Coherent S)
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
          have hveq := hCoh t (P.diagTok a ha) hadm hdem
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
          have hveq := hCoh t (P.diagTok a ha) hadm hdem
          have hbad : Polarity.hit = Polarity.miss :=
            Eq.trans ht.1.symm (Eq.trans hveq hv)
          cases hbad

/-! ## Lawvere: functional diagonal argument and confrontation audit -/

/-- Functional Lawvere diagonal argument.

Given `E : A → A → Y` and `t : Y → Y`, define the diagonal specification
`d(x) = t(E x x)`. If some row `a` represents `d`, i.e.
`∀ x, E a x = d x`, then evaluating at `x = a` gives
`E a a = t (E a a)`, so `t` has the fixed point `E a a`.

Supplied structure: `E`, `t`, and a representing row `a`.
Recovered structure: a fixed point of `t`.
Essential assumptions: diagonal self-application `E a a`; totality of `E`.
Host-language commitments: `Type`, `→`, `Eq`, existential elimination.
-/
theorem functionalDiagonalFixedPoint {A Y : Type} (E : A → A → Y) (t : Y → Y)
    (hrep : ∃ a : A, ∀ x : A, E a x = t (E x x)) :
    ∃ y : Y, t y = y := by
  obtain ⟨a, ha⟩ := hrep
  have h : E a a = t (E a a) := ha a
  exact ⟨E a a, by
    have h₁ : t (E a a) = E a a := h.symm
    exact h₁
  ⟩

/-- Fixed-point-free missing-image result (restates `diagonal_not_represented`
   as an implication). -/
theorem fixedPointFree_missingImage {A Y : Type} (E : A → A → Y) (t : Y → Y)
    (free : ∀ y : Y, t y ≠ y) :
    MissingImage E (fun x => t (E x x)) :=
  diagonal_not_represented E t free

/-- Functional Lawvere fixed-point theorem: if every function `A → Y` is
represented by some row of `E`, then every endomorphism `t : Y → Y` has a
fixed point. No nonemptiness assumption on `A` is needed.

Supplied structure: `E`, total representability hypothesis, `t`.
Recovered structure: a fixed point of `t`.
Essential assumptions: total representability; diagonal self-application.
Host-language commitments: `Type`, `→`, `∀`, `∃`.
-/
theorem functionalLawvere_fixedPoint {A Y : Type} (E : A → A → Y)
    (hrep : ∀ (g : A → Y), ∃ a : A, ∀ x : A, E a x = g x) (t : Y → Y) :
    ∃ y : Y, t y = y := by
  have hdiag : ∃ a : A, ∀ x : A, E a x = t (E x x) := hrep (fun x => t (E x x))
  exact functionalDiagonalFixedPoint E t hdiag

/-! ## Confrontation-based Lawvere: audit of incidence versus evaluation

Four notions are kept distinct:

1. Partial witnessed incidence: `HasHit S a c` / `HasMiss S a c`. These are
   existential statements mediated by `LocusEq`. They are not a total table on
   port pairs.

2. Coherent witnessed incidence: the same, plus `Coherent`, which forces
   verdict agreement across recovered loci. Still partial and existential.

3. Total functional evaluation: a total function `E : A → A → Y` such that
   every pair `(a, x)` has a definite value `E a x`. This is the setting of
   `diagonal_not_represented` and `functionalLawvere_fixedPoint`.

4. Supplied diagonal self-pairing: `SelfPairing` externally supplies `diagTok`
   for each row. It is not derived from a total function.

`confrontation_lawvere_missing_image` uses (1), (2) and (4) to rule out a
single port representing every diagonal spec. It does not yield a total
functional evaluation `E : Port S.Tok → Port S.Tok → Polarity`, because
`HasHit` is partial and `LocusEq` is not assumed functional or decidable.
Passing from confrontation incidence to functional evaluation would require
additional hypotheses, e.g. a total evaluation map together with decidability
of the lifted incidence. No such map is assumed here, and no new primitive is
introduced to bridge the gap.

-/

/-! ## The Boolean report obstruction as an incidence collision -/

def KernelO {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (demand : X → Q) (a b : X) : Prop :=
  report a = report b ∧ demand a ≠ demand b

inductive BitTok (X : Type u) : Type u where
  | obs (x : X)
  | dem (x : X)

inductive BitGlue {X : Type u} {R : Type v} (π : X → R) :
    Port (BitTok X) → Port (BitTok X) → Prop where
  | sameRep {x y : X} : π x = π y → BitGlue π ⟨.obs x, .dem⟩ ⟨.obs y, .dem⟩
  | sameX (x : X) : BitGlue π ⟨.obs x, .adm⟩ ⟨.dem x, .adm⟩
  | sameDem (x y : X) : BitGlue π ⟨.dem x, .dem⟩ ⟨.dem y, .dem⟩

def bitConfrontation {X : Type u} {R : Type v} (π : X → R) (q : X → Bool) :
    Confrontation.{u} where
  Tok := BitTok X
  verdict := fun
    | .obs _ => .miss
    | .dem x => if q x then .hit else .miss
  Glue := BitGlue π

def bitRep {X : Type u} : Port (BitTok X) → Prop
  | ⟨.obs _, .dem⟩ => True
  | _ => False

private def bitAdmX {X : Type u} : Port (BitTok X) → Option X
  | ⟨.obs x, .adm⟩ => some x
  | ⟨.dem x, .adm⟩ => some x
  | ⟨_, .dem⟩      => none

private def bitRepValue {X : Type u} {R : Type v} (π : X → R) :
    Port (BitTok X) → Option R
  | ⟨.obs x, .dem⟩ => some (π x)
  | _              => none

private def bitDemand {X : Type u} : Port (BitTok X) → Bool
  | ⟨.dem _, .dem⟩ => true
  | _ => false

private theorem bitAdmX_eq {X : Type u} {R : Type v} {π : X → R}
    {p q : Port (BitTok X)} (h : LocusEq (BitGlue π) p q) : bitAdmX p = bitAdmX q :=
  locusEq_invariant (BitGlue π) bitAdmX (fun _ _ edge => by cases edge <;> rfl) h

private theorem bitRepValue_eq {X : Type u} {R : Type v} {π : X → R}
    {p q : Port (BitTok X)} (h : LocusEq (BitGlue π) p q) :
    bitRepValue π p = bitRepValue π q :=
  locusEq_invariant (BitGlue π) (bitRepValue π) (fun _ _ edge => by
    cases edge with
    | sameRep same => exact congrArg some same
    | sameX _ => rfl
    | sameDem _ _ => rfl) h

private theorem bitDemand_eq {X : Type u} {R : Type v} {π : X → R}
    {p q : Port (BitTok X)} (h : LocusEq (BitGlue π) p q) : bitDemand p = bitDemand q :=
  locusEq_invariant (BitGlue π) bitDemand (fun _ _ edge => by cases edge <;> rfl) h

theorem bitConfrontation_coherent {X : Type u} {R : Type v} (π : X → R) (q : X → Bool) :
    Coherent (bitConfrontation π q) := by
  intro t₁ t₂ adm dem
  have x := bitAdmX_eq adm
  have demand := bitDemand_eq dem
  cases t₁ <;> cases t₂
  · rfl
  · cases demand
  · cases demand
  · exact congrArg (fun a => if q a then Polarity.hit else Polarity.miss) (Option.some.inj x)

private theorem bit_rep_no_hit {X : Type u} {R : Type v} (π : X → R) (q : X → Bool)
    (a r : X) : ¬ HasHit (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.obs r, .dem⟩ := by
  rintro ⟨t, hit, _, dem⟩
  have tag := bitDemand_eq dem
  cases t
  · cases hit
  · cases tag

private theorem bit_rep_miss_iff {X : Type u} {R : Type v} (π : X → R) (q : X → Bool)
    (a r : X) :
    HasMiss (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.obs r, .dem⟩ ↔ π a = π r := by
  constructor
  · rintro ⟨t, _, adm, dem⟩
    have x := bitAdmX_eq adm
    have tag := bitDemand_eq dem
    have val := bitRepValue_eq dem
    cases t with
    | obs b => exact (congrArg π (Option.some.inj x)).symm.trans (Option.some.inj val)
    | dem b => cases tag
  · intro same
    exact ⟨.obs a, rfl, .fwd (.sameX a), .fwd (.sameRep same)⟩

theorem bit_profile_collision_iff {X : Type u} {R : Type v} (π : X → R) (q : X → Bool)
    (a b : X) :
    ProfileCollision (bitConfrontation π q) bitRep ⟨.dem a, .adm⟩ ⟨.dem b, .adm⟩ ↔
      π a = π b := by
  constructor
  · intro collision
    have miss := (bit_rep_miss_iff π q a a).mpr rfl
    exact ((bit_rep_miss_iff π q b a).mp ((collision ⟨.obs a, .dem⟩ trivial).2.mp miss)).symm
  · intro same r isRep
    rcases r with ⟨t, role⟩
    cases t <;> cases role
    case obs.dem r =>
      exact ⟨⟨fun h => (bit_rep_no_hit π q a r h).elim,
                fun h => (bit_rep_no_hit π q b r h).elim⟩,
        (bit_rep_miss_iff π q a r).trans
          ((Iff.intro (fun h => same.symm.trans h) (fun h => same.trans h)).trans
            (bit_rep_miss_iff π q b r).symm)⟩
    all_goals exact False.elim isRep

private theorem bit_demand_hit_iff {X : Type u} {R : Type v} (π : X → R) (q : X → Bool)
    (a c : X) :
    ExclusiveHit (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem c, .dem⟩ ↔ q a = true := by
  constructor
  · rintro ⟨⟨t, hit, adm, dem⟩, _⟩
    have h := bitAdmX_eq adm
    have tag := bitDemand_eq dem
    cases t with
    | obs b => cases tag
    | dem b =>
      have same : b = a := Option.some.inj h
      subst b
      cases bval : q a with
      | true => rfl
      | false => change (if q a then Polarity.hit else .miss) = .hit at hit; rw [bval] at hit; cases hit
  · intro hit
    apply coherent_hasHit_to_exclusive (bitConfrontation_coherent π q)
    exact ⟨.dem a, by change (if q a then Polarity.hit else .miss) = .hit; rw [hit]; rfl,
      .refl _, .fwd (.sameDem a c)⟩

private theorem bit_demand_miss_iff {X : Type u} {R : Type v} (π : X → R) (q : X → Bool)
    (a c : X) :
    ExclusiveMiss (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem c, .dem⟩ ↔ q a = false := by
  constructor
  · rintro ⟨⟨t, miss, adm, dem⟩, _⟩
    have h := bitAdmX_eq adm
    have tag := bitDemand_eq dem
    cases t with
    | obs b => cases tag
    | dem b =>
      have same : b = a := Option.some.inj h
      subst b
      cases bval : q a with
      | false => rfl
      | true => change (if q a then Polarity.hit else .miss) = .miss at miss; rw [bval] at miss; cases miss
  · intro miss
    apply coherent_hasMiss_to_exclusive (bitConfrontation_coherent π q)
    exact ⟨.dem a, by change (if q a then Polarity.hit else .miss) = .miss; rw [miss]; rfl,
      .refl _, .fwd (.sameDem a c)⟩

/-- Two report-equivalent source loci have opposite exclusive verdicts at
one shared demand locus, in either orientation. -/
theorem bitConfrontation_obstruction_iff_kernelO {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) (a b : X) :
    (ProfileCollision (bitConfrontation π q) bitRep ⟨.dem a, .adm⟩ ⟨.dem b, .adm⟩ ∧
      ((ExclusiveHit (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem a, .dem⟩ ∧
        ExclusiveMiss (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem a, .dem⟩) ∨
       (ExclusiveMiss (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem a, .dem⟩ ∧
        ExclusiveHit (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem a, .dem⟩))) ↔
    KernelO π q a b := by
  rw [bit_profile_collision_iff, bit_demand_hit_iff, bit_demand_miss_iff,
    bit_demand_miss_iff, bit_demand_hit_iff]
  have boolOpposite (x y : Bool) :
      ((x = true ∧ y = false) ∨ (x = false ∧ y = true)) ↔ x ≠ y := by
    cases x <;> cases y <;> decide
  exact and_congr Iff.rfl (boolOpposite (q a) (q b))

theorem bit_kernelO_to_primitive {X : Type u} {R : Type v} {π : X → R} {q : X → Bool}
    {a b : X} (h : KernelO π q a b) :
    PrimitiveProjectionObstruction (bitConfrontation π q) bitRep ⟨.dem a, .dem⟩ := by
  obtain ⟨collision, verdicts⟩ := (bitConfrontation_obstruction_iff_kernelO π q a b).mpr h
  rcases verdicts with ⟨hit, miss⟩ | ⟨miss, hit⟩
  · exact ⟨_, _, collision, hit, miss⟩
  · exact ⟨_, _, fun r hr => ⟨(collision r hr).1.symm, (collision r hr).2.symm⟩, hit, miss⟩

/-- Every primitive collision at the shared demand arises from unequal
input bits in the same report fiber. -/
theorem bit_primitive_to_kernelO {X : Type u} {R : Type v} {π : X → R} {q : X → Bool}
    {c : X} (h : PrimitiveProjectionObstruction (bitConfrontation π q) bitRep ⟨.dem c, .dem⟩) :
    ∃ a b, KernelO π q a b := by
  obtain ⟨left, right, collision, hit, miss⟩ := h
  obtain ⟨t, verdict, adm, dem⟩ := hit.1
  obtain ⟨t', verdict', adm', dem'⟩ := miss.1
  have tag := bitDemand_eq dem
  have tag' := bitDemand_eq dem'
  cases t with
  | obs _ => cases tag
  | dem a =>
    cases t' with
    | obs _ => cases tag'
    | dem b =>
      have profiles : ProfileCollision (bitConfrontation π q) bitRep
          ⟨.dem a, .adm⟩ ⟨.dem b, .adm⟩ := by
        intro r hr
        have ⟨hHit, hMiss⟩ := collision r hr
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · rintro ⟨x, vx, ax, dx⟩
          obtain ⟨y, vy, ay, dy⟩ := hHit.mp ⟨x, vx, .trans ax adm, dx⟩
          exact ⟨y, vy, .trans ay adm'.symm, dy⟩
        · rintro ⟨x, vx, ax, dx⟩
          obtain ⟨y, vy, ay, dy⟩ := hHit.mpr ⟨x, vx, .trans ax adm', dx⟩
          exact ⟨y, vy, .trans ay adm.symm, dy⟩
        · rintro ⟨x, vx, ax, dx⟩
          obtain ⟨y, vy, ay, dy⟩ := hMiss.mp ⟨x, vx, .trans ax adm, dx⟩
          exact ⟨y, vy, .trans ay adm'.symm, dy⟩
        · rintro ⟨x, vx, ax, dx⟩
          obtain ⟨y, vy, ay, dy⟩ := hMiss.mpr ⟨x, vx, .trans ax adm', dx⟩
          exact ⟨y, vy, .trans ay adm.symm, dy⟩
      refine ⟨a, b, (bit_profile_collision_iff π q a b).mp profiles, ?_⟩
      intro same
      change (if q a then Polarity.hit else .miss) = .hit at verdict
      change (if q b then Polarity.hit else .miss) = .miss at verdict'
      exact Polarity.noConfusion (verdict.symm.trans ((congrArg
        (fun x => if x then Polarity.hit else .miss) same).trans verdict'))

/-! ## Section 6: Recovered paper-local MinusOne content (PR #1584)

Migrated from `atlas/ANA-000-ALEPH/lean4/AlephCore/0.0.MinusOne.lean`
(historical staging path, retired 2026-12-27; namespace `MinusOne`) after declaration-level census: scope system,
bipartite escape, Lawvere/projection-obstruction separation, magmoidal
diagonal, kernel/image incidence, and coupled two-edge kernels were
absent from canonical Aleph. `scope_primitive_obstruction` is upgraded
to the canonical exclusive-verdict `PrimitiveProjectionObstruction`
via coherence. Duplicate blocks (Factors/O_blocks_factors, ctx/Z3/patch
families owned by GenerativeReconstruction) were not copied. -/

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
          coherent_hasHit_to_exclusive scopeSystem_coherent
            ⟨.s1_scope, rfl, .refl _, .refl _⟩,
          coherent_hasMiss_to_exclusive scopeSystem_coherent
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


def contentOnly (s : Nat × Bool) : Bool := s.2
def scopeOf (s : Nat × Bool) : Nat := s.1

theorem scope_obstruction : KernelO contentOnly scopeOf (0, false) (1, false) :=
  ⟨rfl, fun h => by cases h⟩

/-- No decoder from content alone recovers scope (functional form of
`Aleph.Obstruction.O_blocks_factors`, stated without importing that owner). -/
theorem scope_not_decodable :
    ¬ ∃ decode : Bool → Nat, ∀ s : Nat × Bool, decode (contentOnly s) = scopeOf s := by
  rintro ⟨decode, hdec⟩
  exact scope_obstruction.2
    (Eq.trans (hdec (0, false)).symm (hdec (1, false)))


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

/-! ## Kernels and realized images -/

/-! ### Kernel and image of a total function -/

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

/-! ### Equivalence of report values -/

/-- Paying for a total report `π : X → R` upgrades bare non-apartness into a genuine
    equivalence relation (`ReportEq`), unlike bare `¬ HasHit` in `g3_not_transitive`. -/
abbrev ReportEq {X R : Type} (π : X → R) (x y : X) : Prop := Ker π x y

theorem reportEq_refl  {X R : Type} (π : X → R) (x : X) : ReportEq π x x := rfl
theorem reportEq_symm  {X R : Type} (π : X → R) {x y : X} (h : ReportEq π x y) :
    ReportEq π y x := h.symm
theorem reportEq_trans {X R : Type} (π : X → R) {x y z : X}
    (h1 : ReportEq π x y) (h2 : ReportEq π y z) : ReportEq π x z := Eq.trans h1 h2

/-! ## Axiom census -/

#print axioms Polarity.flip_fpf
#print axioms Polarity.flip_involutive
#print axioms LocusEq.symm
#print axioms locusEq_invariant
#print axioms unlinked_locusEq_iff
#print axioms rolePreserving_preserves_role
#print axioms rolePreserving_implies_irreflHit
#print axioms coherent_opposite_verdict_separates_adm
#print axioms coherent_no_clash
#print axioms coherent_hasHit_to_exclusive
#print axioms coherent_hasMiss_to_exclusive
#print axioms irreflHit_forbids_self_hit
#print axioms primitive_obstruction_forces_distinct_loci
#print axioms singleWitness_unlinked
#print axioms singleWitness_rolePreserving
#print axioms singleWitness_irrefl
#print axioms single_oriented_witness_consistent
#print axioms symmetric_apartness_refuted_by_single_witness
#print axioms g3Glue_respects_locus
#print axioms g3_irrefl
#print axioms g3_coherent
#print axioms g3_not_rolePreserving
#print axioms g3_not_transitive
#print axioms selfPairing_misses_of_irreflHit
#print axioms confrontation_lawvere_missing_image
#print axioms functionalDiagonalFixedPoint
#print axioms fixedPointFree_missingImage
#print axioms functionalLawvere_fixedPoint
#print axioms bitConfrontation_coherent
#print axioms bit_profile_collision_iff
#print axioms bitConfrontation_obstruction_iff_kernelO
#print axioms bit_kernelO_to_primitive
#print axioms bit_primitive_to_kernelO
#print axioms scopeSystem_rolePreserving
#print axioms scopeGlue_respects_locus
#print axioms scopeSystem_coherent
#print axioms scope_primitive_obstruction
#print axioms scope_obstruction
#print axioms scope_not_decodable
#print axioms bipartite_full_cover_without_diagonal_reuse
#print axioms diagonal_not_represented
#print axioms missing_image_without_projection_obstruction
#print axioms projection_obstruction_without_missing_image
#print axioms missing_image_collision_induces_projection_obstruction
#print axioms bridge_decidable_rep_iff
#print axioms constant_report_induces_projection_obstruction
#print axioms ker_iff_incidence_profile_eq
#print axioms not_im_iff_empty_fiber
#print axioms projectionObstruction_iff_ker_split
#print axioms reportEq_refl
#print axioms reportEq_symm
#print axioms reportEq_trans

end Aleph.MinusOne
```

```markdown
# `0.0.0.0.1.Mark.lean`

```lean
/-!
# Aleph.PreMark — reading before a named token

AuthorityEffect: None.

A local input shape S may be empty. A uniform way to read a value of
every result type from an S-indexed input already selects a position.
This uses host Type, functions, identity and equality. It does not generate S.
The definition supplies the slot model used by the mark below.

Terms (host, priced): Lean `Type` (monomorphic, not `Type u`), `Prop`,
dependent functions, identity/`Eq`, and the inductives `Empty`, `Unit`,
and `Bool` (`noAnonymousChoice` uses `Bool`/`Bool.not` as a two-element
diagnostic carrier). This is a Lean-internal model of reading before a
named token, not a pre-Lean bottom: `Read S` already takes the shape `S`
and the universe as terms.
-/
set_option autoImplicit false

namespace Aleph.PreMark

abbrev Read (S : Type) := (X : Type) → (S → X) → X

def Natural {S : Type} (r : Read S) : Prop :=
  ∀ (X Y : Type) (f : X → Y) (a : S → X), r Y (fun i => f (a i)) = f (r X a)

def atSlot {S : Type} (s : S) : Read S := fun _ a => a s

theorem atSlot_natural {S : Type} (s : S) : Natural (atSlot s) :=
  fun _ _ _ _ => rfl

theorem representation {S : Type} (r : Read S) (h : Natural r)
    (X : Type) (a : S → X) : r X a = a (r S id) :=
  h S X a id

/-- Any uniform reader names a slot by reading the identity family. -/
theorem slot_exists {S : Type} (r : Read S) : Nonempty S := ⟨r S id⟩

/-- Evaluation at two slots agrees on every family only if the slots coincide. -/
theorem slot_unique {S : Type} {s t : S}
    (h : ∀ (X : Type) (a : S → X), atSlot s X a = atSlot t X a) : s = t :=
  h S id

/-- Natural readers exist exactly when there is a slot. The forward
direction uses the reader alone. -/
theorem possible (S : Type) : (∃ r : Read S, Natural r) ↔ Nonempty S := by
  constructor
  · rintro ⟨r, _⟩
    exact slot_exists r
  · rintro ⟨s⟩
    exact ⟨atSlot s, atSlot_natural s⟩

-- Even for Bool, a choice cannot be invariant under swapping the inputs.
theorem noAnonymousChoice (r : Read Bool) (h : Natural r) :
    r Bool Bool.not ≠ r Bool id := by
  rw [representation r h Bool Bool.not]
  cases r Bool id <;> decide

theorem no_empty_reader (r : Read Empty) : False := nomatch (r Empty id)

#print axioms atSlot_natural
#print axioms slot_exists
#print axioms slot_unique
#print axioms no_empty_reader
#print axioms representation
#print axioms possible
#print axioms noAnonymousChoice

end Aleph.PreMark

/-!
# Aleph.Mark — inhabited one-token presentation

AuthorityEffect: None.

`Aleph.Mark.Presentation` is `Unit`, with one token.
`Aleph.EmptyCarrier.Presentation` is `Empty` and admits no token.

Terms: `Unit` and `Empty`.

This is a Lean-internal one-token model, not a pre-Lean bottom: the
token is exhibited inside the host, whose universes, inductives, and
identity are terms of every statement here. Anthology copies of this
material under other names are not owners and are not added.
-/

namespace Aleph.EmptyCarrier

/-- Empty carrier. Not `Aleph.Mark.Presentation`. -/
abbrev Presentation : Type := Empty

/-- A property of an empty-carrier element has no case to check. -/
theorem nothing_required (P : Presentation → Prop) (h : Presentation) : P h :=
  nomatch h

/-- No pair stands in a relation on the empty carrier. -/
theorem no_witness (r : Presentation → Presentation → Prop) : ¬ ∃ a b, r a b :=
  fun ⟨a, _, _⟩ => nomatch a

/-- The singleton has no map into the empty carrier. -/
theorem no_report_in_empty_expr : ¬ Nonempty (Unit → Empty) :=
  fun ⟨report⟩ => nomatch (report ())

/-- There is no report value on the empty carrier. -/
theorem empty_list_holds_no_report : ¬ Nonempty Presentation :=
  fun ⟨report⟩ => nomatch report

#print axioms no_report_in_empty_expr
#print axioms empty_list_holds_no_report

end Aleph.EmptyCarrier

namespace Aleph.Mark

/-- Inhabited one-token presentation. -/
abbrev Presentation : Type := Unit

/-- The one token. -/
def token : Presentation := ()

/-- The presentation has one element. -/
theorem token_unique (a b : Presentation) : a = b := by
  cases a
  cases b
  rfl

/-- The presentation does not supply two distinct cases. -/
theorem no_two_cases : ¬ ∃ a b : Presentation, a ≠ b :=
  fun ⟨a, b, h⟩ => h (token_unique a b)

/-- The mark presentation is not the empty carrier. -/
theorem presentation_not_empty_carrier :
    Presentation ≠ Aleph.EmptyCarrier.Presentation :=
  fun h => nomatch (cast h token)

#print axioms token_unique
#print axioms no_two_cases
#print axioms presentation_not_empty_carrier
#print axioms Aleph.EmptyCarrier.nothing_required
#print axioms Aleph.EmptyCarrier.no_witness

/-- A named slot is supplied here. Uniform reading can now specialize. -/
theorem only_read (r : PreMark.Read Presentation) (h : PreMark.Natural r)
    (X : Type) (a : Presentation → X) : r X a = a token :=
  (PreMark.representation r h X a).trans (congrArg a (token_unique _ _))

/-! ## Yoneda: natural readers correspond to slots

`Read S = ∀ X, (S → X) → X` is the Church encoding of `S`.
A `Natural` reader is exactly a natural transformation `Hom(S, -) ⇒ Id`.
The covariant Yoneda lemma (identity-functor specialization) states
`Nat(Hom(S, -), Id) ≃ S`. This file makes that correspondence explicit
using `PreMark.Read` and `PreMark.Natural`.

Supplied structure: `Read S`, `Natural r`, the type `S`.
Recovered structure: a slot `s : S` named by the reader.
Essential assumptions: identity, function application, naturality.
Host-language commitments: `Type`, `→`, `Eq`, `∀`, `∃`.
No new primitive is introduced; the equivalence is explicit maps plus laws.
-/

structure NatReader (S : Type) where
  reader : PreMark.Read S
  natural : PreMark.Natural reader

/-- Φ: evaluate the natural reader on the identity family of S. -/
def natReaderToSlot {S : Type} (r : NatReader S) : S :=
  r.reader S id

/-- Ψ: evaluate every family at the supplied slot. -/
def slotToNatReader {S : Type} (s : S) : NatReader S :=
  ⟨PreMark.atSlot s, PreMark.atSlot_natural s⟩

theorem slot_roundtrip {S : Type} (s : S) :
    natReaderToSlot (slotToNatReader s) = s := rfl

/-- Ψ∘Φ at the level of reader behavior: evaluation at the recovered slot
   reproduces the original reader pointwise. -/
theorem reader_roundtrip_pointwise {S : Type} (r : NatReader S)
    (X : Type) (a : S → X) :
    (slotToNatReader (natReaderToSlot r)).reader X a = r.reader X a := by
  have h := PreMark.representation r.reader r.natural X a
  simp [slotToNatReader, natReaderToSlot, PreMark.atSlot] at h ⊢
  <;> rfl

structure YonedaReaderEquivSlot (S : Type) where
  toSlot : NatReader S → S
  toReader : S → NatReader S
  roundtrip_slot : ∀ (s : S), toSlot (toReader s) = s
  roundtrip_reader_pointwise : ∀ (r : NatReader S) (X : Type) (a : S → X),
    (toReader (toSlot r)).reader X a = r.reader X a

def yonedaReaderEquivSlot (S : Type) : YonedaReaderEquivSlot S :=
  ⟨natReaderToSlot, slotToNatReader, slot_roundtrip, reader_roundtrip_pointwise⟩

/-- Any polymorphic reader implies inhabitation, even without naturality. -/
theorem reader_implies_inhabited {S : Type} (r : PreMark.Read S) : Nonempty S :=
  PreMark.slot_exists r

/-- Empty presentations admit no reader. -/
theorem empty_admits_no_reader (r : PreMark.Read Empty) : False :=
  PreMark.no_empty_reader r

/-- Singleton presentations admit exactly one natural reader up to
   pointwise equality of the underlying reader. -/
theorem mark_natural_reader_is_at_slot (r : NatReader Aleph.Mark.Presentation)
    (X : Type) (a : Aleph.Mark.Presentation → X) :
    r.reader X a = a Aleph.Mark.token := by
  exact Aleph.Mark.only_read r.reader r.natural X a

/-- No natural Boolean reader is invariant under swapping the two slots. -/
theorem bool_reader_not_swap_invariant (r : NatReader Bool) :
    r.reader Bool Bool.not ≠ r.reader Bool id := by
  intro h
  exact PreMark.noAnonymousChoice r.reader r.natural h

#print axioms only_read
#print axioms NatReader
#print axioms natReaderToSlot
#print axioms slotToNatReader
#print axioms slot_roundtrip
#print axioms reader_roundtrip_pointwise
#print axioms YonedaReaderEquivSlot
#print axioms yonedaReaderEquivSlot
#print axioms reader_implies_inhabited
#print axioms empty_admits_no_reader
#print axioms mark_natural_reader_is_at_slot
#print axioms bool_reader_not_swap_invariant

end Aleph.Mark
```

```markdown
# `0.0.0.0.2.Relation.lean`

```lean
import Aleph.«0.0.0.0.1.Mark»

/-!
# Aleph.Relation — one relational interface

AuthorityEffect: None.

`ofComparison` builds a relation from a supplied comparison and a supplied
criterion. `trivialOnMark` is the instance on the mark presentation: the
comparison returns the token, and the criterion holds of that token.
Comparison and the criterion are data for that instance, not further carriers.

`Irrefl` is the diagonal condition. `Witnessed` stores an irreflexive relation
and a related pair. The pair is data. `irrefl_witness_ne` states that the
stored endpoints differ.

An irreflexive relation on a subsingleton has no related pair. The mark
presentation is a subsingleton, so it has no `Witnessed` value. Relations on
the empty carrier are irreflexive and symmetric because there is no element
to relate.

The reading address `0.0.0.0.1` is not a parent, not a value of S(n), and not
a dimension.

Terms: the relation, or the comparison and criterion, are supplied. An
arbitrary comparison is not given symmetry or transitivity.
-/

set_option autoImplicit false

namespace Aleph.Relation

universe u v w

/-- A binary relation on a carrier. -/
abbrev On (X : Type u) : Type u := X → X → Prop

/-- Apply a comparison, then a criterion. -/
def ofComparison {X : Type u} {R : Type v} (c : X → X → R) (s : R → Prop) : On X :=
  fun a b => s (c a b)

/-- Criterion-indexed judgment of sameness over a supplied comparison. -/
def SameAt {X : Type u} {R : Type v} {A : Type w}
    (c : X → X → R) (judge : A → R → Prop) (criterion : A) (a b : X) : Prop :=
  judge criterion (c a b)

theorem sameAt_ofComparison {X : Type u} {R : Type v} {A : Type w}
    (c : X → X → R) (judge : A → R → Prop) (criterion : A) (a b : X) :
    SameAt c judge criterion a b ↔ ofComparison c (judge criterion) a b := Iff.rfl

/-- Canonical relation pushforward along a map. -/
def Push {α : Type u} {β : Type v} (r : On α) (f : α → β) : On β :=
  fun x y => ∃ a b, r a b ∧ f a = x ∧ f b = y

/-- Canonical universe-polymorphic difference observer: a comparison readout
`delta : X → X → R` with a zero predicate carrying equivalence laws. -/
structure DiffObs (X : Type u) (R : Type v) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z}, Zero (delta x y) → Zero (delta y z) → Zero (delta x z)

/-- The observer's zero relation. -/
def ZeroRel {X : Type u} {R : Type v} (O : DiffObs X R) (x y : X) : Prop :=
  O.Zero (O.delta x y)

/-- `ZeroRel` is an equivalence relation by the three observer laws. -/
theorem zeroRel_equivalence {X : Type u} {R : Type v} (O : DiffObs X R) :
    Equivalence (ZeroRel O) :=
  ⟨O.zero_refl, fun h => O.zero_symm h, fun h1 h2 => O.zero_trans h1 h2⟩

/-- Kernel observer of a view `v : X → V`: zero iff the views agree. -/
def kernelObs {X : Type u} {V : Type v} (view : X → V) : DiffObs X (V × V) where
  delta x y := (view x, view y)
  Zero p := p.1 = p.2
  zero_refl _ := rfl
  zero_symm h := h.symm
  zero_trans h1 h2 := h1.trans h2

theorem kernel_zeroRel {X : Type u} {V : Type v} (view : X → V) (x y : X) :
    ZeroRel (kernelObs view) x y ↔ view x = view y := Iff.rfl

/-- A non-transitive relation admits no exact labeling into any carrier.
(Rescued from retired `0.0.2.1.4.RelationLabels`.) -/
theorem no_exact_labels_of_nontransitive {X : Type u} {L : Type v}
    (r : On X) {a b c : X}
    (ab : r a b) (bc : r b c) (ac : ¬ r a c) :
    ¬ ∃ q : X → L, ∀ x y, q x = q y ↔ r x y := by
  rintro ⟨q, exactLabels⟩
  exact ac ((exactLabels a c).mp
    (((exactLabels a b).mpr ab).trans ((exactLabels b c).mpr bc)))

/-- Three-point path adjacency: reflexive and symmetric, not transitive. -/
def path3 (x y : Fin 3) : Prop := x.val ≤ y.val + 1 ∧ y.val ≤ x.val + 1

theorem path3_refl_symm :
    (∀ x : Fin 3, path3 x x) ∧ (∀ x y : Fin 3, path3 x y → path3 y x) :=
  ⟨fun _ => ⟨Nat.le_succ _, Nat.le_succ _⟩, fun _ _ h => h.symm⟩

theorem path3_has_no_exact_labels (L : Type u) :
    ¬ ∃ q : Fin 3 → L, ∀ x y, q x = q y ↔ path3 x y :=
  no_exact_labels_of_nontransitive path3 (a := 0) (b := 1) (c := 2)
    (by unfold path3; decide) (by unfold path3; decide) (by unfold path3; decide)

/-- A map preserves a supplied relation. -/
def Preserves {X : Type u} {Y : Type v}
    (P : X → X → Prop) (Q : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ a b, P a b → Q (f a) (f b)

/-- A map reflects a supplied relation. -/
def Reflects {X : Type u} {Y : Type v}
    (P : X → X → Prop) (Q : Y → Y → Prop) (f : X → Y) : Prop :=
  ∀ a b, Q (f a) (f b) → P a b

/-- One criterion refines another when every result it accepts is accepted by the latter. -/
def CriterionRefines {R : Type v} {A : Type w}
    (judge : A → R → Prop) (strong weak : A) : Prop :=
  ∀ result, judge strong result → judge weak result

/-- Criteria are equivalent when they make the same judgment on every result. -/
def CriterionEquivalent {R : Type v} {A : Type w}
    (judge : A → R → Prop) (left right : A) : Prop :=
  CriterionRefines judge left right ∧ CriterionRefines judge right left

theorem criterionRefines_refl {R : Type v} {A : Type w}
    (judge : A → R → Prop) (criterion : A) : CriterionRefines judge criterion criterion :=
  fun _ h => h

theorem criterionRefines_trans {R : Type v} {A : Type w}
    {judge : A → R → Prop} {first middle last : A}
    (h₁ : CriterionRefines judge first middle) (h₂ : CriterionRefines judge middle last) :
    CriterionRefines judge first last :=
  fun result h => h₂ result (h₁ result h)

theorem criterionEquivalent_iff {R : Type v} {A : Type w}
    {judge : A → R → Prop} {left right : A} :
    CriterionEquivalent judge left right ↔ ∀ result, judge left result ↔ judge right result := by
  constructor
  · intro h result
    exact ⟨h.1 result, h.2 result⟩
  · intro h
    exact ⟨fun result hr => (h result).mp hr, fun result hr => (h result).mpr hr⟩

theorem criterion_disagreement_no_unindexed {R : Type v} {A : Type w}
    (judge : A → R → Prop) {left right : A} {result : R}
    (accepted : judge left result) (refused : ¬ judge right result) :
    ¬ ∃ unindexed : R → Prop,
      (unindexed result ↔ judge left result) ∧ (unindexed result ↔ judge right result) := by
  rintro ⟨unindexed, hleft, hright⟩
  exact refused (hright.mp (hleft.mpr accepted))

theorem sameAt_need_not_be_reflexive :
    ¬ ∀ a : Unit,
      SameAt (fun _ _ : Unit => false) (fun (_ : Unit) (_ : Bool) => False) () a a := by
  intro h
  exact h ()

/-- The greatest common lower bound requires every supplied criterion.
Use a pair as the result to combine relations. -/
def infCriterion {R : Type v} {I : Type w} (P : I → R → Prop) : R → Prop :=
  fun result => ∀ i, P i result

/-- The least common upper bound accepts any witnessed alternative. -/
def supCriterion {R : Type v} {I : Type w} (P : I → R → Prop) : R → Prop :=
  fun result => ∃ i, P i result

theorem infCriterion_refines {R : Type v} {I : Type w} (P : I → R → Prop) (i : I) :
    CriterionRefines id (infCriterion P) (P i) :=
  fun _ h => h i

theorem refines_infCriterion {R : Type v} {I : Type w} {P : I → R → Prop}
    {Q : R → Prop} (h : ∀ i, CriterionRefines id Q (P i)) :
    CriterionRefines id Q (infCriterion P) :=
  fun result hQ i => h i result hQ

theorem refines_supCriterion {R : Type v} {I : Type w} (P : I → R → Prop) (i : I) :
    CriterionRefines id (P i) (supCriterion P) :=
  fun _ h => ⟨i, h⟩

theorem supCriterion_refines {R : Type v} {I : Type w} {P : I → R → Prop}
    {Q : R → Prop} (h : ∀ i, CriterionRefines id (P i) Q) :
    CriterionRefines id (supCriterion P) Q :=
  fun result ⟨i, hP⟩ => h i result hP

/-- A family of two singleton criteria contains neither its infimum nor its supremum,
even up to criterion equivalence. -/
theorem criterion_bounds_need_not_be_represented :
    let P := fun (i b : Bool) => b = i
    (¬ ∃ i, CriterionEquivalent id (P i) (infCriterion P)) ∧
    (¬ ∃ i, CriterionEquivalent id (P i) (supCriterion P)) := by
  dsimp only
  constructor
  · rintro ⟨i, hi, _⟩
    have bad := hi i rfl (!i)
    cases i <;> cases bad
  · rintro ⟨i, _, hi⟩
    have bad := hi (!i) ⟨!i, rfl⟩
    cases i <;> cases bad

/-- Successive refinement implies refinement across any finite interval. -/
theorem criterionRefines_of_succ {R : Type v} {P : Nat → R → Prop}
    (step : ∀ n, CriterionRefines P (n + 1) n) {m n : Nat} (hmn : m ≤ n) :
    CriterionRefines P n m := by
  induction hmn with
  | refl => exact criterionRefines_refl P _
  | step _ ih => exact criterionRefines_trans (step _) ih

/-- Attainment requires a witness meeting both the supplied terms and the criterion. -/
def Attainable {R : Type v} (terms P : R → Prop) : Prop :=
  ∃ result, terms result ∧ P result

/-- An unattainable conjunction rules out every attainable common lower bound.
This implication holds whether or not each member is attainable or the family is nested. -/
theorem no_attainable_common_lower_bound {R : Type v} {I : Type w}
    {terms : R → Prop} {P : I → R → Prop}
    (h : ¬ Attainable terms (infCriterion P)) :
    ¬ ∃ Q : R → Prop, Attainable terms Q ∧ ∀ i, CriterionRefines id Q (P i) := by
  rintro ⟨Q, ⟨result, hterms, hQ⟩, hlower⟩
  exact h ⟨result, hterms, refines_infCriterion hlower result hQ⟩

section ClassicalFiniteCriterion

/-! The following finite-attainment result uses classical excluded middle
through the Lean host. The surrounding criterion calculus is constructive. -/

/-- Classically, nonempty survival at each stage on a fixed finite list
supplies a survivor of all nested stages. The proof gives no stopping-time bound. -/
theorem finite_nested_attains_infCriterion {R : Type v}
    (candidates : List R) {P : Nat → R → Prop}
    (step : ∀ n, CriterionRefines P (n + 1) n)
    (stage : ∀ n, Attainable (· ∈ candidates) (P n)) :
    Attainable (· ∈ candidates) (infCriterion P) := by
  classical
  apply Classical.byContradiction
  intro absent
  have eventual_failure : ∀ x ∈ candidates, ∃ n, ¬ P n x := by
    intro x hx
    exact Classical.not_forall.mp (fun hall => absent ⟨x, hx, hall⟩)
  have uniform_failure (xs : List R) (bad : ∀ x ∈ xs, ∃ n, ¬ P n x) :
      ∃ n, ∀ x ∈ xs, ¬ P n x := by
    induction xs with
    | nil => exact ⟨0, fun _ hx => nomatch hx⟩
    | cons x xs ih =>
      obtain ⟨m, hm⟩ := bad x List.mem_cons_self
      obtain ⟨n, hn⟩ := ih (fun y hy => bad y (List.mem_cons_of_mem x hy))
      refine ⟨max m n, fun y hy hP => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hm (criterionRefines_of_succ step (Nat.le_max_left ..) y hP)
      · exact hn y hy (criterionRefines_of_succ step (Nat.le_max_right ..) y hP)
  obtain ⟨n, hn⟩ := uniform_failure candidates eventual_failure
  obtain ⟨x, hx, hP⟩ := stage n
  exact hn x hx hP

#print axioms finite_nested_attains_infCriterion

end ClassicalFiniteCriterion

/-- Mark comparison. Both arguments are discarded. The result is the token. -/
def markComparison (_ _ : Aleph.Mark.Presentation) : Aleph.Mark.Presentation :=
  Aleph.Mark.token

/-- Criterion for the mark comparison. It holds of the token. -/
def markCriterion (_ : Aleph.Mark.Presentation) : Prop := True

/-- Trivial relation on the mark presentation. -/
def trivialOnMark : On Aleph.Mark.Presentation :=
  ofComparison markComparison markCriterion

/-- The trivial mark relation holds of every supplied pair of tokens. -/
theorem trivialOnMark_holds (a b : Aleph.Mark.Presentation) : trivialOnMark a b :=
  True.intro

/-- The mark comparison returns the token. Both arguments are discarded. -/
theorem markComparison_const (a b : Aleph.Mark.Presentation) :
    markComparison a b = Aleph.Mark.token :=
  rfl

/-- No element is related to itself. -/
def Irrefl {α : Type u} (r : On α) : Prop := ∀ x, ¬ r x x

/-- The relation reads the same in both directions. -/
def Symm {α : Type u} (r : On α) : Prop := ∀ x y, r x y → r y x

/-- The endpoints of a related pair of an irreflexive relation differ. -/
theorem irrefl_witness_ne {α : Type u} {r : On α} (h : Irrefl r) {a b : α}
    (hab : r a b) : a ≠ b := by
  intro e
  subst e
  exact h a hab

/-- Irreflexive relation with a related pair stored as data. -/
structure Witnessed (α : Type u) where
  r : On α
  irrefl : Irrefl r
  left : α
  right : α
  holds : r left right

/-- The stored endpoints of a witnessed irreflexive relation differ. -/
theorem witnessed_endpoints_ne {α : Type u} (w : Witnessed α) : w.left ≠ w.right :=
  irrefl_witness_ne w.irrefl w.holds

/-- An irreflexive relation on a subsingleton has no related pair. -/
theorem subsingleton_irrefl_no_pair {α : Type u} [Subsingleton α] (r : On α)
    (h : Irrefl r) : ¬ ∃ a b, r a b :=
  fun ⟨a, b, hab⟩ => irrefl_witness_ne h hab (Subsingleton.elim a b)

/-- The mark presentation has no witnessed irreflexive relation. -/
theorem mark_no_witnessed : ¬ Nonempty (Witnessed Aleph.Mark.Presentation) := by
  intro ⟨w⟩
  exact subsingleton_irrefl_no_pair w.r w.irrefl ⟨w.left, w.right, w.holds⟩

/-- Every relation on the empty carrier is irreflexive. -/
theorem empty_irrefl (r : On Aleph.EmptyCarrier.Presentation) : Irrefl r :=
  fun x => nomatch x

/-- Every relation on the empty carrier is symmetric. -/
theorem empty_symm (r : On Aleph.EmptyCarrier.Presentation) : Symm r :=
  fun x => nomatch x

/-- Directed pair on `Bool`: `false` relates to `true`, and not the reverse. -/
def directed (x y : Bool) : Prop := x = false ∧ y = true

theorem directed_irrefl : Irrefl directed := by
  intro x hx
  cases x with
  | false => cases hx.2
  | true => cases hx.1

theorem directed_holds : directed false true := ⟨rfl, rfl⟩

#print axioms trivialOnMark_holds
#print axioms sameAt_ofComparison
#print axioms markComparison_const
#print axioms irrefl_witness_ne
#print axioms witnessed_endpoints_ne
#print axioms subsingleton_irrefl_no_pair
#print axioms mark_no_witnessed
#print axioms empty_irrefl
#print axioms empty_symm
#print axioms directed_irrefl
#print axioms directed_holds

#print axioms criterionRefines_refl
#print axioms criterionRefines_trans
#print axioms criterionEquivalent_iff
#print axioms criterion_disagreement_no_unindexed
#print axioms sameAt_need_not_be_reflexive
#print axioms infCriterion_refines
#print axioms refines_infCriterion
#print axioms refines_supCriterion
#print axioms supCriterion_refines
#print axioms criterion_bounds_need_not_be_represented
#print axioms criterionRefines_of_succ
#print axioms zeroRel_equivalence
#print axioms kernel_zeroRel
#print axioms no_exact_labels_of_nontransitive
#print axioms path3_refl_symm
#print axioms path3_has_no_exact_labels
#print axioms no_attainable_common_lower_bound

end Aleph.Relation

namespace Aleph

universe u v

/-- The image of a relation along a map: two points are related when some related pair maps to them. -/
def Push {H : Type u} {R : Type v} (r : H → H → Prop) (f : H → R) (u v : R) : Prop :=
  ∃ a b, r a b ∧ f a = u ∧ f b = v

end Aleph

namespace Aleph.Relation

/-- Deduplicating insertion: the admitted collections are sets, so
re-admission is a no-op. -/
def insertNew {α : Type} [DecidableEq α] (l : List α) (a : α) : List α :=
  if a ∈ l then l else l ++ [a]

@[simp] theorem insertNew_nil {α : Type} [DecidableEq α] (a : α) :
    insertNew [] a = [a] := rfl

theorem insertNew_of_not_mem {α : Type} [DecidableEq α] {l : List α}
    {a : α} (h : a ∉ l) : insertNew l a = l ++ [a] := by
  simp [insertNew, h]

theorem insertNew_of_mem {α : Type} [DecidableEq α] {l : List α}
    {a : α} (h : a ∈ l) : insertNew l a = l := by
  simp [insertNew, h]

/-- Membership after deduplicating insertion. -/
theorem mem_insertNew {α : Type} [DecidableEq α] {l : List α} {a x : α} :
    x ∈ insertNew l a ↔ x ∈ l ∨ x = a := by
  by_cases h : a ∈ l
  · rw [insertNew_of_mem h]
    constructor
    · exact Or.inl
    · intro hx
      cases hx with
      | inl hx => exact hx
      | inr hx => exact hx ▸ h
  · rw [insertNew_of_not_mem h]
    simp [List.mem_append]

/-- Inserting the same element a second time has no effect. -/
theorem insertNew_idempotent {α : Type} [DecidableEq α] (l : List α) (a : α) :
    insertNew (insertNew l a) a = insertNew l a :=
  insertNew_of_mem (mem_insertNew.mpr (Or.inr rfl))

end Aleph.Relation

/-! ## Public theorem axiom census -/

#print axioms Aleph.Relation.insertNew_idempotent
#print axioms Aleph.Relation.insertNew_nil
#print axioms Aleph.Relation.insertNew_of_mem
#print axioms Aleph.Relation.insertNew_of_not_mem
#print axioms Aleph.Relation.mem_insertNew
```

```markdown
# Foundational Changes

## New declarations

**`Aleph.MinusOne`**
- `functionalDiagonalFixedPoint` — ordinary Lawvere diagonal: a representing row yields a fixed point of `t`.
- `fixedPointFree_missingImage` — restates `diagonal_not_represented` as an implication.
- `functionalLawvere_fixedPoint` — total representability of `E : A → A → Y` implies every endomorphism `t : Y → Y` has a fixed point. No nonemptiness assumption on `A`.

**`Aleph.Mark`**
- `NatReader` — bundles a `PreMark.Read S` with its `PreMark.Natural` proof.
- `natReaderToSlot` — `Φ(r) = r_S(id_S)`.
- `slotToNatReader` — `Ψ(s)_X(a) = a(s)` (`PreMark.atSlot`).
- `YonedaReaderEquivSlot` — explicit packaging of the two maps and inverse laws.
- `yonedaReaderEquivSlot` — the equivalence instance.
- `slot_roundtrip` — `Φ ∘ Ψ = id_S`.
- `reader_roundtrip_pointwise` — `Ψ ∘ Φ = id` on reader behavior.
- `reader_implies_inhabited` — any polymorphic reader implies `Nonempty S` (reuses `slot_exists`).
- `empty_admits_no_reader` — `Read Empty` is impossible (reuses `no_empty_reader`).
- `mark_natural_reader_is_at_slot` — the unique natural reader on `Unit` is evaluation at the token (reuses `only_read`).
- `bool_reader_not_swap_invariant` — no natural Boolean reader is invariant under `Bool.not` (reuses `noAnonymousChoice`).

## Reused declarations

- `PreMark.Read`, `PreMark.Natural`, `PreMark.atSlot`, `PreMark.atSlot_natural`, `PreMark.representation`, `PreMark.slot_exists`, `PreMark.no_empty_reader`, `PreMark.noAnonymousChoice`.
- `Aleph.Mark.only_read`, `Aleph.Mark.token_unique`.
- `MinusOne.MissingImage`, `MinusOne.diagonal_not_represented`, `MinusOne.Confrontation`, `MinusOne.SelfPairing`, `MinusOne.Coherent`, `MinusOne.diagSpec`, `MinusOne.HasHit`, `MinusOne.HasMiss`.
- `Relation.lean` is unchanged; all existing relational distinctions are preserved.

## Removed duplication

None. No declarations were deleted.

## Exact mathematical correspondences established

1. **Yoneda (identity functor):** `Nat(Hom(S, -), Id) ≃ S` via `natReaderToSlot` / `slotToNatReader`. Forward and backward maps are explicit; inverse laws are proved pointwise. Full structural equality of `NatReader` additionally requires function extensionality for the reader field and proof irrelevance for the naturality field (host commitments not assumed here).
2. **Functional Lawvere:** diagonal self-application `E a a` plus total evaluation yields a fixed point; fixed-point-free `t` yields missing image; total representability yields fixed point for every `t`.
3. **Confrontation vs. functional:** four notions kept distinct — partial witnessed incidence (`HasHit`/`HasMiss`), coherent witnessed incidence (`+ Coherent`), total functional evaluation (`E : A → A → Y`), supplied diagonal self-pairing (`SelfPairing`). No silent conversion from partial incidence to total function.

## Remaining unresolved correspondence obligations

- Structural equality of `NatReader` (rather than pointwise reader equality) requires function extensionality and proof irrelevance.
- A bridge from confrontation incidence to total functional evaluation requires additional hypotheses (total evaluation map, decidability of lifted incidence) that are not present in the files.
- The independence of missing image and projection obstruction is already demonstrated by countermodels; no further resolution is attempted.

## Compilation status

UNCOMPILED. No Lean environment was used to process these files. No `sorry`, `admit`, or invented axioms appear.
```