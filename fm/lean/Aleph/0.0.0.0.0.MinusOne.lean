import Init

/-!
# Aleph.MinusOne — Port-Linked Polarized Confrontation

Canonical flat root module at reading address `0.0.0.0.0` (no imports from
`PreMark`, `Mark`, or `Mathlib`). Constructive Lean 4 core (`Init` only; no
`sorry`, no `admit`, no `funext`, no `Classical.choice`, no `Quot.sound`, no
`omega`). Axiom scope, as compiled: the confrontation/Lawvere/scope census
below is zero-axiom, but the functional bit bridge
(`bitConfrontation_coherent`, `bitConfrontation_obstruction_iff_kernelO`)
depends on `propext`; no file-wide zero-axiom claim is made.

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

/-! ## Section 4: Exact Functorial Bridge to Functional `KernelO` -/

def KernelO {X : Type u} {R : Type v} {Q : Type w}
    (report : X → R) (demand : X → Q) (a b : X) : Prop :=
  report a = report b ∧ demand a ≠ demand b

inductive BitTok (X : Type u) : Type u where
  | obs (x : X)
  | dem (x : X)

inductive BitGlue {X : Type u} {R : Type v} (π : X → R) :
    Port (BitTok X) → Port (BitTok X) → Prop where
  | sameRep {x y : X} : π x = π y → BitGlue π ⟨.obs x, .dem⟩ ⟨.obs y, .dem⟩
  | sameX   (x : X)   : BitGlue π ⟨.obs x, .adm⟩ ⟨.dem x, .adm⟩
  | sameDem (x y : X) : BitGlue π ⟨.dem x, .dem⟩ ⟨.dem y, .dem⟩

/-- Representation-side ports observed for profile collisions in `bitConfrontation`. -/
def BitRep {X : Type u} (p : Port (BitTok X)) : Prop :=
  ∃ x : X, p = ⟨.obs x, .dem⟩

def bitConfrontation {X : Type u} {R : Type v} (π : X → R) (q : X → Bool) :
    Confrontation.{u} where
  Tok     := BitTok X
  verdict := fun
    | .obs _ => .miss
    | .dem x => match q x with | true => .hit | false => .miss
  Glue    := BitGlue π

private def bitAdmX {X : Type u} : Port (BitTok X) → Option X
  | ⟨.obs x, .adm⟩ => some x
  | ⟨.dem x, .adm⟩ => some x
  | ⟨_, .dem⟩      => none

private def bitDemTag {X : Type u} : Port (BitTok X) → Option X
  | ⟨.dem x, .dem⟩ => some x
  | _              => none

private def bitKindTag {X : Type u} : Port (BitTok X) → Bool
  | ⟨.obs _, .dem⟩ => false
  | _              => true

private def bitRepInv {X : Type u} {R : Type v} (π : X → R) :
    Port (BitTok X) → Option R
  | ⟨.obs x, .dem⟩ => some (π x)
  | _              => none

private theorem bitGlue_rolePreserving {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) :
    RolePreserving (bitConfrontation π q) := by
  intro p₁ p₂ h
  cases h <;> rfl

private theorem bitGlue_kind_inv {X : Type u} {R : Type v} (π : X → R)
    (p₁ p₂ : Port (BitTok X)) (h : BitGlue π p₁ p₂) :
    bitKindTag p₁ = bitKindTag p₂ := by
  cases h <;> rfl

private theorem bitGlue_rep_inv {X : Type u} {R : Type v} (π : X → R)
    (p₁ p₂ : Port (BitTok X)) (h : BitGlue π p₁ p₂) :
    bitRepInv π p₁ = bitRepInv π p₂ := by
  cases h with
  | sameRep heq => exact congrArg some heq
  | sameX _ => rfl
  | sameDem _ _ => rfl

private theorem bitGlue_adm_x_inv {X : Type u} {R : Type v} (π : X → R)
    (p₁ p₂ : Port (BitTok X)) (h : BitGlue π p₁ p₂) :
    bitAdmX p₁ = bitAdmX p₂ := by
  cases h <;> rfl

theorem bitConfrontation_coherent {X : Type u} {R : Type v} (π : X → R) (q : X → Bool) :
    Coherent (bitConfrontation π q) := by
  intro t₁ t₂ ha hd
  have hax := locusEq_invariant (BitGlue π) bitAdmX (bitGlue_adm_x_inv π) ha
  have hk := locusEq_invariant (BitGlue π) bitKindTag (bitGlue_kind_inv π) hd
  cases t₁ with
  | obs x =>
    cases t₂ with
    | obs _ => rfl
    | dem _ => cases hk
  | dem x =>
    cases t₂ with
    | obs _ => cases hk
    | dem y =>
      have hxy : x = y := Option.some.inj hax
      cases hxy
      rfl

/-- Any `π`-collision induces a `ProfileCollision` on `BitRep` ports in `bitConfrontation`. -/
theorem bitConfrontation_profileCollision {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) {a b : X} (hπ : π a = π b) :
    ProfileCollision (bitConfrontation π q) BitRep ⟨.dem a, .adm⟩ ⟨.dem b, .adm⟩ := by
  rintro r ⟨z, rfl⟩
  have noHit (x : X) : ¬ HasHit (bitConfrontation π q) ⟨.dem x, .adm⟩ ⟨.obs z, .dem⟩ := by
    rintro ⟨t, hv, _, hd⟩
    have hk := locusEq_invariant (BitGlue π) bitKindTag (bitGlue_kind_inv π) hd
    cases t with
    | obs _ => cases hv
    | dem _ => cases hk
  have hasMiss (x : X) (hx : π x = π z) :
      HasMiss (bitConfrontation π q) ⟨.dem x, .adm⟩ ⟨.obs z, .dem⟩ :=
    ⟨.obs x, rfl, .fwd (.sameX x), .fwd (.sameRep hx)⟩
  have missIff (x : X) :
      HasMiss (bitConfrontation π q) ⟨.dem x, .adm⟩ ⟨.obs z, .dem⟩ ↔ π x = π z := by
    constructor
    · rintro ⟨t, _, ha, hd⟩
      have hax := locusEq_invariant (BitGlue π) bitAdmX (bitGlue_adm_x_inv π) ha
      have hk := locusEq_invariant (BitGlue π) bitKindTag (bitGlue_kind_inv π) hd
      have hr := locusEq_invariant (BitGlue π) (bitRepInv π) (bitGlue_rep_inv π) hd
      cases t with
      | obs y =>
        have hy : y = x := Option.some.inj hax
        cases hy
        exact Option.some.inj hr
      | dem _ => cases hk
    · exact hasMiss x
  exact ⟨⟨fun h => False.elim (noHit a h), fun h => False.elim (noHit b h)⟩,
    (missIff a).trans (by rw [hπ]; exact (missIff b).symm)⟩

/-- Oriented bridge at a single shared demand locus `⟨.dem a, .dem⟩` (using `BitGlue.sameDem`). -/
theorem bitConfrontation_oriented_obstruction_iff {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) (a b : X) :
    (LocusEq (BitGlue π) ⟨.obs a, .dem⟩ ⟨.obs b, .dem⟩ ∧
      ProfileCollision (bitConfrontation π q) BitRep ⟨.dem a, .adm⟩ ⟨.dem b, .adm⟩ ∧
      ExclusiveHit (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem a, .dem⟩ ∧
      ExclusiveMiss (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem a, .dem⟩) ↔
    (π a = π b ∧ q a = true ∧ q b = false) := by
  constructor
  · rintro ⟨hrep, _, hh, hm⟩
    have hr := locusEq_invariant (BitGlue π) (bitRepInv π) (bitGlue_rep_inv π) hrep
    have hπ : π a = π b := Option.some.inj hr
    have hqa : q a = true := by
      cases hh.1 with
      | intro t ht =>
        have hax := locusEq_invariant (BitGlue π) bitAdmX (bitGlue_adm_x_inv π) ht.2.1
        cases t with
        | obs _ => cases ht.1
        | dem x =>
          have hx : x = a := Option.some.inj hax
          cases hx
          cases hqv : q a with
          | true => rfl
          | false =>
            have hv : (match q a with | true => Polarity.hit | false => Polarity.miss) = Polarity.hit := ht.1
            rw [hqv] at hv
            cases hv
    have hqb : q b = false := by
      cases hm.1 with
      | intro t ht =>
        have hax := locusEq_invariant (BitGlue π) bitAdmX (bitGlue_adm_x_inv π) ht.2.1
        have hk := locusEq_invariant (BitGlue π) bitKindTag (bitGlue_kind_inv π) ht.2.2
        cases t with
        | obs _ => cases hk
        | dem x =>
          have hx : x = b := Option.some.inj hax
          cases hx
          cases hqv : q b with
          | false => rfl
          | true =>
            have hv : (match q b with | true => Polarity.hit | false => Polarity.miss) = Polarity.miss := ht.1
            rw [hqv] at hv
            cases hv
    exact ⟨hπ, hqa, hqb⟩
  · rintro ⟨hπ, hqa, hqb⟩
    have hCoh := bitConfrontation_coherent π q
    have hh_raw : HasHit (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem a, .dem⟩ :=
      ⟨.dem a, by change (match q a with | true => Polarity.hit | false => Polarity.miss) = Polarity.hit; rw [hqa],
        .refl _, .refl _⟩
    have hm_raw : HasMiss (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem a, .dem⟩ :=
      ⟨.dem b, by change (match q b with | true => Polarity.hit | false => Polarity.miss) = Polarity.miss; rw [hqb],
        .refl _, .fwd (.sameDem b a)⟩
    exact ⟨.fwd (.sameRep hπ),
      bitConfrontation_profileCollision π q hπ,
      coherent_hasHit_to_exclusive hCoh hh_raw,
      coherent_hasMiss_to_exclusive hCoh hm_raw⟩

/-- Full symmetric `KernelO` characterization for `Bool`-valued demands in `bitConfrontation`:
a pair `(a, b)` satisfies `KernelO π q a b` iff one of the two oriented exclusive obstructions
holds at the shared demand locus `⟨.dem a, .dem⟩`. -/
theorem bitConfrontation_obstruction_iff_kernelO {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) (a b : X) :
    KernelO π q a b ↔
      ((LocusEq (BitGlue π) ⟨.obs a, .dem⟩ ⟨.obs b, .dem⟩ ∧
          ProfileCollision (bitConfrontation π q) BitRep ⟨.dem a, .adm⟩ ⟨.dem b, .adm⟩ ∧
          ExclusiveHit (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem a, .dem⟩ ∧
          ExclusiveMiss (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem a, .dem⟩) ∨
       (LocusEq (BitGlue π) ⟨.obs b, .dem⟩ ⟨.obs a, .dem⟩ ∧
          ProfileCollision (bitConfrontation π q) BitRep ⟨.dem b, .adm⟩ ⟨.dem a, .adm⟩ ∧
          ExclusiveHit (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem b, .dem⟩ ∧
          ExclusiveMiss (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem b, .dem⟩)) := by
  rw [bitConfrontation_oriented_obstruction_iff, bitConfrontation_oriented_obstruction_iff]
  constructor
  · rintro ⟨hπ, hne⟩
    cases ha : q a <;> cases hb : q b
    · exact False.elim (hne (ha.trans hb.symm))
    · exact Or.inr ⟨hπ.symm, rfl, rfl⟩
    · exact Or.inl ⟨hπ, rfl, rfl⟩
    · exact False.elim (hne (ha.trans hb.symm))
  · rintro (⟨hπ, ha, hb⟩ | ⟨hπ, hb, ha⟩)
    · exact ⟨hπ, by rw [ha, hb]; intro h; cases h⟩
    · exact ⟨hπ.symm, by rw [ha, hb]; intro h; cases h⟩

theorem kernelO_implies_primitiveProjectionObstruction {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) {a b : X} (h : KernelO π q a b) :
    PrimitiveProjectionObstruction (bitConfrontation π q) BitRep ⟨.dem a, .dem⟩ := by
  rcases (bitConfrontation_obstruction_iff_kernelO π q a b).mp h with
    ⟨_, hprof, hh, hm⟩ | ⟨_, hprof, hh, hm⟩
  · exact ⟨⟨.dem a, .adm⟩, ⟨.dem b, .adm⟩, hprof, hh, hm⟩
  · refine ⟨⟨.dem b, .adm⟩, ⟨.dem a, .adm⟩, hprof, ?_, ?_⟩
    · have hh' : HasHit (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem a, .dem⟩ :=
        let ⟨t, hv, ha, hd⟩ := hh.1
        ⟨t, hv, ha, .trans hd (.fwd (.sameDem b a))⟩
      exact coherent_hasHit_to_exclusive (bitConfrontation_coherent π q) hh'
    · have hm' : HasMiss (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem a, .dem⟩ :=
        let ⟨t, hv, ha, hd⟩ := hm.1
        ⟨t, hv, ha, .trans hd (.fwd (.sameDem b a))⟩
      exact coherent_hasMiss_to_exclusive (bitConfrontation_coherent π q) hm'

theorem primitiveProjectionObstruction_implies_exists_kernelO {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) (c : X)
    (h : PrimitiveProjectionObstruction (bitConfrontation π q) BitRep ⟨.dem c, .dem⟩) :
    ∃ a b : X, KernelO π q a b := by
  obtain ⟨p₁, p₂, hprof, hh, hm⟩ := h
  obtain ⟨t₁, hv₁, ha₁, _⟩ := hh.1
  obtain ⟨t₂, hv₂, ha₂, hd₂⟩ := hm.1
  cases t₁ with
  | obs _ => cases hv₁
  | dem a =>
    cases t₂ with
    | obs _ =>
      have hk₂ := locusEq_invariant (BitGlue π) bitKindTag (bitGlue_kind_inv π) hd₂
      cases hk₂
    | dem b =>
      have hax₁ := locusEq_invariant (BitGlue π) bitAdmX (bitGlue_adm_x_inv π) ha₁
      have hax₂ := locusEq_invariant (BitGlue π) bitAdmX (bitGlue_adm_x_inv π) ha₂
      have hm_self : HasMiss (bitConfrontation π q) p₁ ⟨.obs a, .dem⟩ :=
        ⟨.obs a, rfl, .trans (.fwd (.sameX a)) ha₁, .refl _⟩
      have hm_p2 : HasMiss (bitConfrontation π q) p₂ ⟨.obs a, .dem⟩ :=
        (hprof ⟨.obs a, .dem⟩ ⟨a, rfl⟩).2.mp hm_self
      obtain ⟨t₃, _, ha₃, hd₃⟩ := hm_p2
      have hax₃ := locusEq_invariant (BitGlue π) bitAdmX (bitGlue_adm_x_inv π) ha₃
      have hk₃ := locusEq_invariant (BitGlue π) bitKindTag (bitGlue_kind_inv π) hd₃
      have hr₃ := locusEq_invariant (BitGlue π) (bitRepInv π) (bitGlue_rep_inv π) hd₃
      cases t₃ with
      | dem _ => cases hk₃
      | obs z =>
        have hzb : z = b := Option.some.inj (hax₃.trans (hax₂.symm))
        cases hzb
        have hπ : π b = π a := Option.some.inj hr₃
        have hqa : q a = true := by
          cases hqv : q a with
          | true => rfl
          | false =>
            have hv : (match q a with | true => Polarity.hit | false => Polarity.miss) = Polarity.hit := hv₁
            rw [hqv] at hv; cases hv
        have hqb : q b = false := by
          cases hqv : q b with
          | false => rfl
          | true =>
            have hv : (match q b with | true => Polarity.hit | false => Polarity.miss) = Polarity.miss := hv₂
            rw [hqv] at hv; cases hv
        exact ⟨a, b, hπ.symm, by rw [hqa, hqb]; intro e; cases e⟩

/-! ## Section 5: Master Audit & Zero-Axiom Census -/

#print axioms rolePreserving_implies_irreflHit
#print axioms coherent_opposite_verdict_separates_adm
#print axioms coherent_no_clash
#print axioms primitive_obstruction_forces_distinct_loci
#print axioms single_oriented_witness_consistent
#print axioms symmetric_apartness_refuted_by_single_witness
#print axioms g3_not_rolePreserving
#print axioms g3_not_transitive
#print axioms irreflHit_selfPairing_forces_miss
#print axioms confrontation_lawvere_missing_image
#print axioms bitConfrontation_coherent
#print axioms bitConfrontation_profileCollision
#print axioms bitConfrontation_oriented_obstruction_iff
#print axioms bitConfrontation_obstruction_iff_kernelO
#print axioms kernelO_implies_primitiveProjectionObstruction
#print axioms primitiveProjectionObstruction_implies_exists_kernelO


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

/-! `PointedMagmoidalDiag` and `magmoidal_lawvere_fixed_point` have been split
out to `Aleph.«0.0.0.0.8.MagmoidalLawvere»` (no formal bridge to `Confrontation`
is asserted here). -/

/-! ## Section 7: Deriving the Dual Triad as Strictly Higher-Cost Layers -/

/-! ### 7.1 Layer A: Kernel / Image from Total Functional Incidence -/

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

/-! ### 7.2 Layer B: Quotient / Residual Equivalence (`ReportEq := Ker`) -/

/-- Paying for a total report `π : X → R` upgrades bare non-apartness into a genuine
    equivalence relation (`ReportEq`, alias of `Ker`), unlike bare `¬ HasHit` in
    `g3_not_transitive`. -/
abbrev ReportEq {X R : Type} (π : X → R) (x y : X) : Prop := Ker π x y

theorem reportEq_refl  {X R : Type} (π : X → R) (x : X) : ReportEq π x x := rfl
theorem reportEq_symm  {X R : Type} (π : X → R) {x y : X} (h : ReportEq π x y) :
    ReportEq π y x := h.symm
theorem reportEq_trans {X R : Type} (π : X → R) {x y z : X}
    (h1 : ReportEq π x y) (h2 : ReportEq π y z) : ReportEq π x z := Eq.trans h1 h2

/-! `CoupledSection` and `coupled_two_edge_nontrivial_kernels_sound` (repaired
with explicit edge coboundaries and boundary-pinning hypotheses) have been moved
to `Aleph.«0.4.1.13.12.CoupledEdgeKernels»`. -/

/-! ## Section 8: Recovered-Content Axiom Census -/

#print axioms scope_primitive_obstruction
#print axioms scope_not_decodable
#print axioms bipartite_full_cover_without_diagonal_reuse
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
