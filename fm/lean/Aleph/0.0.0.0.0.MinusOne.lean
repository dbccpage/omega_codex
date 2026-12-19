import Init

/-!
# Aleph.MinusOne — Port-Linked Polarized Confrontation

Canonical flat root module at reading address `0.0.0.0.0` (no imports from
`PreMark`, `Mark`, or `Mathlib`). Zero-axiom constructive Lean 4 core (`Init`
only; no `sorry`, no `admit`, no `propext`, no `funext`, no `Classical.choice`,
no `Quot.sound`, no `omega`).

Provenance: consolidated from
`atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One/0.0.MinusOne.lean`
and `One/4.0.ConstructiveSynthesis.lean` (`F01` exclusive-verdict repair,
`4`-tier gluing stratification, Lawvere self-pairing theorem, and exact
`bitConfrontation` bridge into functional `KernelO`).

AuthorityEffect: None.
Terms: exhibited confrontation tokens `Tok`, two static port roles (`Role.adm`,
`Role.dem`), two-valued verdict (`Polarity.hit | .miss`), and an explicitly
declared port-gluing relation `Glue : Port Tok → Port Tok → Prop`.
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

private theorem bitGlue_adm_x_inv {X : Type u} {R : Type v} (π : X → R)
    (p₁ p₂ : Port (BitTok X)) (h : BitGlue π p₁ p₂) :
    bitAdmX p₁ = bitAdmX p₂ := by
  cases h <;> rfl

private theorem bitGlue_dem_tag_inv {X : Type u} {R : Type v} (π : X → R)
    (p₁ p₂ : Port (BitTok X)) (h : BitGlue π p₁ p₂) :
    bitDemTag p₁ = bitDemTag p₂ := by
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

theorem bitConfrontation_obstruction_iff_kernelO {X : Type u} {R : Type v}
    (π : X → R) (q : X → Bool) (a b : X) :
    (LocusEq (BitGlue π) ⟨.obs a, .dem⟩ ⟨.obs b, .dem⟩ ∧
      ExclusiveHit (bitConfrontation π q) ⟨.dem a, .adm⟩ ⟨.dem a, .dem⟩ ∧
      ExclusiveMiss (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem b, .dem⟩) ↔
    (π a = π b ∧ q a = true ∧ q b = false) := by
  constructor
  · rintro ⟨hrep, hh, hm⟩
    have hr := locusEq_invariant (BitGlue π) (bitRepInv π) (bitGlue_rep_inv π) hrep
    have hπ : π a = π b := Option.some.inj hr
    have hqa : q a = true := by
      cases hh.1 with
      | intro t ht =>
        have hdt := locusEq_invariant (BitGlue π) bitDemTag (bitGlue_dem_tag_inv π) ht.2.2
        cases t with
        | obs _ => cases ht.1
        | dem x =>
          have hx : x = a := Option.some.inj hdt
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
        have hdt := locusEq_invariant (BitGlue π) bitDemTag (bitGlue_dem_tag_inv π) ht.2.2
        cases t with
        | obs _ => cases hdt
        | dem x =>
          have hx : x = b := Option.some.inj hdt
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
    have hm_raw : HasMiss (bitConfrontation π q) ⟨.dem b, .adm⟩ ⟨.dem b, .dem⟩ :=
      ⟨.dem b, by change (match q b with | true => Polarity.hit | false => Polarity.miss) = Polarity.miss; rw [hqb],
        .refl _, .refl _⟩
    exact ⟨.fwd (.sameRep hπ),
      coherent_hasHit_to_exclusive hCoh hh_raw,
      coherent_hasMiss_to_exclusive hCoh hm_raw⟩

/-! ## Section 5: Master Audit & Zero-Axiom Census -/

#print axioms rolePreserving_implies_irreflHit
#print axioms coherent_opposite_verdict_separates_adm
#print axioms coherent_no_clash
#print axioms primitive_obstruction_forces_distinct_loci
#print axioms single_oriented_witness_consistent
#print axioms symmetric_apartness_refuted_by_single_witness
#print axioms g3_not_rolePreserving
#print axioms g3_not_transitive
#print axioms confrontation_lawvere_missing_image
#print axioms bitConfrontation_coherent
#print axioms bitConfrontation_obstruction_iff_kernelO

end Aleph.MinusOne
