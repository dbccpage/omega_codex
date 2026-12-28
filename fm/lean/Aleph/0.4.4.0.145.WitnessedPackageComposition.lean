import Aleph.«0.4.4.0.97.PresentationDescent»
import Computation.ReachCertificate
import ProjectionObstruction.DualWitness.GeneralCertificate
import Computation.CircuitCounting
import Computation.TuringRewriting
import Computation.PolyTimeClasses
import WitnessedDifference.ProbeAcquisition

/-!
# Aleph.«0.4.4.0.145.WitnessedPackageComposition»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/19L57G1/WitnessedPackageComposition.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
`import WitnessedDifference.BehavioralQuotient` does not resolve in this package. The declarations that needed it are not a proof of that missing target.
-/

/-!
# Witnessed Package Composition and Additive Certificate Cost (HYP-A-M2 / OWE-M2)

Formalizes sequential composition of witnessed presentation compressions and
step-bounded word-rewriting packages.

Separates:
1. Formal distinction: `WitnessedPackage` carries an emission-preserving
   `Compression` mapping pointed start states, explicit lists of declared
   `admissions` and `effects`, a certified move count `certSteps`, and a
   stated `workCost` under an explicit composition overhead `kappa`.
   `compose` preserves presentation equivalence (`Same`), accumulates
   `admissions` and `effects` monotonically, and obeys
   `workCost (g ∘ f) = workCost f + workCost g + kappa`.
2. Structural obstruction (`admission_cannot_vanish`): no admission carried by
   either factor can be dropped under `compose`.
3. Chain generalization (`PkgChain.collapse`) and `ReachCertificate` sequential
   move concatenation (`ReachCertPkg.seq`) via `ReachCertificate.run_append`.
4. Concrete `swapRules` witness evaluated via `decide`.

Lean 4 core only (`propext`, `Quot.sound` ceiling; zero `Classical.choice`, no proof placeholder).
AuthorityEffect: None.
-/

namespace OmegaCodex.WitnessedPackageComposition

open OmegaCodex.Presentation
open OmegaCodex.Computation.Rewriting
open OmegaCodex.Computation.ReachCertificate

universe u v w w₁ w₂ w₃

/-! ### Part 1: Generic Witnessed Package Composition over Presentations -/

/-- A step-bounded witnessed package mapping pointed presentation `p` to pointed
presentation `q`, with explicit unpriced `admissions`, declared `effects`, a
witnessed step count `certSteps`, and an explicit stated `workCost`. -/
structure WitnessedPackage {Context : Type u} {Readout : Type v}
    (Adm Eff : Type)
    (p : Pointed.{u, v, w₁} Context Readout)
    (q : Pointed.{u, v, w₂} Context Readout) where
  comp : Compression p.pres q.pres
  maps_start : comp.map p.start = q.start
  admissions : List Adm
  effects : List Eff
  certSteps : Nat
  workCost : Nat
  cost_covers_cert : certSteps ≤ workCost

namespace WitnessedPackage

/-- Any witnessed package preserves presentation emission equivalence (`Same`). -/
theorem same {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    (pkg : WitnessedPackage Adm Eff p q) : Same p q := by
  have hs := pkg.comp.same p.start
  change Same ⟨p.pres, p.start⟩ ⟨q.pres, pkg.comp.map p.start⟩ at hs
  rw [pkg.maps_start] at hs
  exact hs

/-- Identity witnessed package on any pointed presentation. -/
def refl {Context : Type u} {Readout : Type v} (Adm Eff : Type)
    (p : Pointed.{u, v, w} Context Readout) : WitnessedPackage Adm Eff p p where
  comp := Compression.refl p.pres
  maps_start := rfl
  admissions := []
  effects := []
  certSteps := 0
  workCost := 0
  cost_covers_cert := Nat.le_refl 0

/-- Sequential composition of two witnessed packages with explicit wiring overhead
`kappa` under the declared work measure. -/
def compose {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) : WitnessedPackage Adm Eff p r where
  comp := Compression.comp g.comp f.comp
  maps_start := by
    change g.comp.map (f.comp.map p.start) = r.start
    rw [f.maps_start, g.maps_start]
  admissions := f.admissions ++ g.admissions
  effects := f.effects ++ g.effects
  certSteps := f.certSteps + g.certSteps
  workCost := f.workCost + g.workCost + kappa
  cost_covers_cert :=
    Nat.le_trans (Nat.add_le_add f.cost_covers_cert g.cost_covers_cert)
      (Nat.le_add_right _ kappa)

theorem compose_preserves_same {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (_kappa : Nat) :
    Same p r :=
  Same.trans f.same g.same

theorem compose_admissions_iff {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) (a : Adm) :
    a ∈ (compose g f kappa).admissions ↔ a ∈ f.admissions ∨ a ∈ g.admissions := by
  simp only [compose, List.mem_append]

theorem compose_effects_iff {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) (e : Eff) :
    e ∈ (compose g f kappa).effects ↔ e ∈ f.effects ∨ e ∈ g.effects := by
  simp only [compose, List.mem_append]

theorem compose_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    (compose g f kappa).workCost = f.workCost + g.workCost + kappa := rfl

theorem compose_certSteps_le {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    (compose g f kappa).certSteps ≤ f.workCost + g.workCost + kappa :=
  (compose g f kappa).cost_covers_cert

/-- Structural obstruction against unpriced-input laundering: any admission in
either stage persists in the composed package's admissions list. -/
theorem admission_cannot_vanish {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) (a : Adm)
    (ha : a ∈ f.admissions ∨ a ∈ g.admissions) :
    a ∈ (compose g f kappa).admissions :=
  (compose_admissions_iff g f kappa a).mpr ha

end WitnessedPackage

/-! ### Part 2: Finite Chain Composition of Homogeneous-Universe Packages -/

/-- A sequential chain of compatible witnessed packages sharing universe `w`. -/
inductive PkgChain {Context : Type u} {Readout : Type v} (Adm Eff : Type) :
    Pointed.{u, v, w} Context Readout → Pointed.{u, v, w} Context Readout →
    Type (max (max u v) (w + 1)) where
  | nil (p : Pointed.{u, v, w} Context Readout) : PkgChain Adm Eff p p
  | cons {p q r : Pointed.{u, v, w} Context Readout}
      (head : WitnessedPackage.{u, v, w, w} Adm Eff p q)
      (kappa : Nat)
      (tail : PkgChain Adm Eff q r) : PkgChain Adm Eff p r

namespace PkgChain

def sumCosts {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → Nat
  | .nil _ => 0
  | .cons h _ t => h.workCost + t.sumCosts

def sumKappas {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → Nat
  | .nil _ => 0
  | .cons _ k t => k + t.sumKappas

def totalAdmissions {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → List Adm
  | .nil _ => []
  | .cons h _ t => h.admissions ++ t.totalAdmissions

def totalEffects {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} : PkgChain Adm Eff p q → List Eff
  | .nil _ => []
  | .cons h _ t => h.effects ++ t.totalEffects

def collapse {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    PkgChain Adm Eff p q → WitnessedPackage.{u, v, w, w} Adm Eff p q
  | .nil p => WitnessedPackage.refl Adm Eff p
  | .cons h k t => WitnessedPackage.compose t.collapse h k

theorem collapse_same {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout}
    (ch : PkgChain Adm Eff p q) : Same p q :=
  ch.collapse.same

theorem collapse_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    ∀ ch : PkgChain Adm Eff p q, ch.collapse.workCost = ch.sumCosts + ch.sumKappas
  | .nil _ => rfl
  | .cons h k t => by
    have ih := collapse_workCost t
    simp only [collapse, WitnessedPackage.compose, sumCosts, sumKappas, ih]
    omega

theorem collapse_admissions {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    ∀ ch : PkgChain Adm Eff p q, ch.collapse.admissions = ch.totalAdmissions
  | .nil _ => rfl
  | .cons h k t => by
    simp only [collapse, WitnessedPackage.compose, totalAdmissions, collapse_admissions t]

theorem collapse_effects {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout} :
    ∀ ch : PkgChain Adm Eff p q, ch.collapse.effects = ch.totalEffects
  | .nil _ => rfl
  | .cons h k t => by
    simp only [collapse, WitnessedPackage.compose, totalEffects, collapse_effects t]

end PkgChain

/-! ### Part 3: Sequential Rewrite-Certificate Composition (`ReachCertificate`) -/

/-- A step-bounded word-rewriting certificate from `s` to `t` under `RL`
together with its explicit admissions list and work budget. -/
structure ReachCertPkg (Adm : Type) (RL : Rules) (s t : Word) where
  cert : List Move
  validRun : OmegaCodex.Computation.ReachCertificate.run RL s cert = some t
  admissions : List Adm
  workCost : Nat
  cost_covers : cert.length ≤ workCost

namespace ReachCertPkg

/-- Sequential composition of word-rewriting certificate packages using
`ReachCertificate.run_append`. -/
def seq {Adm : Type} {RL : Rules} {s u t : Word}
    (p2 : ReachCertPkg Adm RL u t)
    (p1 : ReachCertPkg Adm RL s u)
    (kappa : Nat) : ReachCertPkg Adm RL s t where
  cert := p1.cert ++ p2.cert
  validRun := by
    rw [OmegaCodex.Computation.ReachCertificate.run_append, p1.validRun]
    exact p2.validRun
  admissions := p1.admissions ++ p2.admissions
  workCost := p1.workCost + p2.workCost + kappa
  cost_covers := by
    rw [List.length_append]
    exact Nat.le_trans (Nat.add_le_add p1.cost_covers p2.cost_covers) (Nat.le_add_right _ kappa)

theorem seq_cert_length {Adm : Type} {RL : Rules} {s u t : Word}
    (p2 : ReachCertPkg Adm RL u t) (p1 : ReachCertPkg Adm RL s u) (kappa : Nat) :
    (seq p2 p1 kappa).cert.length = p1.cert.length + p2.cert.length :=
  List.length_append

theorem seq_workCost {Adm : Type} {RL : Rules} {s u t : Word}
    (p2 : ReachCertPkg Adm RL u t) (p1 : ReachCertPkg Adm RL s u) (kappa : Nat) :
    (seq p2 p1 kappa).workCost = p1.workCost + p2.workCost + kappa := rfl

end ReachCertPkg

/-! ### Part 4: Concrete Kernel Witness on `swapRules` -/

def swapStep1 : ReachCertPkg String swapRules [1, 2, 2] [2, 1, 2] where
  cert := [(0, 0)]
  validRun := by decide
  admissions := ["swap_rule_12"]
  workCost := 1
  cost_covers := Nat.le_refl 1

def swapStep2 : ReachCertPkg String swapRules [2, 1, 2] [2, 2, 1] where
  cert := [(0, 1)]
  validRun := by decide
  admissions := ["swap_rule_12_shift1"]
  workCost := 1
  cost_covers := Nat.le_refl 1

def swapComposed : ReachCertPkg String swapRules [1, 2, 2] [2, 2, 1] :=
  ReachCertPkg.seq swapStep2 swapStep1 1

theorem swapComposed_cert : swapComposed.cert = [(0, 0), (0, 1)] := rfl

theorem swapComposed_valid_check :
    OmegaCodex.Computation.ReachCertificate.check swapRules [1, 2, 2] [2, 2, 1] swapComposed.cert = true := by
  decide

theorem swapComposed_reach :
    Reach (inRules swapRules) [1, 2, 2] [2, 2, 1] :=
  OmegaCodex.Computation.ReachCertificate.check_sound swapComposed_valid_check

theorem swapComposed_cost : swapComposed.workCost = 3 ∧ swapComposed.cert.length = 2 :=
  ⟨rfl, rfl⟩

/-! ### Part 5: Cost Monotonicity and Obstruction Witness Transport -/

theorem workCost_mono_left {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    f.workCost ≤ (WitnessedPackage.compose g f kappa).workCost := by
  rw [WitnessedPackage.compose_workCost]
  omega

theorem workCost_mono_right {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    {r : Pointed.{u, v, w₃} Context Readout}
    (g : WitnessedPackage Adm Eff q r)
    (f : WitnessedPackage Adm Eff p q)
    (kappa : Nat) :
    g.workCost ≤ (WitnessedPackage.compose g f kappa).workCost := by
  rw [WitnessedPackage.compose_workCost]
  omega

theorem total_certSteps_le_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout}
    (ch : PkgChain Adm Eff p q) :
    ch.collapse.certSteps ≤ ch.collapse.workCost :=
  ch.collapse.cost_covers_cert

theorem pkgChain_bounds_collapse_workCost {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p q : Pointed.{u, v, w} Context Readout}
    (ch : PkgChain Adm Eff p q) :
    ch.sumCosts ≤ ch.collapse.workCost ∧ ch.sumKappas ≤ ch.collapse.workCost := by
  rw [PkgChain.collapse_workCost]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- Constructive distinguishing word separating two pointed presentations. -/
structure DistinguishingWitness {Context : Type u} {Readout : Type v}
    (p : Pointed.{u, v, w₁} Context Readout)
    (q : Pointed.{u, v, w₂} Context Readout) where
  word : List Context
  separates : p.emission word ≠ q.emission word

theorem DistinguishingWitness.refutes_same {Context : Type u} {Readout : Type v}
    {p : Pointed.{u, v, w₁} Context Readout}
    {q : Pointed.{u, v, w₂} Context Readout}
    (w : DistinguishingWitness p q) : ¬ Same p q := by
  intro hsame
  exact w.separates (congrFun hsame w.word)

def DistinguishingWitness.transport {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p₁ : Pointed.{u, v, w₁} Context Readout}
    {p₂ : Pointed.{u, v, w₂} Context Readout}
    {q₁ : Pointed.{u, v, w₃} Context Readout}
    {q₂ : Pointed.{u, v, w} Context Readout}
    (pkgP : WitnessedPackage Adm Eff p₁ p₂)
    (pkgQ : WitnessedPackage Adm Eff q₁ q₂)
    (w : DistinguishingWitness p₂ q₂) :
    DistinguishingWitness p₁ q₁ where
  word := w.word
  separates := by
    have hp : p₁.emission w.word = p₂.emission w.word :=
      congrFun (WitnessedPackage.same pkgP) w.word
    have hq : q₁.emission w.word = q₂.emission w.word :=
      congrFun (WitnessedPackage.same pkgQ) w.word
    rw [hp, hq]
    exact w.separates

theorem transport_via_packages {Context : Type u} {Readout : Type v} {Adm Eff : Type}
    {p₁ : Pointed.{u, v, w₁} Context Readout}
    {p₂ : Pointed.{u, v, w₂} Context Readout}
    {q₁ : Pointed.{u, v, w₃} Context Readout}
    {q₂ : Pointed.{u, v, w} Context Readout}
    (pkgP : WitnessedPackage Adm Eff p₁ p₂)
    (pkgQ : WitnessedPackage Adm Eff q₁ q₂)
    (w : DistinguishingWitness p₂ q₂) :
    (DistinguishingWitness.transport pkgP pkgQ w).word = w.word ∧ ¬ Same p₁ q₁ :=
  ⟨rfl, (DistinguishingWitness.transport pkgP pkgQ w).refutes_same⟩

theorem obstruction_of_decideSame_false
    {Context Readout : Type} [DecidableEq Readout]
    {n m : Nat}
    (A : FinPresentation Context Readout n)
    (B : FinPresentation Context Readout m)
    (cs : List Context)
    (x : Fin n) (y : Fin m)
    (hfalse : decideSame A B cs x y = false) :
    ∃ word, WordOver cs word ∧ word.length < n * m ∧
      (⟨A.toPresentation, x⟩ : Pointed Context Readout).emission word ≠
      (⟨B.toPresentation, y⟩ : Pointed Context Readout).emission word :=
  distinguishing_word_lt A B cs x y hfalse

theorem fin_package_transport_obstruction
    {Context Readout Adm Eff : Type} [DecidableEq Readout]
    {n m : Nat}
    {p : Pointed.{0, 0, 0} Context Readout}
    {q : Pointed.{0, 0, 0} Context Readout}
    (A : FinPresentation Context Readout n)
    (B : FinPresentation Context Readout m)
    (cs : List Context)
    (x : Fin n) (y : Fin m)
    (pkgP : WitnessedPackage Adm Eff p ⟨A.toPresentation, x⟩)
    (pkgQ : WitnessedPackage Adm Eff q ⟨B.toPresentation, y⟩)
    (hfalse : decideSame A B cs x y = false) :
    ¬ Same p q ∧
      ∃ word, WordOver cs word ∧ word.length < n * m ∧ p.emission word ≠ q.emission word := by
  obtain ⟨word, hover, hlt, hne⟩ := obstruction_of_decideSame_false A B cs x y hfalse
  let w : DistinguishingWitness p q := DistinguishingWitness.transport pkgP pkgQ ⟨word, hne⟩
  exact ⟨w.refutes_same, word, hover, hlt, w.separates⟩

/-! ### Part 6: Non-Unit L1 Dual Witness on the Pentachoron K5 (HYP-A-M1) -/

open ProjectionObstruction.DualWitness

/-- Ordered edges of the complete graph `K₅` (5 vertices, 10 oriented edges `(u, v)` with `u < v`). -/
def pentachoronEdges : Fin 10 → Fin 5 × Fin 5
  | ⟨0, _⟩ => (⟨0, by decide⟩, ⟨1, by decide⟩)
  | ⟨1, _⟩ => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | ⟨2, _⟩ => (⟨0, by decide⟩, ⟨3, by decide⟩)
  | ⟨3, _⟩ => (⟨0, by decide⟩, ⟨4, by decide⟩)
  | ⟨4, _⟩ => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | ⟨5, _⟩ => (⟨1, by decide⟩, ⟨3, by decide⟩)
  | ⟨6, _⟩ => (⟨1, by decide⟩, ⟨4, by decide⟩)
  | ⟨7, _⟩ => (⟨2, by decide⟩, ⟨3, by decide⟩)
  | ⟨8, _⟩ => (⟨2, by decide⟩, ⟨4, by decide⟩)
  | ⟨9, _⟩ => (⟨3, by decide⟩, ⟨4, by decide⟩)

/-- Discrete coboundary operator `(d₀ γ)(u, v) = γ(v) - γ(u)` on `K₅`. -/
def pentachoronCoboundary (gamma : Fin 5 → Int) (e : Fin 10) : Int :=
  let (u, v) := pentachoronEdges e
  gamma v - gamma u

/-- Non-unit positive edge weights on `K₅`: `(2, 3, 1, 4, 2, 2, 3, 2, 1, 1)`. -/
def pentachoronWeights : Fin 10 → Nat
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 3
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 1
  | ⟨9, _⟩ => 1

/-- Frustrated defect curvature on `K₅`: `(2, -4, 3, 0, 1, 0, 0, 0, -2, 2)`. -/
def pentachoronCurvature : Fin 10 → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -4
  | ⟨2, _⟩ => 3
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => -2
  | ⟨9, _⟩ => 2

/-- Non-unit weighted L1 discrete linear system on `K₅`. -/
def pentachoronSystem : DiscreteLinearSystem 10 5 where
  applyM := pentachoronCoboundary
  curvatureK := pentachoronCurvature
  weights := pentachoronWeights

/-- Cycle cocycle `Y = 2*(0→1→2→0) + (0→3→4→2→0)` on `K₅`: `(2, -3, 1, 0, 2, 0, 0, 0, -1, 1)`. -/
def pentachoronCocycle : Fin 10 → Int
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => -3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 0
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => -1
  | ⟨9, _⟩ => 1

theorem pentachoronCocycle_box :
    ∀ e : Fin 10, Int.natAbs (pentachoronCocycle e) ≤ pentachoronSystem.weights e := by
  decide

theorem pentachoronCocycle_is_cocycle (gamma : Fin 5 → Int) :
    dotProduct pentachoronCocycle (pentachoronSystem.applyM gamma) = 0 := by
  simp [dotProduct, finSum, pentachoronSystem, pentachoronCoboundary, pentachoronEdges,
    pentachoronCocycle]
  omega

/-- Dual-witness certificate for `pentachoronSystem` constructed via `ofBoxCocycle` at `γ* = 0`. -/
def pentachoronCertificate : DualWitnessCertificateCore pentachoronSystem :=
  DualWitnessCertificateCore.ofBoxCocycle pentachoronSystem
    (fun _ => 0)
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoronCocycle_is_cocycle
    (by decide)

theorem pentachoron_certificate_optimal (gamma : Fin 5 → Int) :
    pentachoronSystem.primalObjective pentachoronCertificate.gammaStar ≤
      pentachoronSystem.primalObjective gamma :=
  ofBoxCocycle_optimal pentachoronSystem
    (fun _ => 0)
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoronCocycle_is_cocycle
    (by decide)
    gamma

/-- Non-zero target gauge `(0, 2, -1, 3, -2)` on `K₅`. -/
def pentachoronGaugeStar : Fin 5 → Int
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => -2

/-- Gauge-shifted `K₅` system whose optimal gauge is non-zero `pentachoronGaugeStar`. -/
def pentachoronShiftedSystem : DiscreteLinearSystem 10 5 where
  applyM := pentachoronCoboundary
  curvatureK := fun e => pentachoronCurvature e + pentachoronCoboundary pentachoronGaugeStar e
  weights := pentachoronWeights

theorem pentachoronShifted_residual_eq (e : Fin 10) :
    pentachoronShiftedSystem.residual pentachoronGaugeStar e = pentachoronCurvature e := by
  simp [DiscreteLinearSystem.residual, pentachoronShiftedSystem]

theorem pentachoron_shifted_cocycle (gamma : Fin 5 → Int) :
    dotProduct pentachoronCocycle (pentachoronShiftedSystem.applyM gamma) = 0 :=
  pentachoronCocycle_is_cocycle gamma

def pentachoronShiftedCertificate : DualWitnessCertificateCore pentachoronShiftedSystem :=
  DualWitnessCertificateCore.ofBoxCocycle pentachoronShiftedSystem
    pentachoronGaugeStar
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoron_shifted_cocycle
    (by decide)

theorem pentachoron_shifted_certificate_optimal (gamma : Fin 5 → Int) :
    pentachoronShiftedSystem.primalObjective pentachoronGaugeStar ≤
      pentachoronShiftedSystem.primalObjective gamma :=
  ofBoxCocycle_optimal pentachoronShiftedSystem
    pentachoronGaugeStar
    pentachoronCocycle
    pentachoronCocycle_box
    pentachoron_shifted_cocycle
    (by decide)
    gamma

theorem pentachoron_zero_gauge_suboptimal :
    pentachoronShiftedSystem.primalObjective pentachoronGaugeStar <
      pentachoronShiftedSystem.primalObjective (fun _ => 0) := by
  decide

/-- Bottleneck weights shrinking edge `e₀ = (0, 1)` capacity from `2` to `1`. -/
def pentachoronBottleneckWeights : Fin 10 → Nat
  | ⟨0, _⟩ => 1
  | e => pentachoronWeights e

/-- Bottleneck `K₅` system sharing curvature `pentachoronCurvature` with tighter weight on `e₀`. -/
def pentachoronBottleneckSystem : DiscreteLinearSystem 10 5 where
  applyM := pentachoronCoboundary
  curvatureK := pentachoronCurvature
  weights := pentachoronBottleneckWeights

theorem pentachoron_bottleneck_breaks_naive_cocycle :
    ¬ (∀ e : Fin 10, Int.natAbs (pentachoronCocycle e) ≤ pentachoronBottleneckSystem.weights e) := by
  intro h
  have h0 := h ⟨0, by decide⟩
  revert h0
  decide

/-- Rerouted cocycle `(1, -3, 1, 1, 2, 0, -1, 0, -1, 1)` shifting 1 unit onto path `0 → 4 → 1`. -/
def pentachoronReroutedCocycle : Fin 10 → Int
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -3
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => -1
  | ⟨7, _⟩ => 0
  | ⟨8, _⟩ => -1
  | ⟨9, _⟩ => 1

theorem pentachoronReroutedCocycle_box :
    ∀ e : Fin 10,
      Int.natAbs (pentachoronReroutedCocycle e) ≤ pentachoronBottleneckSystem.weights e := by
  decide

theorem pentachoronReroutedCocycle_is_cocycle (gamma : Fin 5 → Int) :
    dotProduct pentachoronReroutedCocycle (pentachoronBottleneckSystem.applyM gamma) = 0 := by
  simp [dotProduct, finSum, pentachoronBottleneckSystem, pentachoronCoboundary,
    pentachoronEdges, pentachoronReroutedCocycle]
  omega

def pentachoronReroutedCertificate :
    DualWitnessCertificateCore pentachoronBottleneckSystem :=
  DualWitnessCertificateCore.ofBoxCocycle pentachoronBottleneckSystem
    (fun _ => 0)
    pentachoronReroutedCocycle
    pentachoronReroutedCocycle_box
    pentachoronReroutedCocycle_is_cocycle
    (by decide)

theorem pentachoron_rerouted_certificate_optimal (gamma : Fin 5 → Int) :
    pentachoronBottleneckSystem.primalObjective pentachoronReroutedCertificate.gammaStar ≤
      pentachoronBottleneckSystem.primalObjective gamma :=
  ofBoxCocycle_optimal pentachoronBottleneckSystem
    (fun _ => 0)
    pentachoronReroutedCocycle
    pentachoronReroutedCocycle_box
    pentachoronReroutedCocycle_is_cocycle
    (by decide)
    gamma

/-! ### Part 7: 5-Input Circuit Counting Lower Bound and Package Obstruction (HYP-A-M3) -/

open OmegaCodex.Computation.CircuitCounting

/-- Exact circuit count at `n = 5, s = 4` (`25401600`, note `5^2 * 6^2 * 7^2 * 8^2 * 9`),
    and counting failure at `n = 5, s = 6` (`251475840000 ≥ 2^32`). -/
theorem count_5_4_and_5_6 :
    circuitCount 5 4 = 25401600 ∧ ¬ circuitCount 5 6 < 2 ^ 2 ^ 5 :=
  ⟨rfl, by decide⟩

/-- Constructive 5-input Boolean function separation against all `≤ 5`-gate 2-input NAND
    circuits, built directly from `OmegaCodex.Computation.CircuitCounting.five_input_needs_six`
    (`propext`, `Quot.sound` only). -/
theorem five_input_fn_needs_six :
    ∃ f : (Fin 5 → Bool) → Bool, ∀ s' c, s' ≤ 5 → WF 5 s' c →
      ∃ x : Fin 5 → Bool, eval c x ≠ f x := by
  obtain ⟨t, ht, hno⟩ := OmegaCodex.Computation.CircuitCounting.five_input_needs_six
  have htl : t.length = (bitLists 5).length := by
    rw [length_bitLists]
    exact (mem_bitLists _ t).1 ht
  refine ⟨fun x => lookupD (bitLists 5) t (List.ofFn x), fun s' c hs hwf => ?_⟩
  by_cases hex : ∃ l, l ∈ bitLists 5 ∧ evalL c l ≠ lookupD (bitLists 5) t l
  · obtain ⟨l, hl, hne⟩ := hex
    have hlen := (mem_bitLists 5 l).1 hl
    refine ⟨fun i => l[i.val]'(Nat.lt_of_lt_of_eq i.isLt hlen.symm), ?_⟩
    simp only [eval, ofFn_of_length l 5 hlen]
    exact hne
  · exfalso
    apply hno s' c hs hwf
    rw [← map_lookupD (bitLists 5) t (nodup_bitLists 5) htl]
    apply List.map_congr_left
    intro l hl
    apply Decidable.byContradiction
    intro hne
    exact hex ⟨l, hl, hne⟩

/-- One-step pointed presentation evaluating a Boolean function `f : (Fin n → Bool) → Bool`
    on any singleton context `[x]`. -/
def boolFnPointed {n : Nat} (f : (Fin n → Bool) → Bool) :
    Pointed.{0, 0, 0} (Fin n → Bool) Bool where
  pres := {
    State := Bool
    act := fun x _ => f x
    observe := id
  }
  start := false

theorem boolFnPointed_emission_singleton {n : Nat} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) :
    (boolFnPointed f).emission [x] = f x :=
  rfl

/-- Transport of the 5-input `≤ 5`-gate circuit separation along witnessed compression packages
    into any pair of pointed presentations `(p, q)`. -/
theorem five_input_package_obstruction :
    ∃ f : (Fin 5 → Bool) → Bool,
      ∀ (s' : Nat) (c : Circuit), s' ≤ 5 → WF 5 s' c →
        ∀ {Adm Eff : Type}
          (p : Pointed.{0, 0, 0} (Fin 5 → Bool) Bool)
          (q : Pointed.{0, 0, 0} (Fin 5 → Bool) Bool),
          WitnessedPackage Adm Eff p (boolFnPointed f) →
          WitnessedPackage Adm Eff q (boolFnPointed (fun x : Fin 5 → Bool => eval c x)) →
          ¬ Same p q ∧ ∃ x : Fin 5 → Bool, p.emission [x] ≠ q.emission [x] := by
  obtain ⟨f, hf⟩ := five_input_fn_needs_six
  refine ⟨f, fun s' c hs hwf Adm Eff p q pkgP pkgQ => ?_⟩
  obtain ⟨x, hne⟩ := hf s' c hs hwf
  have hsep : (boolFnPointed f).emission [x] ≠
      (boolFnPointed (fun y : Fin 5 → Bool => eval c y)).emission [x] := by
    rw [boolFnPointed_emission_singleton, boolFnPointed_emission_singleton]
    exact fun h => hne h.symm
  let w : DistinguishingWitness p q := DistinguishingWitness.transport pkgP pkgQ ⟨[x], hsep⟩
  exact ⟨w.refutes_same, x, w.separates⟩

/-! ### Part 8: Dynamic Behavioral Quotient Perturbation (`HYP-B1`) -/

section DynamicBehavioralQuotient

open WitnessedDifference.BehavioralQuotient

def updateTransition {State Context : Type _} [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (u : State) (ctx0 : Context) (tgt : State) :
    Context → State → State :=
  fun ctx s => if ctx = ctx0 ∧ s = u then tgt else action ctx s

def ReachesState {State Context : Type _}
    (action : Context → State → State) (src target : State) : Prop :=
  ∃ w : List Context, run action w src = target

theorem behavioralEq_iff_obs_and_succ {State Context Readout : Type _}
    (action : Context → State → State) (observe : State → Readout) (x y : State) :
    BehavioralEq action observe x y ↔
      observe x = observe y ∧ ∀ c : Context, BehavioralEq action observe (action c x) (action c y) := by
  constructor
  · intro h
    exact ⟨h [], fun c w => h (c :: w)⟩
  · intro ⟨hobs, hsucc⟩ word
    cases word with
    | nil => exact hobs
    | cons c rest => exact hsucc c rest

theorem withinClassUpdate_run_observe_eq {State Context Readout : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (observe : State → Readout)
    (u : State) (ctx0 : Context) (tgt : State)
    (hsim : BehavioralEq action observe (action ctx0 u) tgt) :
    ∀ (w : List Context) (s : State),
      observe (run (updateTransition action u ctx0 tgt) w s) = observe (run action w s) := by
  intro w
  induction w with
  | nil =>
    intro s
    rfl
  | cons c rest ih =>
    intro s
    change observe (run (updateTransition action u ctx0 tgt) rest
        (updateTransition action u ctx0 tgt c s)) =
      observe (run action rest (action c s))
    dsimp only [updateTransition]
    by_cases hhit : c = ctx0 ∧ s = u
    · rw [if_pos hhit, ih tgt]
      rcases hhit with ⟨rfl, rfl⟩
      exact (hsim rest).symm
    · rw [if_neg hhit, ih (action c s)]

theorem withinClassUpdate_behavioralEq_iff {State Context Readout : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (observe : State → Readout)
    (u : State) (ctx0 : Context) (tgt : State)
    (hsim : BehavioralEq action observe (action ctx0 u) tgt)
    (x y : State) :
    BehavioralEq (updateTransition action u ctx0 tgt) observe x y ↔
      BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hx := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w x
    have hy := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w y
    exact hx.symm.trans ((h w).trans hy)
  · intro h w
    have hx := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w x
    have hy := withinClassUpdate_run_observe_eq action observe u ctx0 tgt hsim w y
    exact hx.trans ((h w).trans hy.symm)

theorem outsideCone_run_eq {State Context : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (u : State) (ctx0 : Context) (tgt : State) :
    ∀ (w : List Context) (s : State), ¬ ReachesState action s u →
      run (updateTransition action u ctx0 tgt) w s = run action w s := by
  intro w
  induction w with
  | nil =>
    intro s _
    rfl
  | cons c rest ih =>
    intro s hno
    have hsu : s ≠ u := fun h => hno ⟨[], h⟩
    have hnoNext : ¬ ReachesState action (action c s) u := by
      rintro ⟨v, hv⟩
      exact hno ⟨c :: v, hv⟩
    change run (updateTransition action u ctx0 tgt) rest
        (updateTransition action u ctx0 tgt c s) =
      run action rest (action c s)
    dsimp only [updateTransition]
    have hnot : ¬ (c = ctx0 ∧ s = u) := fun ⟨_, hs⟩ => hsu hs
    rw [if_neg hnot, ih (action c s) hnoNext]

theorem outsideCone_behavioralEq_iff {State Context Readout : Type _}
    [DecidableEq State] [DecidableEq Context]
    (action : Context → State → State) (observe : State → Readout)
    (u : State) (ctx0 : Context) (tgt : State)
    (x y : State)
    (hx : ¬ ReachesState action x u) (hy : ¬ ReachesState action y u) :
    BehavioralEq (updateTransition action u ctx0 tgt) observe x y ↔
      BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hrx := outsideCone_run_eq action u ctx0 tgt w x hx
    have hry := outsideCone_run_eq action u ctx0 tgt w y hy
    have hxy := h w
    rw [hrx, hry] at hxy
    exact hxy
  · intro h w
    have hrx := outsideCone_run_eq action u ctx0 tgt w x hx
    have hry := outsideCone_run_eq action u ctx0 tgt w y hy
    rw [hrx, hry]
    exact h w

private def crossObs4 (s : Fin 4) : Bool := s == 3

private def crossAct4 (_ : Unit) (s : Fin 4) : Fin 4 :=
  if s == 2 || s == 3 then 3 else 0

theorem crossClassUpdate_splits_and_merges :
    let act' := updateTransition crossAct4 (1 : Fin 4) () (3 : Fin 4)
    BehavioralEq crossAct4 crossObs4 0 1 ∧
      ¬ BehavioralEq crossAct4 crossObs4 1 2 ∧
      ¬ BehavioralEq act' crossObs4 0 1 ∧
      BehavioralEq act' crossObs4 1 2 := by
  intro act'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    cases w with
    | nil => rfl
    | cons u rest =>
      have h0 : crossAct4 u 0 = (0 : Fin 4) := rfl
      have h1 : crossAct4 u 1 = (0 : Fin 4) := rfl
      change crossObs4 (run crossAct4 rest (crossAct4 u 0)) =
        crossObs4 (run crossAct4 rest (crossAct4 u 1))
      rw [h0, h1]
  · intro h
    have h1 := h [()]
    have h0 : crossObs4 (WitnessedDifference.BehavioralQuotient.run crossAct4 [()] 1) = false := rfl
    have h3 : crossObs4 (WitnessedDifference.BehavioralQuotient.run crossAct4 [()] 2) = true := rfl
    rw [h0, h3] at h1
    exact Bool.noConfusion h1
  · intro h
    have h1 := h [()]
    have h0 : crossObs4 (WitnessedDifference.BehavioralQuotient.run act' [()] 0) = false := rfl
    have h3 : crossObs4 (WitnessedDifference.BehavioralQuotient.run act' [()] 1) = true := rfl
    rw [h0, h3] at h1
    exact Bool.noConfusion h1
  · intro w
    cases w with
    | nil => rfl
    | cons u rest =>
      cases u
      have h1 : act' () 1 = 3 := rfl
      have h2 : act' () 2 = 3 := rfl
      change crossObs4 (run act' rest (act' () 1)) =
        crossObs4 (run act' rest (act' () 2))
      rw [h1, h2]

end DynamicBehavioralQuotient

/-! ### Part 9: Clocked `TM0` Semantics, `CleanTM0` Composition, & `allTrue` Separation (`HYP-N1-M0` / Partial `OWE-54` Part (a)) -/

section CleanTM0CostModel

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.PolyTimeClasses

abbrev TmCell : Type := Option Bool

def encodeRight : List Bool → List TmCell
  | [] => []
  | b :: bs => some b :: encodeRight bs

def initCfg (q0 : Nat) : List Bool → Cfg TmCell Nat
  | [] => { q := q0, head := none, left := [], right := [] }
  | b :: bs => { q := q0, head := some b, left := [], right := encodeRight bs }

def readBits : List TmCell → List Bool
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: readBits rest

def decodeCfg {Λ : Type} (c : Cfg TmCell Λ) : List Bool :=
  match c.head with
  | none => []
  | some b => b :: readBits c.right

private def countCell : TmCell → Nat
  | none => 0
  | some _ => 1

def countSomeList : List TmCell → Nat
  | [] => 0
  | cell :: rest => countCell cell + countSomeList rest

def countSomeCfg {Λ : Type} (c : Cfg TmCell Λ) : Nat :=
  countCell c.head + countSomeList c.left + countSomeList c.right

def runClocked {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ) :
    Nat → Cfg Γ Λ → Cfg Γ Λ × Nat
  | 0, c => (c, 0)
  | k + 1, c =>
    match step M c with
    | none => (c, 0)
    | some c' =>
      let res := runClocked M k c'
      (res.1, res.2 + 1)

private theorem readBits_encodeRight (w : List Bool) : readBits (encodeRight w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [encodeRight, readBits, ih]

theorem decodeCfg_initCfg (q0 : Nat) (w : List Bool) : decodeCfg (initCfg q0 w) = w := by
  cases w with
  | nil => rfl
  | cons b bs => simp only [initCfg, decodeCfg, readBits_encodeRight]

theorem readBits_length_le_countSome (cs : List TmCell) :
    (readBits cs).length ≤ countSomeList cs := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons cell rest ih =>
    cases cell with
    | none =>
      dsimp only [readBits, List.length_nil]
      exact Nat.zero_le _
    | some b =>
      dsimp only [readBits, List.length_cons, countSomeList, countCell]
      omega

private theorem decodeCfg_length_le_countSome {Λ : Type} (c : Cfg TmCell Λ) :
    (decodeCfg c).length ≤ countSomeCfg c := by
  dsimp only [decodeCfg, countSomeCfg]
  cases h : c.head with
  | none => exact Nat.zero_le _
  | some b =>
    dsimp only [List.length_cons, countCell]
    have hrb := readBits_length_le_countSome c.right
    omega

private theorem countSomeList_encodeRight (w : List Bool) :
    countSomeList (encodeRight w) = w.length := by
  induction w with
  | nil => rfl
  | cons _ bs ih =>
    dsimp only [encodeRight, countSomeList, countCell, List.length_cons]
    omega

private theorem countSomeCfg_initCfg (q0 : Nat) (w : List Bool) :
    countSomeCfg (initCfg q0 w) = w.length := by
  cases w with
  | nil => rfl
  | cons _ bs =>
    dsimp only [initCfg, countSomeCfg, countSomeList, countCell, List.length_cons]
    rw [countSomeList_encodeRight]
    omega

theorem step_countSome_le {Λ : Type} (M : Machine TmCell Λ) (c c' : Cfg TmCell Λ)
    (hstep : step M c = some c') :
    countSomeCfg c' ≤ countSomeCfg c + 1 := by
  dsimp only [step] at hstep
  cases hM : M c.q c.head with
  | none => rw [hM] at hstep; cases hstep
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    rw [hM] at hstep
    cases stmt with
    | write cell =>
      dsimp only at hstep
      cases hstep
      dsimp only [countSomeCfg]
      have hcell : countCell cell ≤ 1 := match cell with
        | none => Nat.zero_le 1
        | some _ => Nat.le_refl 1
      omega
    | moveLeft =>
      cases hl : c.left with
      | nil =>
        rw [hl] at hstep
        dsimp only at hstep
        cases hstep
        have hhd0 : ([] : List TmCell).headD default = none := rfl
        have htl0 : ([] : List TmCell).tail = [] := rfl
        dsimp only [countSomeCfg, countSomeList]
        rw [hhd0, htl0]
        dsimp only [countSomeList, countCell]
        omega
      | cons l ls =>
        rw [hl] at hstep
        dsimp only at hstep
        cases hstep
        have hhd1 : (l :: ls).headD default = l := rfl
        have htl1 : (l :: ls).tail = ls := rfl
        dsimp only [countSomeCfg]
        rw [hl, hhd1, htl1]
        dsimp only [countSomeList]
        omega
    | moveRight =>
      cases hr : c.right with
      | nil =>
        rw [hr] at hstep
        dsimp only at hstep
        cases hstep
        have hhd0 : ([] : List TmCell).headD default = none := rfl
        have htl0 : ([] : List TmCell).tail = [] := rfl
        dsimp only [countSomeCfg, countSomeList]
        rw [hhd0, htl0]
        dsimp only [countSomeList, countCell]
        omega
      | cons r rs =>
        rw [hr] at hstep
        dsimp only at hstep
        cases hstep
        have hhd1 : (r :: rs).headD default = r := rfl
        have htl1 : (r :: rs).tail = rs := rfl
        dsimp only [countSomeCfg]
        rw [hr, hhd1, htl1]
        dsimp only [countSomeList]
        omega

theorem runClocked_steps_le {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ) :
    ∀ (k : Nat) (c : Cfg Γ Λ), (runClocked M k c).2 ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, c => by
    simp only [runClocked]
    cases step M c with
    | none => exact Nat.zero_le _
    | some c' => exact Nat.add_le_add_right (runClocked_steps_le M k c') 1

private theorem runClocked_countSome_le {Λ : Type} (M : Machine TmCell Λ) :
    ∀ (k : Nat) (c : Cfg TmCell Λ),
      countSomeCfg (runClocked M k c).1 ≤ countSomeCfg c + (runClocked M k c).2
  | 0, c => Nat.le_refl _
  | k + 1, c => by
    cases hs : step M c with
    | none =>
      have hr : runClocked M (k + 1) c = (c, 0) := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      exact Nat.le_refl _
    | some c' =>
      have hrfst : (runClocked M (k + 1) c).1 = (runClocked M k c').1 := by
        dsimp only [runClocked]
        rw [hs]
      have hrsnd : (runClocked M (k + 1) c).2 = (runClocked M k c').2 + 1 := by
        dsimp only [runClocked]
        rw [hs]
      rw [hrfst, hrsnd]
      have ih := runClocked_countSome_le M k c'
      have hsc := step_countSome_le M c c' hs
      omega

theorem runClocked_size_law (M : Machine TmCell Nat) (q0 : Nat) (k : Nat) (x : List Bool) :
    (decodeCfg (runClocked M k (initCfg q0 x)).1).length ≤
      (runClocked M k (initCfg q0 x)).2 + x.length := by
  have h1 := decodeCfg_length_le_countSome (runClocked M k (initCfg q0 x)).1
  have h2 := runClocked_countSome_le M k (initCfg q0 x)
  have h3 := countSomeCfg_initCfg q0 x
  omega

private theorem step_eq_none_iff {Γ Λ : Type} [Inhabited Γ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) :
    step M c = none ↔ M c.q c.head = none := by
  dsimp only [step]
  cases h : M c.q c.head with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write _ => constructor <;> intro hbad <;> cases hbad
    | moveLeft =>
      cases c.left <;> constructor <;> intro hbad <;> cases hbad
    | moveRight =>
      cases c.right <;> constructor <;> intro hbad <;> cases hbad

private theorem runClocked_halt_mono {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ)
    (b : Nat) :
    ∀ (c : Cfg Γ Λ),
      step M (runClocked M b c).1 = none →
      ∀ b' : Nat, (runClocked M b c).2 ≤ b' →
        runClocked M b' c = runClocked M b c := by
  induction b with
  | zero =>
    intro c hhalt b' _
    dsimp only [runClocked] at hhalt ⊢
    cases b' with
    | zero => rfl
    | succ m =>
      dsimp only [runClocked]
      rw [hhalt]
  | succ k ih =>
    intro c hhalt b' hge
    cases hs : step M c with
    | none =>
      have hr : runClocked M (k + 1) c = (c, 0) := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      cases b' with
      | zero => rfl
      | succ m =>
        dsimp only [runClocked]
        rw [hs]
    | some c' =>
      have hr : runClocked M (k + 1) c = ((runClocked M k c').1, (runClocked M k c').2 + 1) := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr] at hhalt hge ⊢
      cases b' with
      | zero =>
        dsimp only at hge
        exact False.elim (Nat.not_succ_le_zero _ hge)
      | succ m =>
        dsimp only [runClocked]
        rw [hs]
        dsimp only at hge ⊢
        have hm : (runClocked M k c').2 ≤ m := Nat.le_of_succ_le_succ hge
        rw [ih c' hhalt m hm]

structure CleanTM0 where
  start : Nat
  mach : Machine TmCell Nat
  fuel : List Bool → Nat
  halted : ∀ x : List Bool,
    step mach (runClocked mach (fuel x) (initCfg start x)).1 = none
  clean : ∀ x : List Bool,
    let c := (runClocked mach (fuel x) (initCfg start x)).1
    c = initCfg c.q (decodeCfg c)

def seqMachine (M1 M2 : Machine TmCell Nat) (m2Start : Nat) : Machine TmCell Nat :=
  fun q hd =>
    if q % 2 == 0 then
      match M1 (q / 2) hd with
      | some (q', st) => some (2 * q', st)
      | none => some (2 * m2Start + 1, .write hd)
    else
      match M2 (q / 2) hd with
      | some (q', st) => some (2 * q' + 1, st)
      | none => none

private def liftL (c : Cfg TmCell Nat) : Cfg TmCell Nat :=
  { c with q := 2 * c.q }

private def liftR (c : Cfg TmCell Nat) : Cfg TmCell Nat :=
  { c with q := 2 * c.q + 1 }

private theorem step_seqMachine_liftR (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (c : Cfg TmCell Nat) :
    step (seqMachine M1 M2 m2Start) (liftR c) =
      match step M2 c with
      | none => none
      | some c' => some (liftR c') := by
  have hmod1 : (2 * c.q + 1) % 2 = 1 := by omega
  have hmod : ((2 * c.q + 1) % 2 == 0) = false := by rw [hmod1]; rfl
  have hdiv : (2 * c.q + 1) / 2 = c.q := by omega
  dsimp only [step, liftR, seqMachine]
  rw [hmod, if_neg (fun h => Bool.noConfusion h), hdiv]
  cases h2 : M2 c.q c.head with
  | none => rfl
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write _ => rfl
    | moveLeft => cases c.left <;> rfl
    | moveRight => cases c.right <;> rfl

private theorem runClocked_seqMachine_liftR (M1 M2 : Machine TmCell Nat) (m2Start : Nat) :
    ∀ (b : Nat) (c : Cfg TmCell Nat),
      runClocked (seqMachine M1 M2 m2Start) b (liftR c) =
        let res := runClocked M2 b c
        (liftR res.1, res.2)
  | 0, _ => rfl
  | b + 1, c => by
    simp only [runClocked, step_seqMachine_liftR]
    cases step M2 c with
    | none => rfl
    | some c' =>
      simp only [runClocked_seqMachine_liftR M1 M2 m2Start b c']

private theorem step_seqMachine_liftL_some (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (c c' : Cfg TmCell Nat) (hs : step M1 c = some c') :
    step (seqMachine M1 M2 m2Start) (liftL c) = some (liftL c') := by
  have hmod0 : (2 * c.q) % 2 = 0 := by omega
  have hmod : ((2 * c.q) % 2 == 0) = true := by rw [hmod0]; rfl
  have hdiv : (2 * c.q) / 2 = c.q := by omega
  dsimp only [step, liftL, seqMachine] at hs ⊢
  rw [hmod, if_pos rfl, hdiv]
  cases h1 : M1 c.q c.head with
  | none => rw [h1] at hs; cases hs
  | some trans =>
    rw [h1] at hs
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write _ => dsimp only at hs ⊢; cases hs; rfl
    | moveLeft => dsimp only at hs ⊢; cases hs; dsimp only [liftL]
    | moveRight => dsimp only at hs ⊢; cases hs; dsimp only [liftL]

private def withQ {Γ Λ : Type} (q' : Λ) (c : Cfg Γ Λ) : Cfg Γ Λ :=
  { q := q', head := c.head, left := c.left, right := c.right }

private theorem step_seqMachine_liftL_none (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (c : Cfg TmCell Nat) (hs : step M1 c = none) :
    step (seqMachine M1 M2 m2Start) (liftL c) =
      some (liftR (withQ m2Start c)) := by
  have hm : M1 c.q c.head = none := (step_eq_none_iff M1 c).mp hs
  have hmod0 : (2 * c.q) % 2 = 0 := by omega
  have hmod : ((2 * c.q) % 2 == 0) = true := by rw [hmod0]; rfl
  have hdiv : (2 * c.q) / 2 = c.q := by omega
  dsimp only [step, liftL, liftR, seqMachine, withQ]
  rw [hmod, if_pos rfl, hdiv, hm]

private theorem runClocked_seqMachine_liftL (M1 M2 : Machine TmCell Nat) (m2Start : Nat)
    (k1 : Nat) :
    ∀ (c : Cfg TmCell Nat) (b k2 : Nat),
      step M1 (runClocked M1 k1 c).1 = none →
      step M2 (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).1 = none →
      (runClocked M1 k1 c).2 + 1 +
          (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).2 ≤ b →
      runClocked (seqMachine M1 M2 m2Start) b (liftL c) =
        (liftR (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).1,
          (runClocked M1 k1 c).2 + 1 +
            (runClocked M2 k2 (withQ m2Start (runClocked M1 k1 c).1)).2) := by
  induction k1 with
  | zero =>
    intro c b k2 h1 h2 hb
    have hr1fst : (runClocked M1 0 c).1 = c := rfl
    have hr1snd : (runClocked M1 0 c).2 = 0 := rfl
    rw [hr1fst] at h1 h2 hb ⊢
    rw [hr1snd] at hb ⊢
    cases b with
    | zero => exfalso; omega
    | succ b' =>
      have hsr := step_seqMachine_liftL_none M1 M2 m2Start c h1
      dsimp only [runClocked]
      rw [hsr]
      dsimp only
      rw [runClocked_seqMachine_liftR]
      have hb' : (runClocked M2 k2 (withQ m2Start c)).2 ≤ b' := by omega
      rw [runClocked_halt_mono M2 k2 (withQ m2Start c) h2 b' hb']
      dsimp only
      exact Prod.ext rfl (by omega)
  | succ m ih =>
    intro c b k2 h1 h2 hb
    cases hs1 : step M1 c with
    | none =>
      have hr1fst : (runClocked M1 (m + 1) c).1 = c := by
        dsimp only [runClocked]
        rw [hs1]
      have hr1snd : (runClocked M1 (m + 1) c).2 = 0 := by
        dsimp only [runClocked]
        rw [hs1]
      rw [hr1fst] at h2 hb ⊢
      rw [hr1snd] at hb ⊢
      cases b with
      | zero => exfalso; omega
      | succ b' =>
        have hsr := step_seqMachine_liftL_none M1 M2 m2Start c hs1
        dsimp only [runClocked]
        rw [hsr]
        dsimp only
        rw [runClocked_seqMachine_liftR]
        have hb' : (runClocked M2 k2 (withQ m2Start c)).2 ≤ b' := by omega
        rw [runClocked_halt_mono M2 k2 (withQ m2Start c) h2 b' hb']
        dsimp only
        exact Prod.ext rfl (by omega)
    | some c' =>
      have hr1fst : (runClocked M1 (m + 1) c).1 = (runClocked M1 m c').1 := by
        dsimp only [runClocked]
        rw [hs1]
      have hr1snd : (runClocked M1 (m + 1) c).2 = (runClocked M1 m c').2 + 1 := by
        dsimp only [runClocked]
        rw [hs1]
      rw [hr1fst] at h1 h2 hb ⊢
      rw [hr1snd] at hb ⊢
      cases b with
      | zero => exfalso; omega
      | succ b' =>
        have hstep := step_seqMachine_liftL_some M1 M2 m2Start c c' hs1
        dsimp only [runClocked]
        rw [hstep]
        dsimp only
        have hb' : (runClocked M1 m c').2 + 1 +
            (runClocked M2 k2 (withQ m2Start (runClocked M1 m c').1)).2 ≤ b' := by omega
        rw [ih c' b' k2 h1 h2 hb']
        dsimp only
        exact Prod.ext rfl (by omega)

private theorem cfg_with_q_eq_init {q' q0 : Nat} {c : Cfg TmCell Nat} {w : List Bool}
    (h : c = initCfg q0 w) :
    withQ q' c = initCfg q' w := by
  rw [h]
  cases w <;> rfl

private theorem liftL_initCfg (q0 : Nat) (w : List Bool) :
    liftL (initCfg q0 w) = initCfg (2 * q0) w := by
  cases w <;> rfl

private theorem liftR_initCfg (q0 : Nat) (w : List Bool) :
    liftR (initCfg q0 w) = initCfg (2 * q0 + 1) w := by
  cases w <;> rfl

private def cleanRun (p : CleanTM0) (x : List Bool) : List Bool × Nat :=
  let res := runClocked p.mach (p.fuel x) (initCfg p.start x)
  (decodeCfg res.1, res.2)

private theorem cleanTM0_handoff (q p : CleanTM0) (x : List Bool) :
    withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1 =
      initCfg q.start (cleanRun p x).1 :=
  cfg_with_q_eq_init (p.clean x)

private theorem seqCleanTM0_run_eq (q p : CleanTM0) (x : List Bool) :
    runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x) =
      (liftR (runClocked q.mach (q.fuel (cleanRun p x).1) (initCfg q.start (cleanRun p x).1)).1,
        (runClocked p.mach (p.fuel x) (initCfg p.start x)).2 + 1 +
          (runClocked q.mach (q.fuel (cleanRun p x).1) (initCfg q.start (cleanRun p x).1)).2) := by
  have hc2 := cleanTM0_handoff q p x
  have hr1_le := runClocked_steps_le p.mach (p.fuel x) (initCfg p.start x)
  have hr2_le := runClocked_steps_le q.mach (q.fuel (cleanRun p x).1)
    (initCfg q.start (cleanRun p x).1)
  have hseq := runClocked_seqMachine_liftL p.mach q.mach q.start
    (p.fuel x) (initCfg p.start x)
    (p.fuel x + 1 + q.fuel (cleanRun p x).1) (q.fuel (cleanRun p x).1)
    (p.halted x)
    (by rw [hc2]; exact q.halted (cleanRun p x).1)
    (by rw [hc2]; omega)
  rw [liftL_initCfg] at hseq
  rw [hseq, hc2]

private theorem clean_liftR {c : Cfg TmCell Nat}
    (h : c = initCfg c.q (decodeCfg c)) :
    liftR c = initCfg (liftR c).q (decodeCfg (liftR c)) := by
  have hq : (liftR c).q = 2 * c.q + 1 := rfl
  have hd : decodeCfg (liftR c) = decodeCfg c := rfl
  rw [hq, hd]
  generalize decodeCfg c = w at h ⊢
  generalize c.q = q0 at h ⊢
  rw [h]
  exact liftR_initCfg q0 w

def seqCleanTM0 (q p : CleanTM0) : CleanTM0 where
  start := 2 * p.start
  mach := seqMachine p.mach q.mach q.start
  fuel := fun x => p.fuel x + 1 + q.fuel (cleanRun p x).1
  halted := fun x => by
    change step (seqMachine p.mach q.mach q.start)
      (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x)).1 = none
    rw [seqCleanTM0_run_eq q p x]
    dsimp only
    rw [step_seqMachine_liftR, q.halted (cleanRun p x).1]
  clean := fun x => by
    change (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x)).1 =
      initCfg (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (cleanRun p x).1)
        (initCfg (2 * p.start) x)).1.q
        (decodeCfg (runClocked (seqMachine p.mach q.mach q.start)
          (p.fuel x + 1 + q.fuel (cleanRun p x).1)
          (initCfg (2 * p.start) x)).1)
    rw [seqCleanTM0_run_eq q p x]
    dsimp only
    exact clean_liftR (q.clean (cleanRun p x).1)

theorem seqCleanTM0_out (q p : CleanTM0) (x : List Bool) :
    (cleanRun (seqCleanTM0 q p) x).1 = (cleanRun q (cleanRun p x).1).1 := by
  change decodeCfg (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (cleanRun p x).1)
      (initCfg (2 * p.start) x)).1 = (cleanRun q (cleanRun p x).1).1
  rw [seqCleanTM0_run_eq q p x]
  rfl

theorem seqCleanTM0_steps (q p : CleanTM0) (x : List Bool) :
    (cleanRun (seqCleanTM0 q p) x).2 =
      (cleanRun p x).2 + 1 + (cleanRun q (cleanRun p x).1).2 := by
  change (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (cleanRun p x).1)
      (initCfg (2 * p.start) x)).2 =
    (cleanRun p x).2 + 1 + (cleanRun q (cleanRun p x).1).2
  rw [seqCleanTM0_run_eq q p x]
  rfl

def cleanTm0CostModel : CostModel where
  Prog := CleanTM0
  run := cleanRun
  comp := seqCleanTM0
  κ := 1
  comp_out := seqCleanTM0_out
  comp_cost := fun q p x => by
    rw [seqCleanTM0_steps q p x]
    omega
  size_law := fun p x => runClocked_size_law p.mach p.start (p.fuel x) x

def idCleanTM0 : CleanTM0 where
  start := 0
  mach := fun _ _ => none
  fuel := fun _ => 0
  halted := fun _ => rfl
  clean := fun x => by
    have hq : (initCfg 0 x).q = 0 := by cases x <;> rfl
    dsimp only [runClocked]
    rw [hq, decodeCfg_initCfg]

def flipHeadCleanTM0 : CleanTM0 where
  start := 0
  mach := fun q hd =>
    if q == 0 then
      match hd with
      | some b => some (1, .write (some (!b)))
      | none => none
    else none
  fuel := fun _ => 1
  halted := fun x => by
    cases x with
    | nil => rfl
    | cons b bs => rfl
  clean := fun x => by
    cases x with
    | nil => rfl
    | cons b bs =>
      have hs : step (fun q hd => if q == 0 then match hd with
            | some b => some (1, .write (some (!b)))
            | none => none else none) (initCfg 0 (b :: bs)) =
          some (initCfg 1 ((!b) :: bs)) := by
        cases bs <;> rfl
      dsimp only [runClocked]
      rw [hs]
      dsimp only
      have hq : (initCfg 1 ((!b) :: bs)).q = 1 := rfl
      rw [hq, decodeCfg_initCfg]

def allTrue : List Bool → Prop
  | [] => True
  | b :: bs => b = true ∧ allTrue bs

private def allTrueBool : List Bool → Bool
  | [] => true
  | b :: bs => b && allTrueBool bs

private theorem allTrueBool_eq_true_iff (w : List Bool) : allTrueBool w = true ↔ allTrue w := by
  induction w with
  | nil => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | cons b bs ih =>
    simp only [allTrueBool, Bool.and_eq_true, allTrue]
    exact ⟨fun ⟨hb, hrest⟩ => ⟨hb, ih.mp hrest⟩, fun ⟨hb, hrest⟩ => ⟨hb, ih.mpr hrest⟩⟩

theorem fnModel_allTrue_const_budget :
    ∃ e : fnModel.Prog,
      Decides fnModel e allTrue ∧
        ∀ x : List Bool, fnModel.steps e x = 1 := by
  refine ⟨fun x => [allTrueBool x], ?_, fun _ => rfl⟩
  intro x
  show allTrue x ↔ [allTrueBool x] = [true]
  rw [← allTrueBool_eq_true_iff x]
  constructor
  · intro h; rw [h]
  · intro h; exact (List.cons.inj h).1

private def CfgPrefixAgree {Λ : Type} (k : Nat) (c1 c2 : Cfg TmCell Λ) : Prop :=
  c1.q = c2.q ∧ c1.head = c2.head ∧ c1.left = c2.left ∧ c1.right.take k = c2.right.take k

private theorem list_take_pred {α : Type _} :
    ∀ (n : Nat) (xs ys : List α), xs.take (n + 1) = ys.take (n + 1) → xs.take n = ys.take n
  | 0, _, _, _ => rfl
  | _ + 1, [], [], _ => rfl
  | _ + 1, [], _ :: _, h => by dsimp only [List.take] at h; cases h
  | _ + 1, _ :: _, [], h => by dsimp only [List.take] at h; cases h
  | k + 1, a :: as, b :: bs, h => by
    dsimp only [List.take] at h ⊢
    injection h with hab htail
    rw [hab, list_take_pred k as bs htail]

private theorem cfgPrefixAgree_mono_add {Λ : Type} (k m : Nat) (c1 c2 : Cfg TmCell Λ)
    (h : CfgPrefixAgree (k + m) c1 c2) : CfgPrefixAgree m c1 c2 := by
  induction k generalizing m with
  | zero =>
    rw [Nat.zero_add] at h
    exact h
  | succ k' ih =>
    apply ih m
    rcases h with ⟨hq, hhd, hlft, hrgt⟩
    refine ⟨hq, hhd, hlft, list_take_pred (k' + m) c1.right c2.right ?_⟩
    have hkm : k' + 1 + m = (k' + m) + 1 := by omega
    rw [← hkm]
    exact hrgt

private theorem list_take_append_left {α : Type _} (xs ys : List α) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, List.length_cons, List.take, ih]

private theorem encodeRight_append (xs ys : List Bool) :
    encodeRight (xs ++ ys) = encodeRight xs ++ encodeRight ys := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, encodeRight, ih]

private theorem encodeRight_length (w : List Bool) : (encodeRight w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp only [encodeRight, List.length_cons, ih]

private theorem step_prefix_agree (M : Machine TmCell Nat) (n : Nat)
    (c1 c2 c1' : Cfg TmCell Nat)
    (hag : CfgPrefixAgree (n + 1) c1 c2)
    (hs1 : step M c1 = some c1') :
    ∃ c2', step M c2 = some c2' ∧ CfgPrefixAgree n c1' c2' := by
  rcases hag with ⟨hq, hhd, hlft, hrgt⟩
  dsimp only [step] at hs1 ⊢
  cases hM : M c1.q c1.head with
  | none => rw [hM] at hs1; cases hs1
  | some trans =>
    rw [hM] at hs1
    rw [← hq, ← hhd, hM]
    rcases trans with ⟨q', stmt⟩
    cases stmt with
    | write cell =>
      dsimp only at hs1 ⊢
      cases hs1
      refine ⟨{ q := q', head := cell, left := c2.left, right := c2.right }, rfl,
        rfl, rfl, hlft, list_take_pred n c1.right c2.right hrgt⟩
    | moveLeft =>
      cases hl1 : c1.left with
      | nil =>
        have hl2 : c2.left = [] := by rw [← hlft, hl1]
        rw [hl1] at hs1
        rw [hl2]
        dsimp only at hs1 ⊢
        cases hs1
        refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
        cases n with
        | zero => rfl
        | succ m =>
          dsimp only [List.take]
          rw [hhd]
          congr 1
          exact list_take_pred m c1.right c2.right
            (list_take_pred (m + 1) c1.right c2.right hrgt)
      | cons l ls =>
        have hl2 : c2.left = l :: ls := by rw [← hlft, hl1]
        rw [hl1] at hs1
        rw [hl2]
        dsimp only at hs1 ⊢
        cases hs1
        refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
        cases n with
        | zero => rfl
        | succ m =>
          dsimp only [List.take]
          rw [hhd]
          congr 1
          exact list_take_pred m c1.right c2.right
            (list_take_pred (m + 1) c1.right c2.right hrgt)
    | moveRight =>
      cases hr1 : c1.right with
      | nil =>
        rw [hr1] at hrgt
        have hr2nil : c2.right = [] := by
          cases hc2 : c2.right with
          | nil => rfl
          | cons _ _ =>
            rw [hc2] at hrgt
            dsimp only [List.take] at hrgt
            cases hrgt
        rw [hr1] at hs1
        rw [hr2nil]
        dsimp only at hs1 ⊢
        cases hs1
        refine ⟨_, rfl, rfl, rfl, ?_, rfl⟩
        rw [hhd, hlft]
      | cons r rs =>
        rw [hr1] at hrgt
        cases hr2 : c2.right with
        | nil =>
          rw [hr2] at hrgt
          dsimp only [List.take] at hrgt
          cases hrgt
        | cons r2 rs2 =>
          rw [hr2] at hrgt
          dsimp only [List.take] at hrgt
          injection hrgt with hr_eq hrs_eq
          rw [hr1] at hs1
          dsimp only at hs1 ⊢
          cases hs1
          refine ⟨_, rfl, rfl, hr_eq, ?_, hrs_eq⟩
          rw [hhd, hlft]

private theorem runClocked_prefix_agree_none (M : Machine TmCell Nat)
    (k m f1 f2 : Nat) (c1 c2 : Cfg TmCell Nat)
    (hs1 : step M c1 = none)
    (hag : CfgPrefixAgree (k + m) c1 c2) :
    CfgPrefixAgree m (runClocked M f1 c1).1 (runClocked M f2 c2).1 := by
  have hs2 : step M c2 = none := by
    rcases hag with ⟨hq, hhd, _, _⟩
    have hm1 : M c1.q c1.head = none := (step_eq_none_iff M c1).mp hs1
    exact (step_eq_none_iff M c2).mpr (by rw [← hq, ← hhd]; exact hm1)
  have r1eq : (runClocked M f1 c1).1 = c1 := by
    cases f1 with
    | zero => rfl
    | succ _ =>
      dsimp only [runClocked]
      rw [hs1]
  have r2eq : (runClocked M f2 c2).1 = c2 := by
    cases f2 with
    | zero => rfl
    | succ _ =>
      dsimp only [runClocked]
      rw [hs2]
  rw [r1eq, r2eq]
  exact cfgPrefixAgree_mono_add k m c1 c2 hag

private theorem runClocked_prefix_agree (M : Machine TmCell Nat) (k : Nat) :
    ∀ (m f1 f2 : Nat) (c1 c2 : Cfg TmCell Nat),
      CfgPrefixAgree (k + m) c1 c2 →
      step M (runClocked M f1 c1).1 = none →
      step M (runClocked M f2 c2).1 = none →
      (runClocked M f1 c1).2 ≤ k →
      CfgPrefixAgree m (runClocked M f1 c1).1 (runClocked M f2 c2).1 := by
  induction k with
  | zero =>
    intro m f1 f2 c1 c2 hag hhalt1 hhalt2 hle
    cases hs1 : step M c1 with
    | none => exact runClocked_prefix_agree_none M 0 m f1 f2 c1 c2 hs1 hag
    | some c1' =>
      cases f1 with
      | zero =>
        dsimp only [runClocked] at hhalt1
        rw [hhalt1] at hs1
        cases hs1
      | succ _ =>
        dsimp only [runClocked] at hle
        rw [hs1] at hle
        dsimp only at hle
        exact False.elim (Nat.not_succ_le_zero _ hle)
  | succ k' ih =>
    intro m f1 f2 c1 c2 hag hhalt1 hhalt2 hle
    cases hs1 : step M c1 with
    | none => exact runClocked_prefix_agree_none M (k' + 1) m f1 f2 c1 c2 hs1 hag
    | some c1' =>
      cases f1 with
      | zero =>
        dsimp only [runClocked] at hhalt1
        rw [hhalt1] at hs1
        cases hs1
      | succ f1' =>
        have hkm : k' + 1 + m = (k' + m) + 1 := by omega
        rw [hkm] at hag
        obtain ⟨c2', hs2, hag'⟩ := step_prefix_agree M (k' + m) c1 c2 c1' hag hs1
        cases f2 with
        | zero =>
          dsimp only [runClocked] at hhalt2
          rw [hhalt2] at hs2
          cases hs2
        | succ f2' =>
          have hr1' : runClocked M (f1' + 1) c1 =
              ((runClocked M f1' c1').1, (runClocked M f1' c1').2 + 1) := by
            dsimp only [runClocked]
            rw [hs1]
          have hr2' : runClocked M (f2' + 1) c2 =
              ((runClocked M f2' c2').1, (runClocked M f2' c2').2 + 1) := by
            dsimp only [runClocked]
            rw [hs2]
          rw [hr1'] at hhalt1 hle ⊢
          rw [hr2'] at hhalt2 ⊢
          dsimp only at hhalt1 hhalt2 hle ⊢
          exact ih m f1' f2' c1' c2' hag' hhalt1 hhalt2 (by omega)

private theorem allTrue_replicate (n : Nat) : allTrue (List.replicate n true) := by
  induction n with
  | zero => exact trivial
  | succ k ih => exact ⟨rfl, ih⟩

private theorem not_allTrue_append_false :
    ∀ xs : List Bool, ¬ allTrue (xs ++ [false])
  | [], h => by cases h.1
  | _ :: xs, h => not_allTrue_append_false xs h.2

theorem tm0_no_const_budget_decides_allTrue :
    ¬ ∃ (p : cleanTm0CostModel.Prog) (C : Nat),
      Decides cleanTm0CostModel p allTrue ∧
        ∀ x : List Bool, cleanTm0CostModel.steps p x ≤ C := by
  rintro ⟨p, C, hdec, hbound⟩
  let x1 : List Bool := List.replicate (C + 2) true
  let x2 : List Bool := List.replicate (C + 2) true ++ [false]
  have hx1_true : allTrue x1 := allTrue_replicate (C + 2)
  have hx2_false : ¬ allTrue x2 := not_allTrue_append_false (List.replicate (C + 2) true)
  have hout1 : cleanTm0CostModel.out p x1 = [true] := (hdec x1).mp hx1_true
  have hout2_ne : cleanTm0CostModel.out p x2 ≠ [true] := fun h => hx2_false ((hdec x2).mpr h)
  let c1 := initCfg p.start x1
  let c2 := initCfg p.start x2
  have hx1_eq : x1 = true :: List.replicate (C + 1) true := rfl
  have hx2_eq : x2 = true :: (List.replicate (C + 1) true ++ [false]) := rfl
  have hag_init : CfgPrefixAgree (C + 1) c1 c2 := by
    dsimp only [c1, c2]
    rw [hx1_eq, hx2_eq]
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp only [initCfg]
    rw [encodeRight_append]
    have hlen : (encodeRight (List.replicate (C + 1) true)).length = C + 1 := by
      rw [encodeRight_length, List.length_replicate]
    have ht1 : (encodeRight (List.replicate (C + 1) true)).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := @List.take_length TmCell (encodeRight (List.replicate (C + 1) true))
      rw [hlen] at ht
      exact ht
    have ht2 : (encodeRight (List.replicate (C + 1) true) ++ encodeRight [false]).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := list_take_append_left (encodeRight (List.replicate (C + 1) true)) (encodeRight [false])
      rw [hlen] at ht
      exact ht
    exact ht1.trans ht2.symm
  let fin1 := (runClocked p.mach (p.fuel x1) c1).1
  let fin2 := (runClocked p.mach (p.fuel x2) c2).1
  have hag_fin : CfgPrefixAgree 1 fin1 fin2 :=
    runClocked_prefix_agree p.mach C 1 (p.fuel x1) (p.fuel x2) c1 c2
      hag_init (p.halted x1) (p.halted x2) (hbound x1)
  have hhd : fin1.head = fin2.head := hag_fin.2.1
  have hrgt : fin1.right.take 1 = fin2.right.take 1 := hag_fin.2.2.2
  have hclean1 : fin1 = initCfg fin1.q [true] := by
    have hc1 := p.clean x1
    change fin1 = initCfg fin1.q (decodeCfg fin1) at hc1
    have hdec1 : decodeCfg fin1 = [true] := hout1
    rw [hdec1] at hc1
    exact hc1
  have hhd1 : fin1.head = some true := by rw [hclean1]; rfl
  have hr1 : fin1.right = [] := by rw [hclean1]; rfl
  have hhd2 : fin2.head = some true := by rw [← hhd]; exact hhd1
  have hr2nil : fin2.right = [] := by
    rw [hr1] at hrgt
    cases hr2eq : fin2.right with
    | nil => rfl
    | cons cell rest =>
      rw [hr2eq] at hrgt
      dsimp only [List.take] at hrgt
      cases hrgt
  have hdec2 : decodeCfg fin2 = [true] := by
    dsimp only [decodeCfg]
    rw [hhd2, hr2nil]
    rfl
  exact hout2_ne hdec2

end CleanTM0CostModel

/-! ### Part 10: `BlankCleanTM0`, Linear-Scan `allTrue` Decider, and `CostModel` Polynomial Simulations (`OWE-54` / `OWE-62`) -/

section BlankCleanTM0Simulation

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.PolyTimeClasses

def tapeCells {Λ : Type} (c : Cfg TmCell Λ) : Nat :=
  c.left.length + c.right.length

theorem step_tapeCells_mono {Λ : Type} (M : Machine TmCell Λ) (c c' : Cfg TmCell Λ)
    (hs : step M c = some c') :
    tapeCells c ≤ tapeCells c' := by
  dsimp only [step] at hs
  cases hM : M c.q c.head with
  | none => rw [hM] at hs; cases hs
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    rw [hM] at hs
    cases stmt with
    | write _ =>
      dsimp only at hs
      cases hs
      exact Nat.le_refl _
    | moveLeft =>
      cases hl : c.left with
      | nil =>
        rw [hl] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hl]
        simp only [List.tail_nil, List.length_nil, List.length_cons]
        omega
      | cons l ls =>
        rw [hl] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hl]
        simp only [List.tail_cons, List.length_cons]
        omega
    | moveRight =>
      cases hr : c.right with
      | nil =>
        rw [hr] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hr]
        simp only [List.tail_nil, List.length_nil, List.length_cons]
        omega
      | cons r rs =>
        rw [hr] at hs
        dsimp only at hs
        cases hs
        dsimp only [tapeCells]
        rw [hr]
        simp only [List.tail_cons, List.length_cons]
        omega

theorem runClocked_tapeCells_mono {Λ : Type} (M : Machine TmCell Λ) :
    ∀ (k : Nat) (c : Cfg TmCell Λ), tapeCells c ≤ tapeCells (runClocked M k c).1
  | 0, _ => Nat.le_refl _
  | k + 1, c => by
    cases hs : step M c with
    | none =>
      have hr : (runClocked M (k + 1) c).1 = c := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      exact Nat.le_refl _
    | some c' =>
      have hr : (runClocked M (k + 1) c).1 = (runClocked M k c').1 := by
        dsimp only [runClocked]
        rw [hs]
      rw [hr]
      exact Nat.le_trans (step_tapeCells_mono M c c' hs) (runClocked_tapeCells_mono M k c')

theorem cleanTM0_cannot_decide_allTrue :
    ¬ ∃ p : CleanTM0, Decides cleanTm0CostModel p allTrue := by
  rintro ⟨p, hdec⟩
  have hx : allTrue [true, true] := ⟨rfl, rfl, trivial⟩
  have hout : cleanTm0CostModel.out p [true, true] = [true] := (hdec [true, true]).mp hx
  let fin := (runClocked p.mach (p.fuel [true, true]) (initCfg p.start [true, true])).1
  have hclean : fin = initCfg fin.q [true] := by
    have hc := p.clean [true, true]
    change fin = initCfg fin.q (decodeCfg fin) at hc
    have hd : decodeCfg fin = [true] := hout
    rw [hd] at hc
    exact hc
  have hmono : tapeCells (initCfg p.start [true, true]) ≤ tapeCells fin :=
    runClocked_tapeCells_mono p.mach (p.fuel [true, true]) (initCfg p.start [true, true])
  rw [hclean] at hmono
  have h0 : tapeCells (initCfg p.start [true, true]) = 1 := rfl
  have h1 : tapeCells (initCfg fin.q [true]) = 0 := rfl
  omega

private theorem readBits_append_replicate_none (cs : List TmCell) (n : Nat) :
    readBits (cs ++ List.replicate n (none : TmCell)) = readBits cs := by
  induction cs with
  | nil =>
    dsimp only [List.nil_append]
    cases n with
    | zero => rfl
    | succ _ => rfl
  | cons cell rest ih =>
    cases cell with
    | none => rfl
    | some b =>
      dsimp only [List.cons_append, readBits]
      rw [ih]

private theorem readBits_blankEq {r1 r2 : List TmCell} (h : BlankEq r1 r2) :
    readBits r1 = readBits r2 := by
  obtain ⟨n, m, heq⟩ := h
  have hdef : (default : TmCell) = none := rfl
  rw [hdef] at heq
  have h1 := readBits_append_replicate_none r1 n
  have h2 := readBits_append_replicate_none r2 m
  rw [← h1, heq, h2]

theorem decodeCfg_congr {Λ : Type} {c d : Cfg TmCell Λ} (h : CfgEq c d) :
    decodeCfg c = decodeCfg d := by
  rcases h with ⟨_, hhd, _, hrgt⟩
  dsimp only [decodeCfg]
  rw [hhd]
  cases d.head with
  | none => rfl
  | some b => exact congrArg (b :: ·) (readBits_blankEq hrgt)

theorem runClocked_congr {Γ Λ : Type} [Inhabited Γ] (M : Machine Γ Λ) :
    ∀ (k : Nat) {c d : Cfg Γ Λ}, CfgEq c d →
      CfgEq (runClocked M k c).1 (runClocked M k d).1 ∧
        (runClocked M k c).2 = (runClocked M k d).2
  | 0, _, _, h => ⟨h, rfl⟩
  | k + 1, c, d, h => by
    cases hs : step M c with
    | none =>
      have hsd : step M d = none := step_congr_none h hs
      have hrc : runClocked M (k + 1) c = (c, 0) := by
        dsimp only [runClocked]; rw [hs]
      have hrd : runClocked M (k + 1) d = (d, 0) := by
        dsimp only [runClocked]; rw [hsd]
      rw [hrc, hrd]
      exact ⟨h, rfl⟩
    | some c' =>
      obtain ⟨d', hsd, hcd'⟩ := step_congr h hs
      have hrc : runClocked M (k + 1) c =
          ((runClocked M k c').1, (runClocked M k c').2 + 1) := by
        dsimp only [runClocked]; rw [hs]
      have hrd : runClocked M (k + 1) d =
          ((runClocked M k d').1, (runClocked M k d').2 + 1) := by
        dsimp only [runClocked]; rw [hsd]
      rw [hrc, hrd]
      obtain ⟨ih1, ih2⟩ := runClocked_congr M k hcd'
      exact ⟨ih1, congrArg (· + 1) ih2⟩

structure BlankCleanTM0 where
  start : Nat
  mach : Machine TmCell Nat
  fuel : List Bool → Nat
  halted : ∀ x : List Bool,
    step mach (runClocked mach (fuel x) (initCfg start x)).1 = none
  clean : ∀ x : List Bool,
    let c := (runClocked mach (fuel x) (initCfg start x)).1
    CfgEq c (initCfg c.q (decodeCfg c))

def CleanTM0.toBlankClean (p : CleanTM0) : BlankCleanTM0 where
  start := p.start
  mach := p.mach
  fuel := p.fuel
  halted := p.halted
  clean := fun x => by
    dsimp only
    rw [← p.clean x]
    exact CfgEq.rfl_of _

def blankCleanRun (p : BlankCleanTM0) (x : List Bool) : List Bool × Nat :=
  let res := runClocked p.mach (p.fuel x) (initCfg p.start x)
  (decodeCfg res.1, res.2)

private theorem withQ_cfgEq {Γ Λ : Type} [Inhabited Γ] (q' : Λ) {c d : Cfg Γ Λ}
    (h : CfgEq c d) :
    CfgEq (withQ q' c) (withQ q' d) :=
  ⟨rfl, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem cfg_with_q_cfgEq_init {q' q0 : Nat} {c : Cfg TmCell Nat} {w : List Bool}
    (h : CfgEq c (initCfg q0 w)) :
    CfgEq (withQ q' c) (initCfg q' w) := by
  have h1 := withQ_cfgEq q' h
  have h2 : withQ q' (initCfg q0 w) = initCfg q' w := by cases w <;> rfl
  rw [h2] at h1
  exact h1

private theorem liftR_cfgEq {c d : Cfg TmCell Nat} (h : CfgEq c d) :
    CfgEq (liftR c) (liftR d) :=
  ⟨congrArg (fun q => 2 * q + 1) h.1, h.2.1, h.2.2.1, h.2.2.2⟩

private theorem blankCleanTM0_handoff (q p : BlankCleanTM0) (x : List Bool) :
    CfgEq (withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1)
      (initCfg q.start (blankCleanRun p x).1) :=
  cfg_with_q_cfgEq_init (p.clean x)

private theorem seqBlankCleanTM0_run_eq (q p : BlankCleanTM0) (x : List Bool) :
    let mid := withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1
    let fuelQ := q.fuel (blankCleanRun p x).1
    runClocked (seqMachine p.mach q.mach q.start) (p.fuel x + 1 + fuelQ)
        (initCfg (2 * p.start) x) =
      (liftR (runClocked q.mach fuelQ mid).1,
        (runClocked p.mach (p.fuel x) (initCfg p.start x)).2 + 1 +
          (runClocked q.mach fuelQ mid).2) := by
  intro mid fuelQ
  have hmid : CfgEq mid (initCfg q.start (blankCleanRun p x).1) :=
    blankCleanTM0_handoff q p x
  have hrc := runClocked_congr q.mach fuelQ hmid
  have hhaltQ : step q.mach (runClocked q.mach fuelQ mid).1 = none :=
    step_congr_none (CfgEq.symm_of hrc.1) (q.halted (blankCleanRun p x).1)
  have hsteps := runClocked_steps_le q.mach fuelQ (initCfg q.start (blankCleanRun p x).1)
  have hr1 := runClocked_steps_le p.mach (p.fuel x) (initCfg p.start x)
  have hseq := runClocked_seqMachine_liftL p.mach q.mach q.start
    (p.fuel x) (initCfg p.start x) (p.fuel x + 1 + fuelQ) fuelQ
    (p.halted x) hhaltQ (by change _ + 1 + (runClocked q.mach fuelQ mid).2 ≤ _; rw [hrc.2]; omega)
  rw [liftL_initCfg] at hseq
  exact hseq

private theorem clean_liftR_cfgEq {c : Cfg TmCell Nat}
    (h : CfgEq c (initCfg c.q (decodeCfg c))) :
    CfgEq (liftR c) (initCfg (liftR c).q (decodeCfg (liftR c))) := by
  have hlr := liftR_cfgEq h
  have hlri : liftR (initCfg c.q (decodeCfg c)) = initCfg (liftR c).q (decodeCfg (liftR c)) :=
    liftR_initCfg c.q (decodeCfg c)
  rw [hlri] at hlr
  exact hlr

def seqBlankCleanTM0 (q p : BlankCleanTM0) : BlankCleanTM0 where
  start := 2 * p.start
  mach := seqMachine p.mach q.mach q.start
  fuel := fun x => p.fuel x + 1 + q.fuel (blankCleanRun p x).1
  halted := fun x => by
    change step (seqMachine p.mach q.mach q.start)
      (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
        (initCfg (2 * p.start) x)).1 = none
    rw [seqBlankCleanTM0_run_eq q p x]
    dsimp only
    rw [step_seqMachine_liftR]
    have hmid := blankCleanTM0_handoff q p x
    have hrc := runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid
    have hhalt := step_congr_none (CfgEq.symm_of hrc.1) (q.halted (blankCleanRun p x).1)
    rw [hhalt]
  clean := fun x => by
    change let c := (runClocked (seqMachine p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
        (initCfg (2 * p.start) x)).1
      CfgEq c (initCfg c.q (decodeCfg c))
    rw [seqBlankCleanTM0_run_eq q p x]
    dsimp only
    apply clean_liftR_cfgEq
    have hmid := blankCleanTM0_handoff q p x
    have hrc := runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid
    have hdec := decodeCfg_congr hrc.1
    have hqclean := q.clean (blankCleanRun p x).1
    dsimp only at hqclean
    have hqeq :
        (runClocked q.mach (q.fuel (blankCleanRun p x).1)
          (withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1)).1.q =
        (runClocked q.mach (q.fuel (blankCleanRun p x).1)
          (initCfg q.start (blankCleanRun p x).1)).1.q := hrc.1.1
    have hfin := CfgEq.trans_of hrc.1 hqclean
    rw [← hqeq, ← hdec] at hfin
    exact hfin

theorem seqBlankCleanTM0_out (q p : BlankCleanTM0) (x : List Bool) :
    (blankCleanRun (seqBlankCleanTM0 q p) x).1 =
      (blankCleanRun q (blankCleanRun p x).1).1 := by
  change decodeCfg (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
      (initCfg (2 * p.start) x)).1 = (blankCleanRun q (blankCleanRun p x).1).1
  rw [seqBlankCleanTM0_run_eq q p x]
  dsimp only
  have hdecR : ∀ c : Cfg TmCell Nat, decodeCfg (liftR c) = decodeCfg c := fun _ => rfl
  rw [hdecR]
  have hmid := blankCleanTM0_handoff q p x
  exact decodeCfg_congr (runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid).1

theorem seqBlankCleanTM0_steps (q p : BlankCleanTM0) (x : List Bool) :
    (blankCleanRun (seqBlankCleanTM0 q p) x).2 =
      (blankCleanRun p x).2 + 1 + (blankCleanRun q (blankCleanRun p x).1).2 := by
  change (runClocked (seqMachine p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (blankCleanRun p x).1)
      (initCfg (2 * p.start) x)).2 =
    (blankCleanRun p x).2 + 1 + (blankCleanRun q (blankCleanRun p x).1).2
  rw [seqBlankCleanTM0_run_eq q p x]
  dsimp only
  have hmid := blankCleanTM0_handoff q p x
  have hsteps := (runClocked_congr q.mach (q.fuel (blankCleanRun p x).1) hmid).2
  change _ + 1 + (runClocked q.mach (q.fuel (blankCleanRun p x).1)
      (withQ q.start (runClocked p.mach (p.fuel x) (initCfg p.start x)).1)).2 = _
  rw [hsteps]
  rfl

def blankCleanTm0CostModel : CostModel where
  Prog := BlankCleanTM0
  run := blankCleanRun
  comp := seqBlankCleanTM0
  κ := 1
  comp_out := seqBlankCleanTM0_out
  comp_cost := fun q p x => by
    rw [seqBlankCleanTM0_steps q p x]
    omega
  size_law := fun p x => runClocked_size_law p.mach p.start (p.fuel x) x

theorem blankCleanTm0_no_const_budget_decides_allTrue :
    ¬ ∃ (p : blankCleanTm0CostModel.Prog) (C : Nat),
      Decides blankCleanTm0CostModel p allTrue ∧
        ∀ x : List Bool, blankCleanTm0CostModel.steps p x ≤ C := by
  rintro ⟨p, C, hdec, hbound⟩
  let x1 : List Bool := List.replicate (C + 2) true
  let x2 : List Bool := List.replicate (C + 2) true ++ [false]
  have hx1_true : allTrue x1 := allTrue_replicate (C + 2)
  have hx2_false : ¬ allTrue x2 := not_allTrue_append_false (List.replicate (C + 2) true)
  have hout1 : blankCleanTm0CostModel.out p x1 = [true] := (hdec x1).mp hx1_true
  have hout2_ne : blankCleanTm0CostModel.out p x2 ≠ [true] := fun h => hx2_false ((hdec x2).mpr h)
  let c1 := initCfg p.start x1
  let c2 := initCfg p.start x2
  have hx1_eq : x1 = true :: List.replicate (C + 1) true := rfl
  have hx2_eq : x2 = true :: (List.replicate (C + 1) true ++ [false]) := rfl
  have hag_init : CfgPrefixAgree (C + 1) c1 c2 := by
    dsimp only [c1, c2]
    rw [hx1_eq, hx2_eq]
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp only [initCfg]
    rw [encodeRight_append]
    have hlen : (encodeRight (List.replicate (C + 1) true)).length = C + 1 := by
      rw [encodeRight_length, List.length_replicate]
    have ht1 : (encodeRight (List.replicate (C + 1) true)).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := @List.take_length TmCell (encodeRight (List.replicate (C + 1) true))
      rw [hlen] at ht
      exact ht
    have ht2 : (encodeRight (List.replicate (C + 1) true) ++ encodeRight [false]).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := list_take_append_left (encodeRight (List.replicate (C + 1) true)) (encodeRight [false])
      rw [hlen] at ht
      exact ht
    exact ht1.trans ht2.symm
  let fin1 := (runClocked p.mach (p.fuel x1) c1).1
  let fin2 := (runClocked p.mach (p.fuel x2) c2).1
  have hag_fin : CfgPrefixAgree 1 fin1 fin2 :=
    runClocked_prefix_agree p.mach C 1 (p.fuel x1) (p.fuel x2) c1 c2
      hag_init (p.halted x1) (p.halted x2) (hbound x1)
  have hhd : fin1.head = fin2.head := hag_fin.2.1
  have hrgt : fin1.right.take 1 = fin2.right.take 1 := hag_fin.2.2.2
  have hclean1 : CfgEq fin1 (initCfg fin1.q [true]) := by
    have hc1 := p.clean x1
    change CfgEq fin1 (initCfg fin1.q (decodeCfg fin1)) at hc1
    have hdec1 : decodeCfg fin1 = [true] := hout1
    rw [hdec1] at hc1
    exact hc1
  have hhd1 : fin1.head = some true := hclean1.2.1
  have hbr1 : BlankEq fin1.right [] := hclean1.2.2.2
  have hhdR1 : fin1.right.headD (default : TmCell) = none := by
    have hdt := hbr1.headD_tail.1
    exact hdt
  have hhd2 : fin2.head = some true := by rw [← hhd]; exact hhd1
  have hread2 : readBits fin2.right = [] := by
    cases hr2eq : fin2.right with
    | nil => rfl
    | cons c2 rest2 =>
      rw [hr2eq] at hrgt
      dsimp only [List.take] at hrgt
      cases hr1eq : fin1.right with
      | nil =>
        rw [hr1eq] at hrgt
        dsimp only [List.take] at hrgt
        cases hrgt
      | cons c1 rest1 =>
        rw [hr1eq] at hrgt hhdR1
        dsimp only [List.take] at hrgt
        have hc1none : c1 = none := hhdR1
        rw [hc1none] at hrgt
        injection hrgt with hc2
        rw [← hc2]
        rfl
  have hdec2 : decodeCfg fin2 = [true] := by
    dsimp only [decodeCfg]
    rw [hhd2, hread2]
  exact hout2_ne hdec2

def allTrueMach : Machine TmCell Nat := fun q hd =>
  match q, hd with
  | 0, none => some (9, .write (some true))
  | 0, some true => some (1, .write none)
  | 0, some false => some (3, .write none)
  | 1, _ => some (2, .moveRight)
  | 2, some true => some (1, .write (some true))
  | 2, some false => some (3, .write (some true))
  | 2, none => some (5, .moveLeft)
  | 3, _ => some (4, .moveRight)
  | 4, some _ => some (3, .write (some true))
  | 4, none => some (6, .moveLeft)
  | 5, some _ => some (7, .write none)
  | 5, none => some (9, .write (some true))
  | 7, _ => some (5, .moveLeft)
  | 6, some _ => some (8, .write none)
  | 6, none => some (9, .write (some false))
  | 8, _ => some (6, .moveLeft)
  | _, _ => none

private def crumbHead : Nat → TmCell
  | 0 => none
  | _ + 1 => some true

private def crumbLeft : Nat → List TmCell
  | 0 => []
  | k + 1 => List.replicate k (some true) ++ [none]

private theorem crumbHead_cons_crumbLeft (k : Nat) :
    crumbHead k :: crumbLeft k = crumbLeft (k + 1) := by
  cases k <;> rfl

private def scanSt (acc : Bool) : Nat :=
  if acc then 1 else 3

private def rewSt (acc : Bool) : Nat :=
  if acc then 5 else 6

private theorem allTrueMach_rewind :
    ∀ (k r : Nat) (acc : Bool) (fuel : Nat), 2 * k + 1 ≤ fuel →
      runClocked allTrueMach fuel
        { q := rewSt acc, head := crumbHead k, left := crumbLeft k,
          right := List.replicate r none } =
        ({ q := 9, head := some acc, left := [], right := List.replicate (r + k) none },
          2 * k + 1)
  | 0, r, acc, fuel, hfuel => by
    cases fuel with
    | zero => exfalso; omega
    | succ fuel' =>
      cases acc with
      | false =>
        have hs1 : step allTrueMach
            { q := rewSt false, head := crumbHead 0, left := crumbLeft 0,
              right := List.replicate r none } =
            some
              { q := 9, head := some false, left := [],
                right := List.replicate r none } := rfl
        have hhalt : step allTrueMach
            { q := 9, head := some false, left := [],
              right := List.replicate r none } = none := rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only
        have hr0 : runClocked allTrueMach fuel'
            { q := 9, head := some false, left := [], right := List.replicate r none } =
            ({ q := 9, head := some false, left := [], right := List.replicate r none }, 0) := by
          cases fuel' with
          | zero => rfl
          | succ _ => dsimp only [runClocked]; rw [hhalt]
        rw [hr0]
        rfl
      | true =>
        have hs1 : step allTrueMach
            { q := rewSt true, head := crumbHead 0, left := crumbLeft 0,
              right := List.replicate r none } =
            some
              { q := 9, head := some true, left := [],
                right := List.replicate r none } := rfl
        have hhalt : step allTrueMach
            { q := 9, head := some true, left := [],
              right := List.replicate r none } = none := rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only
        have hr0 : runClocked allTrueMach fuel'
            { q := 9, head := some true, left := [], right := List.replicate r none } =
            ({ q := 9, head := some true, left := [], right := List.replicate r none }, 0) := by
          cases fuel' with
          | zero => rfl
          | succ _ => dsimp only [runClocked]; rw [hhalt]
        rw [hr0]
        rfl
  | k + 1, r, acc, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; omega
    · exfalso; omega
    · have hlcons : crumbLeft (k + 1) = crumbHead k :: crumbLeft k :=
        (crumbHead_cons_crumbLeft k).symm
      have hrsucc : (none : TmCell) :: List.replicate r none = List.replicate (r + 1) none :=
        (List.replicate_succ).symm
      cases acc with
      | false =>
        have hs1 : step allTrueMach
            (Cfg.mk (rewSt false) (crumbHead (k + 1)) (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk 8 none (crumbLeft (k + 1))
                (List.replicate r none)) := rfl
        have hs2 : step allTrueMach
            (Cfg.mk 8 none (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk (rewSt false) (crumbHead k) (crumbLeft k)
                (List.replicate (r + 1) none)) := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons]
          change some (Cfg.mk (rewSt false) (crumbHead k) (crumbLeft k)
              ((none : TmCell) :: List.replicate r none)) =
            some (Cfg.mk (rewSt false) (crumbHead k) (crumbLeft k)
              (List.replicate (r + 1) none))
          rw [hrsucc]
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have ih := allTrueMach_rewind k (r + 1) false fuel' (by omega)
        rw [ih]
        dsimp only
        have hfst : Cfg.mk 9 (some false) ([] : List TmCell)
            (List.replicate (r + 1 + k) none) =
            Cfg.mk 9 (some false) ([] : List TmCell)
              (List.replicate (r + (k + 1)) none) :=
          congrArg
            (fun m => Cfg.mk 9 (some false) ([] : List TmCell) (List.replicate m none))
            (by omega)
        exact Prod.ext hfst (by omega)
      | true =>
        have hs1 : step allTrueMach
            (Cfg.mk (rewSt true) (crumbHead (k + 1)) (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk 7 none (crumbLeft (k + 1))
                (List.replicate r none)) := rfl
        have hs2 : step allTrueMach
            (Cfg.mk 7 none (crumbLeft (k + 1))
              (List.replicate r none)) =
            some
              (Cfg.mk (rewSt true) (crumbHead k) (crumbLeft k)
                (List.replicate (r + 1) none)) := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons]
          change some (Cfg.mk (rewSt true) (crumbHead k) (crumbLeft k)
              ((none : TmCell) :: List.replicate r none)) =
            some (Cfg.mk (rewSt true) (crumbHead k) (crumbLeft k)
              (List.replicate (r + 1) none))
          rw [hrsucc]
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have ih := allTrueMach_rewind k (r + 1) true fuel' (by omega)
        rw [ih]
        dsimp only
        have hfst : Cfg.mk 9 (some true) ([] : List TmCell)
            (List.replicate (r + 1 + k) none) =
            Cfg.mk 9 (some true) ([] : List TmCell)
              (List.replicate (r + (k + 1)) none) :=
          congrArg
            (fun m => Cfg.mk 9 (some true) ([] : List TmCell) (List.replicate m none))
            (by omega)
        exact Prod.ext hfst (by omega)

private theorem allTrueMach_scan :
    ∀ (bs : List Bool) (acc : Bool) (k fuel : Nat),
      2 * bs.length + 2 + (2 * (k + bs.length) + 1) ≤ fuel →
      runClocked allTrueMach fuel
        { q := scanSt acc, head := crumbHead k, left := crumbLeft k,
          right := encodeRight bs } =
        ({ q := 9, head := some (acc && allTrueBool bs), left := [],
            right := List.replicate (1 + (k + bs.length)) none },
          2 * bs.length + 2 + (2 * (k + bs.length) + 1))
  | [], acc, k, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; omega
    · exfalso; omega
    · have hlcons : crumbHead k :: crumbLeft k = crumbLeft (k + 1) :=
        crumbHead_cons_crumbLeft k
      have hlcons2 : crumbLeft (k + 1) = crumbHead k :: crumbLeft k := hlcons.symm
      cases acc with
      | false =>
        have hs1 : step allTrueMach
            { q := scanSt false, head := crumbHead k, left := crumbLeft k,
              right := encodeRight [] } =
            some { q := 4, head := none, left := crumbLeft (k + 1), right := [] } := by
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        have hs2 : step allTrueMach
            { q := 4, head := none, left := crumbLeft (k + 1), right := [] } =
            some
              { q := rewSt false, head := crumbHead k, left := crumbLeft k,
                right := List.replicate 1 none } := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons2]
          rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have hrew := allTrueMach_rewind k 1 false fuel' (by dsimp only [List.length_nil] at hfuel; omega)
        rw [hrew]
        dsimp only [allTrueBool, Bool.and_true, List.length_nil, Nat.add_zero]
        exact Prod.ext rfl (by omega)
      | true =>
        have hs1 : step allTrueMach
            { q := scanSt true, head := crumbHead k, left := crumbLeft k,
              right := encodeRight [] } =
            some { q := 2, head := none, left := crumbLeft (k + 1), right := [] } := by
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        have hs2 : step allTrueMach
            { q := 2, head := none, left := crumbLeft (k + 1), right := [] } =
            some
              { q := rewSt true, head := crumbHead k, left := crumbLeft k,
                right := List.replicate 1 none } := by
          dsimp only [step, allTrueMach, rewSt]
          rw [hlcons2]
          rfl
        dsimp only [runClocked]
        rw [hs1]
        dsimp only [runClocked]
        rw [hs2]
        dsimp only
        have hrew := allTrueMach_rewind k 1 true fuel' (by dsimp only [List.length_nil] at hfuel; omega)
        rw [hrew]
        dsimp only [allTrueBool, Bool.and_true, List.length_nil, Nat.add_zero]
        exact Prod.ext rfl (by omega)
  | b :: rest, acc, k, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · have hlcons : crumbHead k :: crumbLeft k = crumbLeft (k + 1) :=
        crumbHead_cons_crumbLeft k
      have hs_step12 : ∃ mid,
          step allTrueMach
            { q := scanSt acc, head := crumbHead k, left := crumbLeft k,
              right := encodeRight (b :: rest) } = some mid ∧
          step allTrueMach mid =
            some
              { q := scanSt (acc && b), head := crumbHead (k + 1), left := crumbLeft (k + 1),
                right := encodeRight rest } := by
        cases acc <;> cases b
        · refine ⟨({ q := 4, head := some false, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        · refine ⟨({ q := 4, head := some true, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        · refine ⟨({ q := 2, head := some false, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
        · refine ⟨({ q := 2, head := some true, left := crumbLeft (k + 1),
                      right := encodeRight rest } : Cfg TmCell Nat), ?_, rfl⟩
          dsimp only [step, allTrueMach, scanSt, encodeRight]
          rw [hlcons]
          rfl
      obtain ⟨mid, hs1, hs2⟩ := hs_step12
      dsimp only [runClocked]
      rw [hs1]
      dsimp only [runClocked]
      rw [hs2]
      dsimp only
      have ih := allTrueMach_scan rest (acc && b) (k + 1) fuel'
        (by dsimp only [List.length_cons] at hfuel; omega)
      rw [ih]
      dsimp only [allTrueBool, List.length_cons]
      have hbool : ((acc && b) && allTrueBool rest) = (acc && (b && allTrueBool rest)) :=
        Bool.and_assoc acc b (allTrueBool rest)
      rw [hbool]
      have hfst : Cfg.mk 9 (some (acc && (b && allTrueBool rest))) ([] : List TmCell)
          (List.replicate (1 + (k + 1 + rest.length)) none) =
          Cfg.mk 9 (some (acc && (b && allTrueBool rest))) ([] : List TmCell)
            (List.replicate (1 + (k + (rest.length + 1))) none) :=
        congrArg
          (fun m => Cfg.mk 9 (some (acc && (b && allTrueBool rest))) ([] : List TmCell)
            (List.replicate m none))
          (by omega)
      exact Prod.ext hfst (by omega)

private theorem allTrueMach_run_nil :
    runClocked allTrueMach (4 * ([] : List Bool).length + 1) (initCfg 0 []) =
      ({ q := 9, head := some true, left := [], right := [] }, 1) := rfl

private theorem allTrueMach_run_cons (b : Bool) (bs : List Bool) :
    runClocked allTrueMach (4 * (b :: bs).length + 1) (initCfg 0 (b :: bs)) =
      ({ q := 9, head := some (b && allTrueBool bs), left := [],
          right := List.replicate (1 + bs.length) none },
        4 * (b :: bs).length) := by
  have hs1 : step allTrueMach (initCfg 0 (b :: bs)) =
      some { q := scanSt b, head := crumbHead 0, left := crumbLeft 0, right := encodeRight bs } := by
    cases b <;> rfl
  dsimp only [runClocked]
  rw [hs1]
  dsimp only
  have hscan := allTrueMach_scan bs b 0 (4 * (b :: bs).length)
    (by dsimp only [List.length_cons]; omega)
  rw [hscan]
  dsimp only [List.length_cons]
  have hfst : Cfg.mk 9 (some (b && allTrueBool bs)) ([] : List TmCell)
      (List.replicate (1 + (0 + bs.length)) none) =
      Cfg.mk 9 (some (b && allTrueBool bs)) ([] : List TmCell)
        (List.replicate (1 + bs.length) none) :=
    congrArg
      (fun m => Cfg.mk 9 (some (b && allTrueBool bs)) ([] : List TmCell)
        (List.replicate m none))
      (by omega)
  exact Prod.ext hfst (by omega)

private theorem blankEq_replicate_none_nil (m : Nat) :
    BlankEq (List.replicate m (none : TmCell)) [] :=
  (blankEq_pad ([] : List TmCell) m).symm_of

private theorem decodeCfg_replicate_none (q : Nat) (res : Bool) (m : Nat) :
    decodeCfg { q := q, head := some res, left := [], right := List.replicate m (none : TmCell) } =
      [res] := by
  dsimp only [decodeCfg]
  congr 1
  cases m with
  | zero => rfl
  | succ _ => rfl

def allTrueBlankCleanTM0 : BlankCleanTM0 where
  start := 0
  mach := allTrueMach
  fuel := fun x => 4 * x.length + 1
  halted := fun x => by
    cases x with
    | nil => rfl
    | cons b bs =>
      rw [allTrueMach_run_cons]
      rfl
  clean := fun x => by
    cases x with
    | nil =>
      rw [allTrueMach_run_nil]
      exact CfgEq.rfl_of _
    | cons b bs =>
      rw [allTrueMach_run_cons]
      dsimp only
      rw [decodeCfg_replicate_none]
      exact ⟨rfl, rfl, BlankEq.rfl_of _, blankEq_replicate_none_nil (1 + bs.length)⟩

theorem allTrueBlankCleanTM0_steps_nil :
    blankCleanTm0CostModel.steps allTrueBlankCleanTM0 [] = 1 := rfl

theorem allTrueBlankCleanTM0_steps (b : Bool) (bs : List Bool) :
    blankCleanTm0CostModel.steps allTrueBlankCleanTM0 (b :: bs) = 4 * (b :: bs).length := by
  change (runClocked allTrueMach (4 * (b :: bs).length + 1) (initCfg 0 (b :: bs))).2 =
    4 * (b :: bs).length
  rw [allTrueMach_run_cons]

theorem allTrue_inP_blankCleanTm0 : InP blankCleanTm0CostModel allTrue := by
  refine ⟨allTrueBlankCleanTM0, ⟨4, 1, fun w => ?_⟩, fun w => ?_⟩
  · cases w with
    | nil =>
      rw [allTrueBlankCleanTM0_steps_nil]
      decide
    | cons b bs =>
      rw [allTrueBlankCleanTM0_steps b bs, Nat.pow_one]
      omega
  · show allTrue w ↔ (blankCleanRun allTrueBlankCleanTM0 w).1 = [true]
    rw [← allTrueBool_eq_true_iff w]
    cases w with
    | nil =>
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons b bs =>
      change (b && allTrueBool bs) = true ↔
        decodeCfg (runClocked allTrueMach (4 * (b :: bs).length + 1)
          (initCfg 0 (b :: bs))).1 = [true]
      rw [allTrueMach_run_cons, decodeCfg_replicate_none]
      constructor
      · intro h; rw [h]
      · intro h; exact (List.cons.inj h).1

/-- Polynomial-time simulation between two declared cost models with input-reading allowance. -/
structure PolySimulation (M1 M2 : CostModel) where
  compile : M1.Prog → M2.Prog
  compile_out : ∀ (p : M1.Prog) (x : List Bool), M2.out (compile p) x = M1.out p x
  overhead_c : Nat
  overhead_k : Nat
  compile_steps : ∀ (p : M1.Prog) (x : List Bool),
    M2.steps (compile p) x ≤ overhead_c * (M1.steps p x + x.length + 1) ^ overhead_k

def PolySimulation.refl (M : CostModel) : PolySimulation M M where
  compile := id
  compile_out := fun _ _ => rfl
  overhead_c := 1
  overhead_k := 1
  compile_steps := fun p x => by
    rw [Nat.pow_one, Nat.one_mul]
    dsimp only [id]
    omega

def PolySimulation.trans {M1 M2 M3 : CostModel}
    (s12 : PolySimulation M1 M2) (s23 : PolySimulation M2 M3) : PolySimulation M1 M3 where
  compile := fun p => s23.compile (s12.compile p)
  compile_out := fun p x => (s23.compile_out (s12.compile p) x).trans (s12.compile_out p x)
  overhead_c := s23.overhead_c * (s12.overhead_c + 1) ^ s23.overhead_k
  overhead_k := (s12.overhead_k + 1) * s23.overhead_k
  compile_steps := fun p x => by
    let a := M1.steps p x + x.length + 1
    have hapos : 1 ≤ a := by omega
    have h1 : M2.steps (s12.compile p) x ≤ s12.overhead_c * a ^ s12.overhead_k :=
      s12.compile_steps p x
    have hpow1 : a ^ s12.overhead_k ≤ a ^ (s12.overhead_k + 1) :=
      Nat.pow_le_pow_right hapos (Nat.le_succ s12.overhead_k)
    have hxlen : x.length + 1 ≤ a ^ (s12.overhead_k + 1) := by
      have ha1 : x.length + 1 ≤ a ^ 1 := by rw [Nat.pow_one]; omega
      exact Nat.le_trans ha1 (Nat.pow_le_pow_right hapos (by omega))
    have hmid : M2.steps (s12.compile p) x + x.length + 1 ≤
        (s12.overhead_c + 1) * a ^ (s12.overhead_k + 1) := by
      have hmul : s12.overhead_c * a ^ s12.overhead_k ≤ s12.overhead_c * a ^ (s12.overhead_k + 1) :=
        Nat.mul_le_mul_left s12.overhead_c hpow1
      have hadd : (s12.overhead_c + 1) * a ^ (s12.overhead_k + 1) =
          s12.overhead_c * a ^ (s12.overhead_k + 1) + a ^ (s12.overhead_k + 1) :=
        Nat.succ_mul s12.overhead_c _
      omega
    calc M3.steps (s23.compile (s12.compile p)) x
        ≤ s23.overhead_c * (M2.steps (s12.compile p) x + x.length + 1) ^ s23.overhead_k :=
          s23.compile_steps (s12.compile p) x
      _ ≤ s23.overhead_c * ((s12.overhead_c + 1) * a ^ (s12.overhead_k + 1)) ^ s23.overhead_k :=
          Nat.mul_le_mul_left s23.overhead_c (Nat.pow_le_pow_left hmid s23.overhead_k)
      _ = s23.overhead_c * (s12.overhead_c + 1) ^ s23.overhead_k *
            a ^ ((s12.overhead_k + 1) * s23.overhead_k) := by
          rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_assoc]

theorem polyProg_of_polySimulation {M1 M2 : CostModel} (sim : PolySimulation M1 M2)
    {p : M1.Prog} (hp : PolyProg M1 p) : PolyProg M2 (sim.compile p) := by
  obtain ⟨cp, kp, hbp⟩ := hp
  have hG : PolyBounded (fun n => cp * (n + 1) ^ kp + n) :=
    polyBounded_add (polyBounded_powBound cp kp) polyBounded_id
  obtain ⟨c', k', hF⟩ := polyBounded_comp
    (f := fun m => sim.overhead_c * (m + 1) ^ sim.overhead_k)
    (polyBounded_powBound sim.overhead_c sim.overhead_k) hG
  refine ⟨c', k', fun w => Nat.le_trans (sim.compile_steps p w) (Nat.le_trans ?_ (hF w.length))⟩
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have hw := hbp w
  omega

theorem inP_of_polySimulation {M1 M2 : CostModel} (sim : PolySimulation M1 M2)
    {L : List Bool → Prop} (hL : InP M1 L) : InP M2 L := by
  obtain ⟨p, hp, hdec⟩ := hL
  refine ⟨sim.compile p, polyProg_of_polySimulation sim hp, fun w => ?_⟩
  rw [hdec w, sim.compile_out p w]

theorem np_of_polySimulation {M1 M2 : CostModel} (sim : PolySimulation M1 M2)
    {pair : List Bool → List Bool → List Bool}
    {L : List Bool → Prop} (hL : NP M1 pair L) : NP M2 pair L := by
  obtain ⟨c, k, V, hV, hx⟩ := hL
  exact ⟨c, k, V, inP_of_polySimulation sim hV, hx⟩

def cleanToBlankPolySimulation : PolySimulation cleanTm0CostModel blankCleanTm0CostModel where
  compile := CleanTM0.toBlankClean
  compile_out := fun _ _ => rfl
  overhead_c := 1
  overhead_k := 1
  compile_steps := fun p x => by
    rw [Nat.pow_one, Nat.one_mul]
    change cleanTm0CostModel.steps p x ≤ cleanTm0CostModel.steps p x + x.length + 1
    omega

theorem no_polySimulation_blankClean_to_clean :
    ¬ Nonempty (PolySimulation blankCleanTm0CostModel cleanTm0CostModel) := by
  rintro ⟨sim⟩
  obtain ⟨p, _, hdec⟩ := inP_of_polySimulation sim allTrue_inP_blankCleanTm0
  exact cleanTM0_cannot_decide_allTrue ⟨p, hdec⟩

/-- Simulation with overhead bounded in source steps alone. The overhead budget has no input-length term. -/
structure StepOnlySimulation (M1 M2 : CostModel) where
  compile : M1.Prog → M2.Prog
  compile_out : ∀ (p : M1.Prog) (x : List Bool), M2.out (compile p) x = M1.out p x
  overhead_c : Nat
  overhead_k : Nat
  compile_steps : ∀ (p : M1.Prog) (x : List Bool),
    M2.steps (compile p) x ≤ overhead_c * (M1.steps p x + 1) ^ overhead_k

theorem no_stepOnlySimulation_fnModel_to_blankCleanTm0 :
    ¬ Nonempty (StepOnlySimulation fnModel blankCleanTm0CostModel) := by
  rintro ⟨sim⟩
  obtain ⟨e, hdec, hsteps⟩ := fnModel_allTrue_const_budget
  apply blankCleanTm0_no_const_budget_decides_allTrue
  refine ⟨sim.compile e, sim.overhead_c * 2 ^ sim.overhead_k, fun w => ?_, fun w => ?_⟩
  · rw [hdec w, sim.compile_out e w]
  · have hs := sim.compile_steps e w
    rw [hsteps w] at hs
    exact hs

end BlankCleanTM0Simulation

/-! ### Part 11: Batched Dynamic Behavioral Quotient Perturbations (`HYP-B1`) -/

section BatchedDynamicBehavioralQuotient

open WitnessedDifference.BehavioralQuotient

theorem batchedWithinClass_run_observe_eq {State Context Readout : Type _}
    (action action' : Context → State → State) (observe : State → Readout)
    (hsim : ∀ (c : Context) (s : State),
      BehavioralEq action observe (action' c s) (action c s)) :
    ∀ (w : List Context) (s : State),
      observe (run action' w s) = observe (run action w s) := by
  intro w
  induction w with
  | nil =>
    intro s
    rfl
  | cons c rest ih =>
    intro s
    change observe (run action' rest (action' c s)) = observe (run action rest (action c s))
    exact (ih (action' c s)).trans (hsim c s rest)

theorem batchedWithinClass_behavioralEq_iff {State Context Readout : Type _}
    (action action' : Context → State → State) (observe : State → Readout)
    (hsim : ∀ (c : Context) (s : State),
      BehavioralEq action observe (action' c s) (action c s))
    (x y : State) :
    BehavioralEq action' observe x y ↔ BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hx := batchedWithinClass_run_observe_eq action action' observe hsim w x
    have hy := batchedWithinClass_run_observe_eq action action' observe hsim w y
    exact hx.symm.trans ((h w).trans hy)
  · intro h w
    have hx := batchedWithinClass_run_observe_eq action action' observe hsim w x
    have hy := batchedWithinClass_run_observe_eq action action' observe hsim w y
    exact hx.trans ((h w).trans hy.symm)

def ReachesEdited {State Context : Type _}
    (action : Context → State → State) (Edited : State → Prop) (x : State) : Prop :=
  ∃ u : State, Edited u ∧ ReachesState action x u

theorem batchedOutsideCone_run_eq {State Context : Type _}
    (action action' : Context → State → State)
    (Edited : State → Prop)
    (hagree : ∀ (c : Context) (s : State), ¬ Edited s → action' c s = action c s) :
    ∀ (w : List Context) (s : State), ¬ ReachesEdited action Edited s →
      run action' w s = run action w s := by
  intro w
  induction w with
  | nil =>
    intro s _
    rfl
  | cons c rest ih =>
    intro s hno
    have hnotEd : ¬ Edited s := fun hed => hno ⟨s, hed, ⟨[], rfl⟩⟩
    have hnoNext : ¬ ReachesEdited action Edited (action c s) := by
      rintro ⟨u, hed, v, hv⟩
      exact hno ⟨u, hed, ⟨c :: v, hv⟩⟩
    change run action' rest (action' c s) = run action rest (action c s)
    rw [hagree c s hnotEd]
    exact ih (action c s) hnoNext

theorem batchedOutsideCone_behavioralEq_iff {State Context Readout : Type _}
    (action action' : Context → State → State) (observe : State → Readout)
    (Edited : State → Prop)
    (hagree : ∀ (c : Context) (s : State), ¬ Edited s → action' c s = action c s)
    (x y : State)
    (hx : ¬ ReachesEdited action Edited x) (hy : ¬ ReachesEdited action Edited y) :
    BehavioralEq action' observe x y ↔ BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hrx := batchedOutsideCone_run_eq action action' Edited hagree w x hx
    have hry := batchedOutsideCone_run_eq action action' Edited hagree w y hy
    have hxy := h w
    rw [hrx, hry] at hxy
    exact hxy
  · intro h w
    have hrx := batchedOutsideCone_run_eq action action' Edited hagree w x hx
    have hry := batchedOutsideCone_run_eq action action' Edited hagree w y hy
    rw [hrx, hry]
    exact h w

end BatchedDynamicBehavioralQuotient

/-! ### Part 12: Multi-Tape Clocked `TM0`, `tpair` Projection, & `P ⊆ NP` (`DER-191` / `OWE-54`) -/

section MultiTapeTM0CostModel

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.PolyTimeClasses

abbrev WorkTape : Type := Cfg TmCell Unit

def emptyWorkTape : WorkTape := { q := (), head := none, left := [], right := [] }

def initWorkTape : List Bool → WorkTape
  | [] => { q := (), head := none, left := [], right := [] }
  | b :: bs => { q := (), head := some b, left := [], right := encodeRight bs }

private def singleTapeMach (s : Stmt TmCell) : Machine TmCell Unit :=
  fun _ _ => some ((), s)

def applyTapeOp (op : Option (Stmt TmCell)) (t : WorkTape) : WorkTape :=
  match op with
  | none => t
  | some s =>
    match step (singleTapeMach s) t with
    | some t' => t'
    | none => t

private theorem decodeCfg_initWorkTape (w : List Bool) :
    decodeCfg (initWorkTape w) = w := by
  cases w with
  | nil => rfl
  | cons b bs => simp only [initWorkTape, decodeCfg, readBits_encodeRight]

private theorem countSomeCfg_initWorkTape (w : List Bool) :
    countSomeCfg (initWorkTape w) = w.length := by
  cases w with
  | nil => rfl
  | cons _ bs =>
    dsimp only [initWorkTape, countSomeCfg, countSomeList, countCell, List.length_cons]
    rw [countSomeList_encodeRight]
    omega

private theorem step_singleTapeMach_some (s : Stmt TmCell) (t : WorkTape) :
    ∃ t', step (singleTapeMach s) t = some t' ∧ applyTapeOp (some s) t = t' := by
  dsimp only [step, singleTapeMach, applyTapeOp]
  cases s <;> exact ⟨_, rfl, rfl⟩

private theorem applyTapeOp_countSome_le (op : Option (Stmt TmCell)) (t : WorkTape) :
    countSomeCfg (applyTapeOp op t) ≤ countSomeCfg t + 1 := by
  cases op with
  | none => exact Nat.le_add_right _ 1
  | some s =>
    obtain ⟨t', hstep, happ⟩ := step_singleTapeMach_some s t
    rw [happ]
    exact step_countSome_le (singleTapeMach s) t t' hstep

private theorem applyTapeOp_congr {op : Option (Stmt TmCell)} {t1 t2 : WorkTape}
    (h : CfgEq t1 t2) :
    CfgEq (applyTapeOp op t1) (applyTapeOp op t2) := by
  cases op with
  | none => exact h
  | some s =>
    obtain ⟨t1', hs1, ha1⟩ := step_singleTapeMach_some s t1
    obtain ⟨t2a', hs2a, ha2⟩ := step_singleTapeMach_some s t2
    obtain ⟨t2b', hs2b, hc⟩ := step_congr h hs1
    have hsub : t2a' = t2b' := Option.some.inj (hs2a.symm.trans hs2b)
    rw [ha1, ha2, hsub]
    exact hc

private theorem applyTapeOp_prefix_agree (op : Option (Stmt TmCell)) (n : Nat)
    (t1 t2 : WorkTape) (hag : CfgPrefixAgree (n + 1) t1 t2) :
    CfgPrefixAgree n (applyTapeOp op t1) (applyTapeOp op t2) := by
  rcases hag with ⟨_, hhd, hlft, hrgt⟩
  cases op with
  | none =>
    exact ⟨rfl, hhd, hlft, list_take_pred n t1.right t2.right hrgt⟩
  | some stmt =>
    cases stmt with
    | write cell =>
      exact ⟨rfl, rfl, hlft, list_take_pred n t1.right t2.right hrgt⟩
    | moveLeft =>
      dsimp only [applyTapeOp, step, singleTapeMach]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · rw [hlft]
      · rw [hlft]
      · cases n with
        | zero => rfl
        | succ m =>
          dsimp only [List.take]
          rw [hhd]
          congr 1
          exact list_take_pred m t1.right t2.right
            (list_take_pred (m + 1) t1.right t2.right hrgt)
    | moveRight =>
      cases hr1 : t1.right with
      | nil =>
        rw [hr1] at hrgt
        have hr2nil : t2.right = [] := by
          cases hc2 : t2.right with
          | nil => rfl
          | cons _ _ =>
            rw [hc2] at hrgt
            dsimp only [List.take] at hrgt
            cases hrgt
        dsimp only [applyTapeOp, step, singleTapeMach]
        rw [hr1, hr2nil]
        refine ⟨rfl, rfl, ?_, rfl⟩
        rw [hhd, hlft]
      | cons r1 rs1 =>
        rw [hr1] at hrgt
        cases hr2 : t2.right with
        | nil =>
          rw [hr2] at hrgt
          dsimp only [List.take] at hrgt
          cases hrgt
        | cons r2 rs2 =>
          rw [hr2] at hrgt
          dsimp only [List.take] at hrgt
          injection hrgt with hr_eq hrs_eq
          dsimp only [applyTapeOp, step, singleTapeMach]
          rw [hr1, hr2]
          refine ⟨rfl, hr_eq, ?_, hrs_eq⟩
          rw [hhd, hlft]

structure MultiCfg (k : Nat) where
  q : Nat
  io : WorkTape
  work : Fin k → WorkTape

def initMultiCfg (k : Nat) (q0 : Nat) (x : List Bool) : MultiCfg k where
  q := q0
  io := initWorkTape x
  work := fun _ => emptyWorkTape

def MultiMachine (k : Nat) : Type :=
  Nat → TmCell → (Fin k → TmCell) →
    Option (Nat × Option (Stmt TmCell) × (Fin k → Option (Stmt TmCell)))

def stepMulti {k : Nat} (M : MultiMachine k) (c : MultiCfg k) : Option (MultiCfg k) :=
  match M c.q c.io.head (fun i => (c.work i).head) with
  | none => none
  | some (q', ioOp, wOps) =>
    some { q := q', io := applyTapeOp ioOp c.io, work := fun i => applyTapeOp (wOps i) (c.work i) }

def runMultiClocked {k : Nat} (M : MultiMachine k) :
    Nat → MultiCfg k → MultiCfg k × Nat
  | 0, c => (c, 0)
  | fuel + 1, c =>
    match stepMulti M c with
    | none => (c, 0)
    | some c' =>
      let res := runMultiClocked M fuel c'
      (res.1, res.2 + 1)

def MultiCfgEq {k : Nat} (c d : MultiCfg k) : Prop :=
  c.q = d.q ∧ CfgEq c.io d.io ∧ ∀ i : Fin k, CfgEq (c.work i) (d.work i)

theorem MultiCfgEq.rfl_of {k : Nat} (c : MultiCfg k) : MultiCfgEq c c :=
  ⟨rfl, CfgEq.rfl_of _, fun _ => CfgEq.rfl_of _⟩

theorem MultiCfgEq.symm_of {k : Nat} {c d : MultiCfg k} (h : MultiCfgEq c d) : MultiCfgEq d c :=
  ⟨h.1.symm, CfgEq.symm_of h.2.1, fun i => CfgEq.symm_of (h.2.2 i)⟩

theorem MultiCfgEq.trans_of {k : Nat} {c d e : MultiCfg k}
    (h1 : MultiCfgEq c d) (h2 : MultiCfgEq d e) : MultiCfgEq c e :=
  ⟨h1.1.trans h2.1, CfgEq.trans_of h1.2.1 h2.2.1, fun i => CfgEq.trans_of (h1.2.2 i) (h2.2.2 i)⟩

private theorem stepMulti_eq_none_iff {k : Nat} (M : MultiMachine k) (c : MultiCfg k) :
    stepMulti M c = none ↔ M c.q c.io.head (fun i => (c.work i).head) = none := by
  dsimp only [stepMulti]
  cases M c.q c.io.head (fun i => (c.work i).head) with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some _ => constructor <;> intro h <;> cases h

theorem stepMulti_congr_none {k : Nat} {M : MultiMachine k} {c d : MultiCfg k}
    (h : MultiCfgEq c d) (hs : stepMulti M c = none) :
    stepMulti M d = none := by
  have hm : M c.q c.io.head (fun i => (c.work i).head) = none :=
    (stepMulti_eq_none_iff M c).mp hs
  have hq : c.q = d.q := h.1
  have hhd : c.io.head = d.io.head := h.2.1.2.1
  have hwh : (fun i => (c.work i).head) = (fun i => (d.work i).head) :=
    funext fun i => (h.2.2 i).2.1
  exact (stepMulti_eq_none_iff M d).mpr (by rw [← hq, ← hhd, ← hwh]; exact hm)

theorem stepMulti_congr {k : Nat} {M : MultiMachine k} {c d c' : MultiCfg k}
    (h : MultiCfgEq c d) (hs : stepMulti M c = some c') :
    ∃ d', stepMulti M d = some d' ∧ MultiCfgEq c' d' := by
  have hq : c.q = d.q := h.1
  have hhd : c.io.head = d.io.head := h.2.1.2.1
  have hwh : (fun i => (c.work i).head) = (fun i => (d.work i).head) :=
    funext fun i => (h.2.2 i).2.1
  dsimp only [stepMulti] at hs ⊢
  cases hM : M c.q c.io.head (fun i => (c.work i).head) with
  | none => rw [hM] at hs; cases hs
  | some trans =>
    rw [hM] at hs
    rcases trans with ⟨q', ioOp, wOps⟩
    dsimp only at hs
    cases hs
    rw [← hq, ← hhd, ← hwh, hM]
    exact ⟨_, rfl, rfl, applyTapeOp_congr h.2.1, fun i => applyTapeOp_congr (h.2.2 i)⟩

theorem runMultiClocked_congr {k : Nat} (M : MultiMachine k) :
    ∀ (fuel : Nat) {c d : MultiCfg k}, MultiCfgEq c d →
      MultiCfgEq (runMultiClocked M fuel c).1 (runMultiClocked M fuel d).1 ∧
        (runMultiClocked M fuel c).2 = (runMultiClocked M fuel d).2
  | 0, _, _, h => ⟨h, rfl⟩
  | fuel + 1, c, d, h => by
    cases hs : stepMulti M c with
    | none =>
      have hsd : stepMulti M d = none := stepMulti_congr_none h hs
      have hrc : runMultiClocked M (fuel + 1) c = (c, 0) := by
        dsimp only [runMultiClocked]; rw [hs]
      have hrd : runMultiClocked M (fuel + 1) d = (d, 0) := by
        dsimp only [runMultiClocked]; rw [hsd]
      rw [hrc, hrd]
      exact ⟨h, rfl⟩
    | some c' =>
      obtain ⟨d', hsd, hcd'⟩ := stepMulti_congr h hs
      have hrc : runMultiClocked M (fuel + 1) c =
          ((runMultiClocked M fuel c').1, (runMultiClocked M fuel c').2 + 1) := by
        dsimp only [runMultiClocked]; rw [hs]
      have hrd : runMultiClocked M (fuel + 1) d =
          ((runMultiClocked M fuel d').1, (runMultiClocked M fuel d').2 + 1) := by
        dsimp only [runMultiClocked]; rw [hsd]
      rw [hrc, hrd]
      obtain ⟨ih1, ih2⟩ := runMultiClocked_congr M fuel hcd'
      exact ⟨ih1, congrArg (· + 1) ih2⟩

theorem runMultiClocked_steps_le {k : Nat} (M : MultiMachine k) :
    ∀ (fuel : Nat) (c : MultiCfg k), (runMultiClocked M fuel c).2 ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, c => by
    dsimp only [runMultiClocked]
    cases stepMulti M c with
    | none => exact Nat.zero_le _
    | some c' => exact Nat.add_le_add_right (runMultiClocked_steps_le M fuel c') 1

private theorem stepMulti_io_countSome_le {k : Nat} (M : MultiMachine k) (c c' : MultiCfg k)
    (hs : stepMulti M c = some c') :
    countSomeCfg c'.io ≤ countSomeCfg c.io + 1 := by
  dsimp only [stepMulti] at hs
  cases hM : M c.q c.io.head (fun i => (c.work i).head) with
  | none => rw [hM] at hs; cases hs
  | some trans =>
    rw [hM] at hs
    rcases trans with ⟨_, ioOp, _⟩
    dsimp only at hs
    cases hs
    exact applyTapeOp_countSome_le ioOp c.io

private theorem runMultiClocked_io_countSome_le {k : Nat} (M : MultiMachine k) :
    ∀ (fuel : Nat) (c : MultiCfg k),
      countSomeCfg (runMultiClocked M fuel c).1.io ≤ countSomeCfg c.io + (runMultiClocked M fuel c).2
  | 0, _ => Nat.le_refl _
  | fuel + 1, c => by
    cases hs : stepMulti M c with
    | none =>
      have hr : runMultiClocked M (fuel + 1) c = (c, 0) := by
        dsimp only [runMultiClocked]; rw [hs]
      rw [hr]
      exact Nat.le_refl _
    | some c' =>
      have hrfst : (runMultiClocked M (fuel + 1) c).1 = (runMultiClocked M fuel c').1 := by
        dsimp only [runMultiClocked]; rw [hs]
      have hrsnd : (runMultiClocked M (fuel + 1) c).2 = (runMultiClocked M fuel c').2 + 1 := by
        dsimp only [runMultiClocked]; rw [hs]
      rw [hrfst, hrsnd]
      have ih := runMultiClocked_io_countSome_le M fuel c'
      have hsc := stepMulti_io_countSome_le M c c' hs
      omega

theorem runMultiClocked_size_law {k : Nat} (M : MultiMachine k) (q0 fuel : Nat) (x : List Bool) :
    (decodeCfg (runMultiClocked M fuel (initMultiCfg k q0 x)).1.io).length ≤
      (runMultiClocked M fuel (initMultiCfg k q0 x)).2 + x.length := by
  have h1 := decodeCfg_length_le_countSome (runMultiClocked M fuel (initMultiCfg k q0 x)).1.io
  have h2 := runMultiClocked_io_countSome_le M fuel (initMultiCfg k q0 x)
  have hinit : countSomeCfg (initMultiCfg k q0 x).io = x.length := countSomeCfg_initWorkTape x
  omega

private theorem runMultiClocked_halt_mono {k : Nat} (M : MultiMachine k) (b : Nat) :
    ∀ (c : MultiCfg k),
      stepMulti M (runMultiClocked M b c).1 = none →
      ∀ b' : Nat, (runMultiClocked M b c).2 ≤ b' →
        runMultiClocked M b' c = runMultiClocked M b c := by
  induction b with
  | zero =>
    intro c hhalt b' _
    dsimp only [runMultiClocked] at hhalt ⊢
    cases b' with
    | zero => rfl
    | succ m => dsimp only [runMultiClocked]; rw [hhalt]
  | succ fuel ih =>
    intro c hhalt b' hge
    cases hs : stepMulti M c with
    | none =>
      have hr : runMultiClocked M (fuel + 1) c = (c, 0) := by
        dsimp only [runMultiClocked]; rw [hs]
      rw [hr]
      cases b' with
      | zero => rfl
      | succ m => dsimp only [runMultiClocked]; rw [hs]
    | some c' =>
      have hr : runMultiClocked M (fuel + 1) c =
          ((runMultiClocked M fuel c').1, (runMultiClocked M fuel c').2 + 1) := by
        dsimp only [runMultiClocked]; rw [hs]
      rw [hr] at hhalt hge ⊢
      cases b' with
      | zero =>
        dsimp only at hge
        exact False.elim (Nat.not_succ_le_zero _ hge)
      | succ m =>
        dsimp only [runMultiClocked]
        rw [hs]
        dsimp only at hge ⊢
        rw [ih c' hhalt m (Nat.le_of_succ_le_succ hge)]

structure MultiTapeTM0 where
  numWork : Nat
  start : Nat
  mach : MultiMachine numWork
  fuel : List Bool → Nat
  halted : ∀ x : List Bool,
    stepMulti mach (runMultiClocked mach (fuel x) (initMultiCfg numWork start x)).1 = none
  clean : ∀ x : List Bool,
    let c := (runMultiClocked mach (fuel x) (initMultiCfg numWork start x)).1.io
    CfgEq c (initWorkTape (decodeCfg c))

def multiTapeRun (p : MultiTapeTM0) (x : List Bool) : List Bool × Nat :=
  let res := runMultiClocked p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)
  (decodeCfg res.1.io, res.2)

private def finInl {m n : Nat} (i : Fin m) : Fin (m + n) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right m n)⟩

private def finInr {m n : Nat} (i : Fin n) : Fin (m + n) :=
  ⟨m + i.val, Nat.add_lt_add_left i.isLt m⟩

def seqMultiMach {m n : Nat} (M1 : MultiMachine m) (M2 : MultiMachine n) (m2Start : Nat) :
    MultiMachine (m + n) :=
  fun q ioHd wh =>
    if q % 2 == 0 then
      match M1 (q / 2) ioHd (fun i => wh (finInl i)) with
      | some (q', ioOp, wOps) =>
        some (2 * q', ioOp, fun idx =>
          if h : idx.val < m then wOps ⟨idx.val, h⟩ else none)
      | none =>
        some (2 * m2Start + 1, none, fun _ => none)
    else
      match M2 (q / 2) ioHd (fun i => wh (finInr i)) with
      | some (q', ioOp, wOps) =>
        some (2 * q' + 1, ioOp, fun idx =>
          if _ : idx.val < m then none else wOps ⟨idx.val - m, by omega⟩)
      | none => none

private def liftMultiL {m n : Nat} (c : MultiCfg m) (w2 : Fin n → WorkTape) :
    MultiCfg (m + n) where
  q := 2 * c.q
  io := c.io
  work := fun idx =>
    if h : idx.val < m then c.work ⟨idx.val, h⟩ else w2 ⟨idx.val - m, by omega⟩

private def liftMultiR {m n : Nat} (w1 : Fin m → WorkTape) (c : MultiCfg n) :
    MultiCfg (m + n) where
  q := 2 * c.q + 1
  io := c.io
  work := fun idx =>
    if h : idx.val < m then w1 ⟨idx.val, h⟩ else c.work ⟨idx.val - m, by omega⟩

private theorem liftMultiL_init {m n : Nat} (q0 : Nat) (x : List Bool) :
    liftMultiL (initMultiCfg m q0 x) (fun _ : Fin n => emptyWorkTape) =
      initMultiCfg (m + n) (2 * q0) x := by
  have hw : (liftMultiL (initMultiCfg m q0 x) (fun _ : Fin n => emptyWorkTape)).work =
      (initMultiCfg (m + n) (2 * q0) x).work := by
    funext idx
    dsimp only [liftMultiL, initMultiCfg]
    split <;> rfl
  dsimp only [liftMultiL, initMultiCfg] at hw ⊢
  rw [hw]

private theorem stepMulti_seqMultiMach_liftR {m n : Nat}
    (M1 : MultiMachine m) (M2 : MultiMachine n) (m2Start : Nat)
    (w1 : Fin m → WorkTape) (c : MultiCfg n) :
    stepMulti (seqMultiMach M1 M2 m2Start) (liftMultiR w1 c) =
      match stepMulti M2 c with
      | none => none
      | some c' => some (liftMultiR w1 c') := by
  have hmod1 : (2 * c.q + 1) % 2 = 1 := by omega
  have hmod : ((2 * c.q + 1) % 2 == 0) = false := by rw [hmod1]; rfl
  have hdiv : (2 * c.q + 1) / 2 = c.q := by omega
  have hwr : (fun i : Fin n => ((liftMultiR w1 c).work (finInr i)).head) =
      (fun i : Fin n => (c.work i).head) := by
    funext i
    dsimp only [liftMultiR, finInr]
    have hnot : ¬ m + i.val < m := by omega
    rw [dif_neg hnot]
    congr 2
    exact Fin.ext (by dsimp only [finInr]; omega)
  have hq : (liftMultiR w1 c).q = 2 * c.q + 1 := rfl
  have hio : (liftMultiR w1 c).io = c.io := rfl
  dsimp only [stepMulti, seqMultiMach]
  rw [hq, hio, hmod, if_neg (fun h => Bool.noConfusion h), hdiv, hwr]
  dsimp only [liftMultiR]
  cases h2 : M2 c.q c.io.head (fun i => (c.work i).head) with
  | none => rfl
  | some trans =>
    rcases trans with ⟨q', ioOp, wOps⟩
    dsimp only
    congr 1
    have hw : (fun idx : Fin (m + n) =>
        applyTapeOp (if _ : idx.val < m then none else wOps ⟨idx.val - m, by omega⟩)
          (if h : idx.val < m then w1 ⟨idx.val, h⟩ else c.work ⟨idx.val - m, by omega⟩)) =
        (fun idx : Fin (m + n) =>
          if h : idx.val < m then w1 ⟨idx.val, h⟩ else applyTapeOp (wOps ⟨idx.val - m, by omega⟩) (c.work ⟨idx.val - m, by omega⟩)) := by
      funext idx
      by_cases h : idx.val < m
      · simp only [dif_pos h]; rfl
      · simp only [dif_neg h]
    exact congrArg (MultiCfg.mk (2 * q' + 1) (applyTapeOp ioOp c.io)) hw

private theorem runMultiClocked_seqMultiMach_liftR {m n : Nat}
    (M1 : MultiMachine m) (M2 : MultiMachine n) (m2Start : Nat) (w1 : Fin m → WorkTape) :
    ∀ (b : Nat) (c : MultiCfg n),
      runMultiClocked (seqMultiMach M1 M2 m2Start) b (liftMultiR w1 c) =
        let res := runMultiClocked M2 b c
        (liftMultiR w1 res.1, res.2)
  | 0, _ => rfl
  | b + 1, c => by
    simp only [runMultiClocked, stepMulti_seqMultiMach_liftR]
    cases stepMulti M2 c with
    | none => rfl
    | some c' =>
      simp only [runMultiClocked_seqMultiMach_liftR M1 M2 m2Start w1 b c']

private theorem stepMulti_seqMultiMach_liftL_some {m n : Nat}
    (M1 : MultiMachine m) (M2 : MultiMachine n) (m2Start : Nat)
    (w2 : Fin n → WorkTape) (c c' : MultiCfg m) (hs : stepMulti M1 c = some c') :
    stepMulti (seqMultiMach M1 M2 m2Start) (liftMultiL c w2) = some (liftMultiL c' w2) := by
  have hmod0 : (2 * c.q) % 2 = 0 := by omega
  have hmod : ((2 * c.q) % 2 == 0) = true := by rw [hmod0]; rfl
  have hdiv : (2 * c.q) / 2 = c.q := by omega
  have hwl : (fun i : Fin m => ((liftMultiL c w2).work (finInl i)).head) =
      (fun i : Fin m => (c.work i).head) := by
    funext i
    dsimp only [liftMultiL, finInl]
    rw [dif_pos i.isLt]
  have hq : (liftMultiL c w2).q = 2 * c.q := rfl
  have hio : (liftMultiL c w2).io = c.io := rfl
  dsimp only [stepMulti, seqMultiMach] at hs ⊢
  rw [hq, hio, hmod, if_pos rfl, hdiv, hwl]
  dsimp only [liftMultiL]
  cases h1 : M1 c.q c.io.head (fun i => (c.work i).head) with
  | none => rw [h1] at hs; cases hs
  | some trans =>
    rw [h1] at hs
    rcases trans with ⟨q', ioOp, wOps⟩
    dsimp only at hs ⊢
    cases hs
    congr 1
    have hw : (fun idx : Fin (m + n) =>
        applyTapeOp (if h : idx.val < m then wOps ⟨idx.val, h⟩ else none)
          (if h : idx.val < m then c.work ⟨idx.val, h⟩ else w2 ⟨idx.val - m, by omega⟩)) =
        (fun idx : Fin (m + n) =>
          if h : idx.val < m then applyTapeOp (wOps ⟨idx.val, h⟩) (c.work ⟨idx.val, h⟩)
          else w2 ⟨idx.val - m, by omega⟩) := by
      funext idx
      by_cases h : idx.val < m
      · simp only [dif_pos h]
      · simp only [dif_neg h]; rfl
    exact congrArg (MultiCfg.mk (2 * q') (applyTapeOp ioOp c.io)) hw

private def emptyWorkCfg (k : Nat) (q0 : Nat) (ioTape : WorkTape) : MultiCfg k where
  q := q0
  io := ioTape
  work := fun _ => emptyWorkTape

private theorem stepMulti_seqMultiMach_liftL_none {m n : Nat}
    (M1 : MultiMachine m) (M2 : MultiMachine n) (m2Start : Nat)
    (c : MultiCfg m) (hs : stepMulti M1 c = none) :
    stepMulti (seqMultiMach M1 M2 m2Start) (liftMultiL c (fun _ : Fin n => emptyWorkTape)) =
      some (liftMultiR c.work (emptyWorkCfg n m2Start c.io)) := by
  have hm : M1 c.q c.io.head (fun i => (c.work i).head) = none :=
    (stepMulti_eq_none_iff M1 c).mp hs
  have hmod0 : (2 * c.q) % 2 = 0 := by omega
  have hmod : ((2 * c.q) % 2 == 0) = true := by rw [hmod0]; rfl
  have hdiv : (2 * c.q) / 2 = c.q := by omega
  have hwl : (fun i : Fin m => ((liftMultiL c (fun _ : Fin n => emptyWorkTape)).work (finInl i)).head) =
      (fun i : Fin m => (c.work i).head) := by
    funext i
    dsimp only [liftMultiL, finInl]
    rw [dif_pos i.isLt]
  have hq : (liftMultiL c (fun _ : Fin n => emptyWorkTape)).q = 2 * c.q := rfl
  have hio : (liftMultiL c (fun _ : Fin n => emptyWorkTape)).io = c.io := rfl
  dsimp only [stepMulti, seqMultiMach, emptyWorkCfg]
  rw [hq, hio, hmod, if_pos rfl, hdiv, hwl, hm]
  rfl

private theorem runMultiClocked_seqMultiMach_liftL {m n : Nat}
    (M1 : MultiMachine m) (M2 : MultiMachine n) (m2Start : Nat) (k1 : Nat) :
    ∀ (c : MultiCfg m) (b k2 : Nat),
      stepMulti M1 (runMultiClocked M1 k1 c).1 = none →
      stepMulti M2 (runMultiClocked M2 k2 (emptyWorkCfg n m2Start (runMultiClocked M1 k1 c).1.io)).1 = none →
      (runMultiClocked M1 k1 c).2 + 1 +
          (runMultiClocked M2 k2 (emptyWorkCfg n m2Start (runMultiClocked M1 k1 c).1.io)).2 ≤ b →
      runMultiClocked (seqMultiMach M1 M2 m2Start) b (liftMultiL c (fun _ : Fin n => emptyWorkTape)) =
        (liftMultiR (runMultiClocked M1 k1 c).1.work
          (runMultiClocked M2 k2 (emptyWorkCfg n m2Start (runMultiClocked M1 k1 c).1.io)).1,
          (runMultiClocked M1 k1 c).2 + 1 +
            (runMultiClocked M2 k2 (emptyWorkCfg n m2Start (runMultiClocked M1 k1 c).1.io)).2) := by
  induction k1 with
  | zero =>
    intro c b k2 h1 h2 hb
    have hr1fst : (runMultiClocked M1 0 c).1 = c := rfl
    have hr1snd : (runMultiClocked M1 0 c).2 = 0 := rfl
    rw [hr1fst] at h1 h2 hb ⊢
    rw [hr1snd] at hb ⊢
    cases b with
    | zero => exfalso; omega
    | succ b' =>
      have hsr := stepMulti_seqMultiMach_liftL_none M1 M2 m2Start c h1
      dsimp only [runMultiClocked]
      rw [hsr]
      dsimp only
      rw [runMultiClocked_seqMultiMach_liftR]
      have hb' : (runMultiClocked M2 k2 (emptyWorkCfg n m2Start c.io)).2 ≤ b' := by omega
      rw [runMultiClocked_halt_mono M2 k2 (emptyWorkCfg n m2Start c.io) h2 b' hb']
      dsimp only
      exact Prod.ext rfl (by omega)
  | succ m' ih =>
    intro c b k2 h1 h2 hb
    cases hs1 : stepMulti M1 c with
    | none =>
      have hr1fst : (runMultiClocked M1 (m' + 1) c).1 = c := by
        dsimp only [runMultiClocked]; rw [hs1]
      have hr1snd : (runMultiClocked M1 (m' + 1) c).2 = 0 := by
        dsimp only [runMultiClocked]; rw [hs1]
      rw [hr1fst] at h2 hb ⊢
      rw [hr1snd] at hb ⊢
      cases b with
      | zero => exfalso; omega
      | succ b' =>
        have hsr := stepMulti_seqMultiMach_liftL_none M1 M2 m2Start c hs1
        dsimp only [runMultiClocked]
        rw [hsr]
        dsimp only
        rw [runMultiClocked_seqMultiMach_liftR]
        have hb' : (runMultiClocked M2 k2 (emptyWorkCfg n m2Start c.io)).2 ≤ b' := by omega
        rw [runMultiClocked_halt_mono M2 k2 (emptyWorkCfg n m2Start c.io) h2 b' hb']
        dsimp only
        exact Prod.ext rfl (by omega)
    | some c' =>
      have hr1fst : (runMultiClocked M1 (m' + 1) c).1 = (runMultiClocked M1 m' c').1 := by
        dsimp only [runMultiClocked]; rw [hs1]
      have hr1snd : (runMultiClocked M1 (m' + 1) c).2 = (runMultiClocked M1 m' c').2 + 1 := by
        dsimp only [runMultiClocked]; rw [hs1]
      rw [hr1fst] at h1 h2 hb ⊢
      rw [hr1snd] at hb ⊢
      cases b with
      | zero => exfalso; omega
      | succ b' =>
        have hstep := stepMulti_seqMultiMach_liftL_some M1 M2 m2Start
          (fun _ : Fin n => emptyWorkTape) c c' hs1
        dsimp only [runMultiClocked]
        rw [hstep]
        dsimp only
        have hb' : (runMultiClocked M1 m' c').2 + 1 +
            (runMultiClocked M2 k2 (emptyWorkCfg n m2Start (runMultiClocked M1 m' c').1.io)).2 ≤ b' := by
          omega
        rw [ih c' b' k2 h1 h2 hb']
        dsimp only
        exact Prod.ext rfl (by omega)

private theorem multiTapeTM0_handoff (q p : MultiTapeTM0) (x : List Bool) :
    MultiCfgEq
      (emptyWorkCfg q.numWork q.start
        (runMultiClocked p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)).1.io)
      (initMultiCfg q.numWork q.start (multiTapeRun p x).1) := by
  have hio := p.clean x
  dsimp only at hio
  exact ⟨rfl, hio, fun _ => CfgEq.rfl_of _⟩

private theorem seqMultiTapeTM0_run_eq (q p : MultiTapeTM0) (x : List Bool) :
    let mid := emptyWorkCfg q.numWork q.start
      (runMultiClocked p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)).1.io
    let fuelQ := q.fuel (multiTapeRun p x).1
    runMultiClocked (seqMultiMach p.mach q.mach q.start) (p.fuel x + 1 + fuelQ)
        (initMultiCfg (p.numWork + q.numWork) (2 * p.start) x) =
      (liftMultiR (runMultiClocked p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)).1.work
          (runMultiClocked q.mach fuelQ mid).1,
        (runMultiClocked p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)).2 + 1 +
          (runMultiClocked q.mach fuelQ mid).2) := by
  intro mid fuelQ
  have hmid : MultiCfgEq mid (initMultiCfg q.numWork q.start (multiTapeRun p x).1) :=
    multiTapeTM0_handoff q p x
  have hrc := runMultiClocked_congr q.mach fuelQ hmid
  have hhaltQ : stepMulti q.mach (runMultiClocked q.mach fuelQ mid).1 = none :=
    stepMulti_congr_none (MultiCfgEq.symm_of hrc.1) (q.halted (multiTapeRun p x).1)
  have hr1 := runMultiClocked_steps_le p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)
  have hsteps := runMultiClocked_steps_le q.mach fuelQ
    (initMultiCfg q.numWork q.start (multiTapeRun p x).1)
  have hseq := runMultiClocked_seqMultiMach_liftL p.mach q.mach q.start
    (p.fuel x) (initMultiCfg p.numWork p.start x)
    (p.fuel x + 1 + fuelQ) fuelQ
    (p.halted x) hhaltQ (by change _ + 1 + (runMultiClocked q.mach fuelQ mid).2 ≤ _; rw [hrc.2]; omega)
  rw [liftMultiL_init] at hseq
  exact hseq

def seqMultiTapeTM0 (q p : MultiTapeTM0) : MultiTapeTM0 where
  numWork := p.numWork + q.numWork
  start := 2 * p.start
  mach := seqMultiMach p.mach q.mach q.start
  fuel := fun x => p.fuel x + 1 + q.fuel (multiTapeRun p x).1
  halted := fun x => by
    change stepMulti (seqMultiMach p.mach q.mach q.start)
      (runMultiClocked (seqMultiMach p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (multiTapeRun p x).1)
        (initMultiCfg (p.numWork + q.numWork) (2 * p.start) x)).1 = none
    rw [seqMultiTapeTM0_run_eq q p x]
    dsimp only
    rw [stepMulti_seqMultiMach_liftR]
    have hmid := multiTapeTM0_handoff q p x
    have hrc := runMultiClocked_congr q.mach (q.fuel (multiTapeRun p x).1) hmid
    have hhalt := stepMulti_congr_none (MultiCfgEq.symm_of hrc.1) (q.halted (multiTapeRun p x).1)
    rw [hhalt]
  clean := fun x => by
    change let c := (runMultiClocked (seqMultiMach p.mach q.mach q.start)
        (p.fuel x + 1 + q.fuel (multiTapeRun p x).1)
        (initMultiCfg (p.numWork + q.numWork) (2 * p.start) x)).1.io
      CfgEq c (initWorkTape (decodeCfg c))
    rw [seqMultiTapeTM0_run_eq q p x]
    dsimp only
    have hmid := multiTapeTM0_handoff q p x
    have hrc := runMultiClocked_congr q.mach (q.fuel (multiTapeRun p x).1) hmid
    have hdec := decodeCfg_congr hrc.1.2.1
    have hqclean := q.clean (multiTapeRun p x).1
    dsimp only at hqclean
    have hfin := CfgEq.trans_of hrc.1.2.1 hqclean
    change CfgEq (runMultiClocked q.mach (q.fuel (multiTapeRun p x).1)
        (emptyWorkCfg q.numWork q.start
          (runMultiClocked p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)).1.io)).1.io
      (initWorkTape (decodeCfg _))
    rw [← hdec] at hfin
    exact hfin

theorem seqMultiTapeTM0_out (q p : MultiTapeTM0) (x : List Bool) :
    (multiTapeRun (seqMultiTapeTM0 q p) x).1 =
      (multiTapeRun q (multiTapeRun p x).1).1 := by
  change decodeCfg (runMultiClocked (seqMultiMach p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (multiTapeRun p x).1)
      (initMultiCfg (p.numWork + q.numWork) (2 * p.start) x)).1.io =
    (multiTapeRun q (multiTapeRun p x).1).1
  rw [seqMultiTapeTM0_run_eq q p x]
  dsimp only [liftMultiR]
  have hmid := multiTapeTM0_handoff q p x
  exact decodeCfg_congr (runMultiClocked_congr q.mach (q.fuel (multiTapeRun p x).1) hmid).1.2.1

theorem seqMultiTapeTM0_steps (q p : MultiTapeTM0) (x : List Bool) :
    (multiTapeRun (seqMultiTapeTM0 q p) x).2 =
      (multiTapeRun p x).2 + 1 + (multiTapeRun q (multiTapeRun p x).1).2 := by
  change (runMultiClocked (seqMultiMach p.mach q.mach q.start)
      (p.fuel x + 1 + q.fuel (multiTapeRun p x).1)
      (initMultiCfg (p.numWork + q.numWork) (2 * p.start) x)).2 =
    (multiTapeRun p x).2 + 1 + (multiTapeRun q (multiTapeRun p x).1).2
  rw [seqMultiTapeTM0_run_eq q p x]
  dsimp only
  have hmid := multiTapeTM0_handoff q p x
  have hsteps := (runMultiClocked_congr q.mach (q.fuel (multiTapeRun p x).1) hmid).2
  change _ + 1 + (runMultiClocked q.mach (q.fuel (multiTapeRun p x).1)
      (emptyWorkCfg q.numWork q.start
        (runMultiClocked p.mach (p.fuel x) (initMultiCfg p.numWork p.start x)).1.io)).2 = _
  rw [hsteps]
  rfl

def multiTapeTm0CostModel : CostModel where
  Prog := MultiTapeTM0
  run := multiTapeRun
  comp := seqMultiTapeTM0
  κ := 1
  comp_out := seqMultiTapeTM0_out
  comp_cost := fun q p x => by
    rw [seqMultiTapeTM0_steps q p x]
    omega
  size_law := fun p x => runMultiClocked_size_law p.mach p.start (p.fuel x) x

private def MultiCfgPrefixAgree {k : Nat} (n : Nat) (c1 c2 : MultiCfg k) : Prop :=
  c1.q = c2.q ∧ CfgPrefixAgree n c1.io c2.io ∧ ∀ i : Fin k, c1.work i = c2.work i

private theorem multiCfgPrefixAgree_mono_add {k : Nat} (n m : Nat) (c1 c2 : MultiCfg k)
    (h : MultiCfgPrefixAgree (n + m) c1 c2) : MultiCfgPrefixAgree m c1 c2 :=
  ⟨h.1, cfgPrefixAgree_mono_add n m c1.io c2.io h.2.1, h.2.2⟩

private theorem stepMulti_prefix_agree {k : Nat} (M : MultiMachine k) (n : Nat)
    (c1 c2 c1' : MultiCfg k)
    (hag : MultiCfgPrefixAgree (n + 1) c1 c2)
    (hs1 : stepMulti M c1 = some c1') :
    ∃ c2', stepMulti M c2 = some c2' ∧ MultiCfgPrefixAgree n c1' c2' := by
  rcases hag with ⟨hq, hagIo, hwork⟩
  have hhd : c1.io.head = c2.io.head := hagIo.2.1
  have hwh : (fun i => (c1.work i).head) = (fun i => (c2.work i).head) :=
    funext fun i => congrArg Cfg.head (hwork i)
  dsimp only [stepMulti] at hs1 ⊢
  cases hM : M c1.q c1.io.head (fun i => (c1.work i).head) with
  | none => rw [hM] at hs1; cases hs1
  | some trans =>
    rw [hM] at hs1
    rcases trans with ⟨q', ioOp, wOps⟩
    dsimp only at hs1
    cases hs1
    rw [← hq, ← hhd, ← hwh, hM]
    refine ⟨_, rfl, rfl, applyTapeOp_prefix_agree ioOp n c1.io c2.io hagIo, fun i => ?_⟩
    dsimp only
    rw [hwork i]

private theorem runMultiClocked_prefix_agree_none {k : Nat} (M : MultiMachine k)
    (n m f1 f2 : Nat) (c1 c2 : MultiCfg k)
    (hs1 : stepMulti M c1 = none)
    (hag : MultiCfgPrefixAgree (n + m) c1 c2) :
    MultiCfgPrefixAgree m (runMultiClocked M f1 c1).1 (runMultiClocked M f2 c2).1 := by
  have hwh : (fun i => (c1.work i).head) = (fun i => (c2.work i).head) :=
    funext fun i => congrArg Cfg.head (hag.2.2 i)
  have hs2 : stepMulti M c2 = none := by
    have hm1 : M c1.q c1.io.head (fun i => (c1.work i).head) = none :=
      (stepMulti_eq_none_iff M c1).mp hs1
    exact (stepMulti_eq_none_iff M c2).mpr (by rw [← hag.1, ← hag.2.1.2.1, ← hwh]; exact hm1)
  have r1eq : (runMultiClocked M f1 c1).1 = c1 := by
    cases f1 with
    | zero => rfl
    | succ _ => dsimp only [runMultiClocked]; rw [hs1]
  have r2eq : (runMultiClocked M f2 c2).1 = c2 := by
    cases f2 with
    | zero => rfl
    | succ _ => dsimp only [runMultiClocked]; rw [hs2]
  rw [r1eq, r2eq]
  exact multiCfgPrefixAgree_mono_add n m c1 c2 hag

private theorem runMultiClocked_prefix_agree {k : Nat} (M : MultiMachine k) (n : Nat) :
    ∀ (m f1 f2 : Nat) (c1 c2 : MultiCfg k),
      MultiCfgPrefixAgree (n + m) c1 c2 →
      stepMulti M (runMultiClocked M f1 c1).1 = none →
      stepMulti M (runMultiClocked M f2 c2).1 = none →
      (runMultiClocked M f1 c1).2 ≤ n →
      MultiCfgPrefixAgree m (runMultiClocked M f1 c1).1 (runMultiClocked M f2 c2).1 := by
  induction n with
  | zero =>
    intro m f1 f2 c1 c2 hag hhalt1 _ hle
    cases hs1 : stepMulti M c1 with
    | none => exact runMultiClocked_prefix_agree_none M 0 m f1 f2 c1 c2 hs1 hag
    | some _ =>
      cases f1 with
      | zero =>
        dsimp only [runMultiClocked] at hhalt1
        rw [hhalt1] at hs1
        cases hs1
      | succ _ =>
        dsimp only [runMultiClocked] at hle
        rw [hs1] at hle
        dsimp only at hle
        exact False.elim (Nat.not_succ_le_zero _ hle)
  | succ n' ih =>
    intro m f1 f2 c1 c2 hag hhalt1 hhalt2 hle
    cases hs1 : stepMulti M c1 with
    | none => exact runMultiClocked_prefix_agree_none M (n' + 1) m f1 f2 c1 c2 hs1 hag
    | some c1' =>
      cases f1 with
      | zero =>
        dsimp only [runMultiClocked] at hhalt1
        rw [hhalt1] at hs1
        cases hs1
      | succ f1' =>
        have hnm : n' + 1 + m = (n' + m) + 1 := by omega
        rw [hnm] at hag
        obtain ⟨c2', hs2, hag'⟩ := stepMulti_prefix_agree M (n' + m) c1 c2 c1' hag hs1
        cases f2 with
        | zero =>
          dsimp only [runMultiClocked] at hhalt2
          rw [hhalt2] at hs2
          cases hs2
        | succ f2' =>
          have hr1' : runMultiClocked M (f1' + 1) c1 =
              ((runMultiClocked M f1' c1').1, (runMultiClocked M f1' c1').2 + 1) := by
            dsimp only [runMultiClocked]; rw [hs1]
          have hr2' : runMultiClocked M (f2' + 1) c2 =
              ((runMultiClocked M f2' c2').1, (runMultiClocked M f2' c2').2 + 1) := by
            dsimp only [runMultiClocked]; rw [hs2]
          rw [hr1'] at hhalt1 hle ⊢
          rw [hr2'] at hhalt2 ⊢
          dsimp only at hhalt1 hhalt2 hle ⊢
          exact ih m f1' f2' c1' c2' hag' hhalt1 hhalt2 (by omega)

theorem multiTape_no_const_budget_decides_allTrue :
    ¬ ∃ (p : multiTapeTm0CostModel.Prog) (C : Nat),
      Decides multiTapeTm0CostModel p allTrue ∧
        ∀ x : List Bool, multiTapeTm0CostModel.steps p x ≤ C := by
  rintro ⟨p, C, hdec, hbound⟩
  let x1 : List Bool := List.replicate (C + 2) true
  let x2 : List Bool := List.replicate (C + 2) true ++ [false]
  have hx1_true : allTrue x1 := allTrue_replicate (C + 2)
  have hx2_false : ¬ allTrue x2 := not_allTrue_append_false (List.replicate (C + 2) true)
  have hout1 : multiTapeTm0CostModel.out p x1 = [true] := (hdec x1).mp hx1_true
  have hout2_ne : multiTapeTm0CostModel.out p x2 ≠ [true] := fun h => hx2_false ((hdec x2).mpr h)
  let c1 := initMultiCfg p.numWork p.start x1
  let c2 := initMultiCfg p.numWork p.start x2
  have hx1_eq : x1 = true :: List.replicate (C + 1) true := rfl
  have hx2_eq : x2 = true :: (List.replicate (C + 1) true ++ [false]) := rfl
  have hag_init : MultiCfgPrefixAgree (C + 1) c1 c2 := by
    refine ⟨rfl, ?_, fun _ => rfl⟩
    dsimp only [c1, c2, initMultiCfg]
    rw [hx1_eq, hx2_eq]
    refine ⟨rfl, rfl, rfl, ?_⟩
    dsimp only [initWorkTape]
    rw [encodeRight_append]
    have hlen : (encodeRight (List.replicate (C + 1) true)).length = C + 1 := by
      rw [encodeRight_length, List.length_replicate]
    have ht1 : (encodeRight (List.replicate (C + 1) true)).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := @List.take_length TmCell (encodeRight (List.replicate (C + 1) true))
      rw [hlen] at ht
      exact ht
    have ht2 : (encodeRight (List.replicate (C + 1) true) ++ encodeRight [false]).take (C + 1) =
        encodeRight (List.replicate (C + 1) true) := by
      have ht := list_take_append_left (encodeRight (List.replicate (C + 1) true)) (encodeRight [false])
      rw [hlen] at ht
      exact ht
    exact ht1.trans ht2.symm
  let fin1 := (runMultiClocked p.mach (p.fuel x1) c1).1
  let fin2 := (runMultiClocked p.mach (p.fuel x2) c2).1
  have hag_fin : MultiCfgPrefixAgree 1 fin1 fin2 :=
    runMultiClocked_prefix_agree p.mach C 1 (p.fuel x1) (p.fuel x2) c1 c2
      hag_init (p.halted x1) (p.halted x2) (hbound x1)
  have hhd : fin1.io.head = fin2.io.head := hag_fin.2.1.2.1
  have hrgt : fin1.io.right.take 1 = fin2.io.right.take 1 := hag_fin.2.1.2.2.2
  have hclean1 : CfgEq fin1.io (initWorkTape [true]) := by
    have hc1 := p.clean x1
    change CfgEq fin1.io (initWorkTape (decodeCfg fin1.io)) at hc1
    have hdec1 : decodeCfg fin1.io = [true] := hout1
    rw [hdec1] at hc1
    exact hc1
  have hhd1 : fin1.io.head = some true := hclean1.2.1
  have hbr1 : BlankEq fin1.io.right [] := hclean1.2.2.2
  have hhdR1 : fin1.io.right.headD (default : TmCell) = none := hbr1.headD_tail.1
  have hhd2 : fin2.io.head = some true := by rw [← hhd]; exact hhd1
  have hread2 : readBits fin2.io.right = [] := by
    cases hr2eq : fin2.io.right with
    | nil => rfl
    | cons _ _ =>
      rw [hr2eq] at hrgt
      dsimp only [List.take] at hrgt
      cases hr1eq : fin1.io.right with
      | nil =>
        rw [hr1eq] at hrgt
        dsimp only [List.take] at hrgt
        cases hrgt
      | cons c1cell _ =>
        rw [hr1eq] at hrgt hhdR1
        dsimp only [List.take] at hrgt
        have hc1none : c1cell = none := hhdR1
        rw [hc1none] at hrgt
        injection hrgt with hc2
        rw [← hc2]
        rfl
  have hdec2 : decodeCfg fin2.io = [true] := by
    dsimp only [decodeCfg]
    rw [hhd2, hread2]
  exact hout2_ne hdec2

theorem no_stepOnlySimulation_fnModel_to_multiTape :
    ¬ Nonempty (StepOnlySimulation fnModel multiTapeTm0CostModel) := by
  rintro ⟨sim⟩
  obtain ⟨e, hdec, hsteps⟩ := fnModel_allTrue_const_budget
  apply multiTape_no_const_budget_decides_allTrue
  refine ⟨sim.compile e, sim.overhead_c * 2 ^ sim.overhead_k, fun w => ?_, fun w => ?_⟩
  · rw [hdec w, sim.compile_out e w]
  · have hs := sim.compile_steps e w
    rw [hsteps w] at hs
    exact hs

private def forgetQ (c : Cfg TmCell Nat) : WorkTape where
  q := ()
  head := c.head
  left := c.left
  right := c.right

private def liftMultiCfg0 (c : Cfg TmCell Nat) : MultiCfg 0 where
  q := c.q
  io := forgetQ c
  work := Fin.elim0

def blankCleanToMultiMach (M : Machine TmCell Nat) : MultiMachine 0 :=
  fun q ioHd _ =>
    match M q ioHd with
    | none => none
    | some (q', st) => some (q', some st, Fin.elim0)

private theorem liftMultiCfg0_init (q0 : Nat) (x : List Bool) :
    liftMultiCfg0 (initCfg q0 x) = initMultiCfg 0 q0 x := by
  have hw : (liftMultiCfg0 (initCfg q0 x)).work = (initMultiCfg 0 q0 x).work :=
    funext fun i => i.elim0
  cases x with
  | nil =>
    dsimp only [liftMultiCfg0, initMultiCfg, initCfg, forgetQ, initWorkTape] at hw ⊢
    rw [hw]
  | cons _ _ =>
    dsimp only [liftMultiCfg0, initMultiCfg, initCfg, forgetQ, initWorkTape] at hw ⊢
    rw [hw]

private theorem stepMulti_blankCleanToMulti (M : Machine TmCell Nat) (c : Cfg TmCell Nat) :
    stepMulti (blankCleanToMultiMach M) (liftMultiCfg0 c) =
      match step M c with
      | none => none
      | some c' => some (liftMultiCfg0 c') := by
  dsimp only [stepMulti, blankCleanToMultiMach, step, liftMultiCfg0, forgetQ]
  cases M c.q c.head with
  | none => rfl
  | some trans =>
    rcases trans with ⟨q', stmt⟩
    have hw : (fun i : Fin 0 => applyTapeOp (Fin.elim0 i) (Fin.elim0 i)) = Fin.elim0 :=
      funext fun i => i.elim0
    cases stmt with
    | write b =>
      dsimp only [applyTapeOp, step, singleTapeMach]
      congr 1; exact congrArg (MultiCfg.mk q' _) hw
    | moveRight =>
      dsimp only [applyTapeOp, step, singleTapeMach]
      congr 1; exact congrArg (MultiCfg.mk q' _) hw
    | moveLeft =>
      dsimp only [applyTapeOp, step, singleTapeMach]
      congr 1; exact congrArg (MultiCfg.mk q' _) hw

private theorem runMultiClocked_blankCleanToMulti (M : Machine TmCell Nat) :
    ∀ (k : Nat) (c : Cfg TmCell Nat),
      runMultiClocked (blankCleanToMultiMach M) k (liftMultiCfg0 c) =
        let res := runClocked M k c
        (liftMultiCfg0 res.1, res.2)
  | 0, _ => rfl
  | k + 1, c => by
    simp only [runMultiClocked, runClocked, stepMulti_blankCleanToMulti]
    cases step M c with
    | none => rfl
    | some c' =>
      simp only [runMultiClocked_blankCleanToMulti M k c']

def BlankCleanTM0.toMultiTape (p : BlankCleanTM0) : MultiTapeTM0 where
  numWork := 0
  start := p.start
  mach := blankCleanToMultiMach p.mach
  fuel := p.fuel
  halted := fun x => by
    change stepMulti (blankCleanToMultiMach p.mach)
      (runMultiClocked (blankCleanToMultiMach p.mach) (p.fuel x)
        (initMultiCfg 0 p.start x)).1 = none
    rw [← liftMultiCfg0_init, runMultiClocked_blankCleanToMulti, stepMulti_blankCleanToMulti,
      p.halted x]
  clean := fun x => by
    change let c := (runMultiClocked (blankCleanToMultiMach p.mach) (p.fuel x)
        (initMultiCfg 0 p.start x)).1.io
      CfgEq c (initWorkTape (decodeCfg c))
    rw [← liftMultiCfg0_init, runMultiClocked_blankCleanToMulti]
    dsimp only [liftMultiCfg0]
    have hclean := p.clean x
    dsimp only at hclean
    have hfg : CfgEq (forgetQ (runClocked p.mach (p.fuel x) (initCfg p.start x)).1)
        (forgetQ (initCfg (runClocked p.mach (p.fuel x) (initCfg p.start x)).1.q
          (decodeCfg (runClocked p.mach (p.fuel x) (initCfg p.start x)).1))) :=
      ⟨rfl, hclean.2.1, hclean.2.2.1, hclean.2.2.2⟩
    have hinit : ∀ q0 (w : List Bool), forgetQ (initCfg q0 w) = initWorkTape w := by
      intro _ w; cases w <;> rfl
    rw [hinit] at hfg
    exact hfg

def blankCleanToMultiTapePolySimulation :
    PolySimulation blankCleanTm0CostModel multiTapeTm0CostModel where
  compile := BlankCleanTM0.toMultiTape
  compile_out := fun p x => by
    change (multiTapeRun p.toMultiTape x).1 = (blankCleanRun p x).1
    dsimp only [multiTapeRun, blankCleanRun, BlankCleanTM0.toMultiTape]
    rw [← liftMultiCfg0_init, runMultiClocked_blankCleanToMulti]
    rfl
  overhead_c := 1
  overhead_k := 1
  compile_steps := fun p x => by
    change (multiTapeRun p.toMultiTape x).2 ≤
      1 * ((blankCleanRun p x).2 + x.length + 1) ^ 1
    dsimp only [multiTapeRun, blankCleanRun, BlankCleanTM0.toMultiTape]
    rw [← liftMultiCfg0_init, runMultiClocked_blankCleanToMulti, Nat.pow_one, Nat.one_mul]
    dsimp only
    omega

theorem allTrue_inP_multiTape : InP multiTapeTm0CostModel allTrue :=
  inP_of_polySimulation blankCleanToMultiTapePolySimulation allTrue_inP_blankCleanTm0

private def finZero : Fin 1 := ⟨0, Nat.zero_lt_one⟩
private def noWork : Fin 1 → Option (Stmt TmCell) := fun _ => none
private def oneWork (s : Stmt TmCell) : Fin 1 → Option (Stmt TmCell) := fun _ => some s

def fstMultiMach : MultiMachine 1 := fun q ioHd wh =>
  match q, ioHd, wh finZero with
  | 0, none, _ => some (7, none, oneWork .moveLeft)
  | 0, some false, _ => some (1, some (.write none), noWork)
  | 0, some true, _ => some (3, some (.write none), noWork)
  | 1, _, _ => some (2, some .moveRight, noWork)
  | 2, none, _ => some (7, none, oneWork .moveLeft)
  | 2, some false, _ => some (5, some (.write none), oneWork (.write (some false)))
  | 2, some true, _ => some (6, some (.write none), noWork)
  | 3, _, _ => some (4, some .moveRight, noWork)
  | 4, none, _ => some (7, none, oneWork .moveLeft)
  | 4, some true, _ => some (5, some (.write none), oneWork (.write (some true)))
  | 4, some false, _ => some (6, some (.write none), noWork)
  | 5, _, _ => some (0, some .moveRight, oneWork .moveRight)
  | 6, _, _ => some (8, some .moveRight, noWork)
  | 8, some _, _ => some (6, some (.write none), noWork)
  | 8, none, _ => some (7, none, oneWork .moveLeft)
  | 7, _, some b => some (9, some (.write (some b)), noWork)
  | 7, _, none => some (10, some .moveRight, noWork)
  | 9, _, _ => some (7, some .moveLeft, oneWork .moveLeft)
  | _, _, _ => none

private def mkWork1 (w : WorkTape) : Fin 1 → WorkTape := fun _ => w

private theorem replicate_none_headD (K : Nat) :
    (List.replicate K (none : TmCell)).headD none = none := by
  cases K <;> rfl

private theorem replicate_none_tail (K : Nat) :
    (List.replicate K (none : TmCell)).tail = List.replicate (K - 1) none := by
  cases K <;> rfl

private theorem encodeRight_headD_tail :
    ∀ w : List Bool,
      ((encodeRight w).headD none = (initWorkTape w).head ∧
       (encodeRight w).tail = (initWorkTape w).right)
  | [] => ⟨rfl, rfl⟩
  | _ :: _ => ⟨rfl, rfl⟩

private theorem fstMultiMach_copyBack :
    ∀ (rem acc : List Bool) (K : Nat) (wRight : List TmCell) (fuel : Nat),
      2 * rem.length + 1 ≤ fuel →
      ∃ K' w' steps,
        runMultiClocked fstMultiMach fuel
            { q := 7
              io := Cfg.mk () none (List.replicate K none) (encodeRight acc)
              work := mkWork1 (Cfg.mk () ((encodeRight rem).headD none) (encodeRight rem).tail wRight) } =
          ({ q := 10
             io := Cfg.mk () (initWorkTape (rem.reverse ++ acc)).head
               (List.replicate K' none)
               (initWorkTape (rem.reverse ++ acc)).right
             work := mkWork1 w' },
           steps) ∧
        steps = 2 * rem.length + 1
  | [], acc, K, wRight, fuel, hfuel => by
    cases fuel with
    | zero => exfalso; omega
    | succ fuel' =>
      let w0 : WorkTape := { q := (), head := none, left := [], right := wRight }
      let finIo : WorkTape :=
        { q := (), head := (encodeRight acc).headD none,
          left := none :: List.replicate K none, right := (encodeRight acc).tail }
      have hs1 : stepMulti fstMultiMach
          { q := 7
            io := Cfg.mk () none (List.replicate K none) (encodeRight acc)
            work := mkWork1 w0 } =
          some { q := 10, io := finIo, work := mkWork1 w0 } := rfl
      have hhalt : stepMulti fstMultiMach { q := 10, io := finIo, work := mkWork1 w0 } = none := rfl
      have hr0 : runMultiClocked fstMultiMach fuel' { q := 10, io := finIo, work := mkWork1 w0 } =
          ({ q := 10, io := finIo, work := mkWork1 w0 }, 0) := by
        cases fuel' with
        | zero => rfl
        | succ _ => dsimp only [runMultiClocked]; rw [hhalt]
      have hrun : runMultiClocked fstMultiMach (fuel' + 1)
          { q := 7
            io := Cfg.mk () none (List.replicate K none) (encodeRight acc)
            work := mkWork1 (Cfg.mk () ((encodeRight []).headD none) (encodeRight []).tail wRight) } =
          ({ q := 10, io := finIo, work := mkWork1 w0 }, 1) := by
        dsimp only [encodeRight, List.headD, List.tail]
        dsimp only [runMultiClocked]
        rw [hs1]
        dsimp only
        rw [hr0]
      have hht := encodeRight_headD_tail acc
      refine ⟨K + 1, w0, 1, ?_, rfl⟩
      rw [hrun]
      have hl : (none :: List.replicate K (none : TmCell)) = List.replicate (K + 1) none :=
        List.replicate_succ.symm
      dsimp only [finIo, List.reverse_nil, List.nil_append]
      rw [hl, hht.1, hht.2]
  | r :: rs, acc, K, wRight, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · let c0 : MultiCfg 1 :=
        { q := 7
          io := Cfg.mk () none (List.replicate K none) (encodeRight acc)
          work := mkWork1 (Cfg.mk () (some r) (encodeRight rs) wRight) }
      let c1 : MultiCfg 1 :=
        { q := 9
          io := Cfg.mk () (some r) (List.replicate K none) (encodeRight acc)
          work := mkWork1 (Cfg.mk () (some r) (encodeRight rs) wRight) }
      let c2 : MultiCfg 1 :=
        { q := 7
          io := Cfg.mk () none (List.replicate (K - 1) none) (encodeRight (r :: acc))
          work := mkWork1 (Cfg.mk () ((encodeRight rs).headD none) (encodeRight rs).tail (some r :: wRight)) }
      have hs1 : stepMulti fstMultiMach c0 = some c1 := rfl
      have hs2 : stepMulti fstMultiMach c1 = some c2 := by
        have hdef : (default : TmCell) = none := rfl
        dsimp only [stepMulti, fstMultiMach, c1, c2, mkWork1, finZero, oneWork, applyTapeOp, step,
          singleTapeMach, encodeRight]
        simp only [hdef, replicate_none_headD, replicate_none_tail]
        rfl
      obtain ⟨K', w', subSteps, hsub, hsubSteps⟩ :=
        fstMultiMach_copyBack rs (r :: acc) (K - 1) (some r :: wRight) fuel'
          (by dsimp only [List.length_cons] at hfuel; omega)
      refine ⟨K', w', subSteps + 2, ?_, by dsimp only [List.length_cons]; omega⟩
      change runMultiClocked fstMultiMach (fuel' + 2) c0 = _
      have hrun : runMultiClocked fstMultiMach (fuel' + 2) c0 =
          ((runMultiClocked fstMultiMach fuel' c2).1,
            (runMultiClocked fstMultiMach fuel' c2).2 + 2) := by
        dsimp only [runMultiClocked]
        rw [hs1]
        dsimp only [runMultiClocked]
        rw [hs2]
      rw [hrun, hsub]
      have hrev : (r :: rs).reverse ++ acc = rs.reverse ++ (r :: acc) := by
        rw [List.reverse_cons, List.append_assoc]; rfl
      rw [hrev]

private theorem fstMultiMach_eraseTail :
    ∀ (tail rev : List Bool) (K fuel : Nat),
      2 * tail.length + 2 + (2 * rev.length + 1) ≤ fuel →
      ∃ K' w' steps,
        runMultiClocked fstMultiMach fuel
            { q := 6
              io := Cfg.mk () none (List.replicate K none) (encodeRight tail)
              work := mkWork1 (Cfg.mk () none (encodeRight rev) []) } =
          ({ q := 10
             io := Cfg.mk () (initWorkTape rev.reverse).head
               (List.replicate K' none)
               (initWorkTape rev.reverse).right
             work := mkWork1 w' },
           steps) ∧
        steps ≤ 2 * tail.length + 2 * rev.length + 3
  | [], rev, K, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; dsimp only [List.length_nil] at hfuel; omega
    · exfalso; dsimp only [List.length_nil] at hfuel; omega
    · let c0 : MultiCfg 1 :=
        { q := 6
          io := Cfg.mk () none (List.replicate K none) []
          work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
      let c1 : MultiCfg 1 :=
        { q := 8
          io := Cfg.mk () none (List.replicate (K + 1) none) []
          work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
      let c2 : MultiCfg 1 :=
        { q := 7
          io := Cfg.mk () none (List.replicate (K + 1) none) (encodeRight [])
          work := mkWork1 (Cfg.mk () ((encodeRight rev).headD none) (encodeRight rev).tail [none]) }
      have hs1 : stepMulti fstMultiMach c0 = some c1 := by
        dsimp only [stepMulti, fstMultiMach, c0, c1, mkWork1, finZero, noWork, applyTapeOp, step,
          singleTapeMach]
        have hl : (none :: List.replicate K (none : TmCell)) = List.replicate (K + 1) none :=
          List.replicate_succ.symm
        rw [hl]
        rfl
      have hs2 : stepMulti fstMultiMach c1 = some c2 := rfl
      obtain ⟨K', w', subSteps, hsub, hsubSteps⟩ :=
        fstMultiMach_copyBack rev [] (K + 1) [none] fuel'
          (by dsimp only [List.length_nil] at hfuel; omega)
      refine ⟨K', w', subSteps + 2, ?_, by dsimp only [List.length_nil]; omega⟩
      have hrun : runMultiClocked fstMultiMach (fuel' + 2) c0 =
          ((runMultiClocked fstMultiMach fuel' c2).1,
            (runMultiClocked fstMultiMach fuel' c2).2 + 2) := by
        dsimp only [runMultiClocked]
        rw [hs1]
        dsimp only [runMultiClocked]
        rw [hs2]
      change runMultiClocked fstMultiMach (fuel' + 2) c0 = _
      rw [hrun, hsub]
      rw [List.append_nil]
  | b :: bs, rev, K, fuel, hfuel => by
    rcases fuel with _ | _ | fuel'
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · exfalso; dsimp only [List.length_cons] at hfuel; omega
    · let c0 : MultiCfg 1 :=
        { q := 6
          io := Cfg.mk () none (List.replicate K none) (encodeRight (b :: bs))
          work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
      let c1 : MultiCfg 1 :=
        { q := 8
          io := Cfg.mk () (some b) (List.replicate (K + 1) none) (encodeRight bs)
          work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
      let c2 : MultiCfg 1 :=
        { q := 6
          io := Cfg.mk () none (List.replicate (K + 1) none) (encodeRight bs)
          work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
      have hs1 : stepMulti fstMultiMach c0 = some c1 := by
        dsimp only [stepMulti, fstMultiMach, c0, c1, mkWork1, finZero, noWork, applyTapeOp, step,
          singleTapeMach, encodeRight]
        have hl : (none :: List.replicate K (none : TmCell)) = List.replicate (K + 1) none :=
          List.replicate_succ.symm
        rw [hl]
        rfl
      have hs2 : stepMulti fstMultiMach c1 = some c2 := rfl
      obtain ⟨K', w', subSteps, hsub, hsubSteps⟩ :=
        fstMultiMach_eraseTail bs rev (K + 1) fuel'
          (by dsimp only [List.length_cons] at hfuel; omega)
      refine ⟨K', w', subSteps + 2, ?_, by dsimp only [List.length_cons]; omega⟩
      have hrun : runMultiClocked fstMultiMach (fuel' + 2) c0 =
          ((runMultiClocked fstMultiMach fuel' c2).1,
            (runMultiClocked fstMultiMach fuel' c2).2 + 2) := by
        dsimp only [runMultiClocked]
        rw [hs1]
        dsimp only [runMultiClocked]
        rw [hs2]
      change runMultiClocked fstMultiMach (fuel' + 2) c0 = _
      rw [hrun, hsub]

private theorem fstMultiMach_scan (rest rev : List Bool) (K fuel : Nat)
    (hfuel : 3 * rest.length + 2 * rev.length + 2 ≤ fuel) :
    ∃ K' w' steps,
      runMultiClocked fstMultiMach fuel
          { q := 0
            io := Cfg.mk () (initWorkTape rest).head (List.replicate K none) (initWorkTape rest).right
            work := mkWork1 (Cfg.mk () none (encodeRight rev) []) } =
        ({ q := 10
           io := Cfg.mk () (initWorkTape (rev.reverse ++ (dec rest).1)).head
             (List.replicate K' none)
             (initWorkTape (rev.reverse ++ (dec rest).1)).right
           work := mkWork1 w' },
         steps) ∧
      steps ≤ 3 * rest.length + 2 * rev.length + 2 := by
  match rest with
  | [] =>
    cases fuel with
    | zero => exfalso; omega
    | succ fuel' =>
      let c0 : MultiCfg 1 :=
        { q := 0
          io := Cfg.mk () none (List.replicate K none) []
          work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
      let c1 : MultiCfg 1 :=
        { q := 7
          io := Cfg.mk () none (List.replicate K none) (encodeRight [])
          work := mkWork1 (Cfg.mk () ((encodeRight rev).headD none) (encodeRight rev).tail [none]) }
      have hs1 : stepMulti fstMultiMach c0 = some c1 := rfl
      obtain ⟨K', w', subSteps, hsub, hsubSteps⟩ :=
        fstMultiMach_copyBack rev [] K [none] fuel' (by dsimp only [List.length_nil] at hfuel; omega)
      refine ⟨K', w', subSteps + 1, ?_, by dsimp only [List.length_nil]; omega⟩
      have hrun : runMultiClocked fstMultiMach (fuel' + 1) c0 =
          ((runMultiClocked fstMultiMach fuel' c1).1,
            (runMultiClocked fstMultiMach fuel' c1).2 + 1) := by
        dsimp only [runMultiClocked]; rw [hs1]
      change runMultiClocked fstMultiMach (fuel' + 1) c0 = _
      rw [hrun, hsub]
      rfl
  | [a] =>
    rcases fuel with _ | _ | _ | fuel'
    · exfalso; dsimp only [List.length_cons, List.length_nil] at hfuel; omega
    · exfalso; dsimp only [List.length_cons, List.length_nil] at hfuel; omega
    · exfalso; dsimp only [List.length_cons, List.length_nil] at hfuel; omega
    · let c0 : MultiCfg 1 :=
        { q := 0
          io := Cfg.mk () (some a) (List.replicate K none) []
          work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
      let c3 : MultiCfg 1 :=
        { q := 7
          io := Cfg.mk () none (List.replicate (K + 1) none) (encodeRight [])
          work := mkWork1 (Cfg.mk () ((encodeRight rev).headD none) (encodeRight rev).tail [none]) }
      have hs123 : ∃ c1 c2,
          stepMulti fstMultiMach c0 = some c1 ∧
          stepMulti fstMultiMach c1 = some c2 ∧
          stepMulti fstMultiMach c2 = some c3 := by
        have hl : (none :: List.replicate K (none : TmCell)) = List.replicate (K + 1) none :=
          List.replicate_succ.symm
        cases a
        · refine ⟨_, _, rfl, rfl, ?_⟩
          dsimp only [stepMulti, fstMultiMach, c0, mkWork1, finZero, oneWork, noWork, applyTapeOp,
            step, singleTapeMach, encodeRight]
          rw [hl]
          rfl
        · refine ⟨_, _, rfl, rfl, ?_⟩
          dsimp only [stepMulti, fstMultiMach, c0, mkWork1, finZero, oneWork, noWork, applyTapeOp,
            step, singleTapeMach, encodeRight]
          rw [hl]
          rfl
      obtain ⟨c1, c2, hs1, hs2, hs3⟩ := hs123
      obtain ⟨K', w', subSteps, hsub, hsubSteps⟩ :=
        fstMultiMach_copyBack rev [] (K + 1) [none] fuel'
          (by dsimp only [List.length_cons, List.length_nil] at hfuel; omega)
      refine ⟨K', w', subSteps + 3, ?_, by dsimp only [List.length_cons, List.length_nil]; omega⟩
      have hrun : runMultiClocked fstMultiMach (fuel' + 3) c0 =
          ((runMultiClocked fstMultiMach fuel' c3).1,
            (runMultiClocked fstMultiMach fuel' c3).2 + 3) := by
        dsimp only [runMultiClocked]; rw [hs1]
        dsimp only [runMultiClocked]; rw [hs2]
        dsimp only [runMultiClocked]; rw [hs3]
      change runMultiClocked fstMultiMach (fuel' + 3) c0 = _
      rw [hrun, hsub]
      rfl
  | a :: b :: tail =>
    by_cases hab : a = b
    · subst hab
      rcases fuel with _ | _ | _ | _ | fuel'
      · exfalso; dsimp only [List.length_cons] at hfuel; omega
      · exfalso; dsimp only [List.length_cons] at hfuel; omega
      · exfalso; dsimp only [List.length_cons] at hfuel; omega
      · exfalso; dsimp only [List.length_cons] at hfuel; omega
      · let c0 : MultiCfg 1 :=
          { q := 0
            io := Cfg.mk () (some a) (List.replicate K none) (encodeRight (a :: tail))
            work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
        let c4 : MultiCfg 1 :=
          { q := 0
            io := Cfg.mk () (initWorkTape tail).head (List.replicate (K + 2) none) (initWorkTape tail).right
            work := mkWork1 (Cfg.mk () none (encodeRight (a :: rev)) []) }
        have hs1234 : ∃ c1 c2 c3,
            stepMulti fstMultiMach c0 = some c1 ∧
            stepMulti fstMultiMach c1 = some c2 ∧
            stepMulti fstMultiMach c2 = some c3 ∧
            stepMulti fstMultiMach c3 = some c4 := by
          have hl2 : (none :: none :: List.replicate K (none : TmCell)) =
              List.replicate (K + 2) none := by
            rw [← List.replicate_succ, ← List.replicate_succ]
          have hconsTail : ∀ (c : TmCell) (xs : List TmCell), (c :: xs).tail = xs := fun _ _ => rfl
          have hht := encodeRight_headD_tail tail
          have hdef : (default : TmCell) = none := rfl
          cases a
          · refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
            dsimp only [stepMulti, fstMultiMach, c0, c4, mkWork1, finZero, oneWork, noWork,
              applyTapeOp, step, singleTapeMach, encodeRight]
            simp only [hdef, hl2, hconsTail, hht.1, hht.2]
            rfl
          · refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
            dsimp only [stepMulti, fstMultiMach, c0, c4, mkWork1, finZero, oneWork, noWork,
              applyTapeOp, step, singleTapeMach, encodeRight]
            simp only [hdef, hl2, hconsTail, hht.1, hht.2]
            rfl
        obtain ⟨c1, c2, c3, hs1, hs2, hs3, hs4⟩ := hs1234
        obtain ⟨K', w', subSteps, hsub, hsubSteps⟩ :=
          fstMultiMach_scan tail (a :: rev) (K + 2) fuel'
            (by dsimp only [List.length_cons] at hfuel ⊢; omega)
        refine ⟨K', w', subSteps + 4, ?_, by dsimp only [List.length_cons] at hsubSteps ⊢; omega⟩
        have hrun : runMultiClocked fstMultiMach (fuel' + 4) c0 =
            ((runMultiClocked fstMultiMach fuel' c4).1,
              (runMultiClocked fstMultiMach fuel' c4).2 + 4) := by
          dsimp only [runMultiClocked]; rw [hs1]
          dsimp only [runMultiClocked]; rw [hs2]
          dsimp only [runMultiClocked]; rw [hs3]
          dsimp only [runMultiClocked]; rw [hs4]
        change runMultiClocked fstMultiMach (fuel' + 4) c0 = _
        rw [hrun, hsub]
        have hdec : rev.reverse ++ (dec (a :: a :: tail)).1 =
            (a :: rev).reverse ++ (dec tail).1 := by
          dsimp only [dec]
          rw [if_pos rfl, List.reverse_cons, List.append_assoc]
          rfl
        rw [hdec]
    · rcases fuel with _ | _ | _ | fuel'
      · exfalso; dsimp only [List.length_cons] at hfuel; omega
      · exfalso; dsimp only [List.length_cons] at hfuel; omega
      · exfalso; dsimp only [List.length_cons] at hfuel; omega
      · let c0 : MultiCfg 1 :=
          { q := 0
            io := Cfg.mk () (some a) (List.replicate K none) (encodeRight (b :: tail))
            work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
        let c3 : MultiCfg 1 :=
          { q := 6
            io := Cfg.mk () none (List.replicate (K + 1) none) (encodeRight tail)
            work := mkWork1 (Cfg.mk () none (encodeRight rev) []) }
        have hs123 : ∃ c1 c2,
            stepMulti fstMultiMach c0 = some c1 ∧
            stepMulti fstMultiMach c1 = some c2 ∧
            stepMulti fstMultiMach c2 = some c3 := by
          have hl : (none :: List.replicate K (none : TmCell)) = List.replicate (K + 1) none :=
            List.replicate_succ.symm
          cases a <;> cases b
          · exact absurd rfl hab
          · refine ⟨_, _, rfl, rfl, ?_⟩
            dsimp only [stepMulti, fstMultiMach, c0, c3, mkWork1, finZero, noWork, applyTapeOp,
              step, singleTapeMach, encodeRight]
            rw [hl]
            rfl
          · refine ⟨_, _, rfl, rfl, ?_⟩
            dsimp only [stepMulti, fstMultiMach, c0, c3, mkWork1, finZero, noWork, applyTapeOp,
              step, singleTapeMach, encodeRight]
            rw [hl]
            rfl
          · exact absurd rfl hab
        obtain ⟨c1, c2, hs1, hs2, hs3⟩ := hs123
        obtain ⟨K', w', subSteps, hsub, hsubSteps⟩ :=
          fstMultiMach_eraseTail tail rev (K + 1) fuel'
            (by dsimp only [List.length_cons] at hfuel; omega)
        refine ⟨K', w', subSteps + 3, ?_, by dsimp only [List.length_cons]; omega⟩
        have hrun : runMultiClocked fstMultiMach (fuel' + 3) c0 =
            ((runMultiClocked fstMultiMach fuel' c3).1,
              (runMultiClocked fstMultiMach fuel' c3).2 + 3) := by
          dsimp only [runMultiClocked]; rw [hs1]
          dsimp only [runMultiClocked]; rw [hs2]
          dsimp only [runMultiClocked]; rw [hs3]
        change runMultiClocked fstMultiMach (fuel' + 3) c0 = _
        rw [hrun, hsub]
        have hdec : (dec (a :: b :: tail)).1 = [] := by
          dsimp only [dec]; rw [if_neg hab]
        rw [hdec, List.append_nil]
termination_by rest.length

private theorem fstMultiMach_init_eq (w : List Bool) :
    ({ q := 0
       io := Cfg.mk () (initWorkTape w).head (List.replicate 0 none) (initWorkTape w).right
       work := mkWork1 (Cfg.mk () none (encodeRight []) []) } :
        MultiCfg 1) =
      initMultiCfg 1 0 w := by
  have hw : mkWork1 (Cfg.mk () (none : TmCell) (encodeRight []) ([] : List TmCell)) =
      (fun _ : Fin 1 => emptyWorkTape) := by
    funext _; rfl
  have hio : Cfg.mk () (initWorkTape w).head (List.replicate 0 (none : TmCell)) (initWorkTape w).right =
      initWorkTape w := by
    cases w <;> rfl
  dsimp only [initMultiCfg]
  rw [hio, hw]

def fstMultiTapeTM0 : MultiTapeTM0 where
  numWork := 1
  start := 0
  mach := fstMultiMach
  fuel := fun w => 3 * w.length + 2
  halted := fun w => by
    obtain ⟨K', w', _, hrun, _⟩ :=
      fstMultiMach_scan w [] 0 (3 * w.length + 2) (by dsimp only [List.length_nil]; omega)
    rw [fstMultiMach_init_eq w] at hrun
    change stepMulti fstMultiMach (runMultiClocked fstMultiMach (3 * w.length + 2) (initMultiCfg 1 0 w)).1 = none
    rw [hrun]
    rfl
  clean := fun w => by
    obtain ⟨K', w', _, hrun, _⟩ :=
      fstMultiMach_scan w [] 0 (3 * w.length + 2) (by dsimp only [List.length_nil]; omega)
    rw [fstMultiMach_init_eq w] at hrun
    change let c := (runMultiClocked fstMultiMach (3 * w.length + 2) (initMultiCfg 1 0 w)).1.io
      CfgEq c (initWorkTape (decodeCfg c))
    rw [hrun]
    dsimp only [List.reverse_nil, List.nil_append]
    have hdec : decodeCfg
        (Cfg.mk () (initWorkTape (dec w).1).head (List.replicate K' none)
          (initWorkTape (dec w).1).right) = (dec w).1 := by
      cases hd : (dec w).1 with
      | nil => rfl
      | cons b bs =>
        dsimp only [initWorkTape, decodeCfg]
        rw [readBits_encodeRight]
    have hleft : (initWorkTape (dec w).1).left = [] := by cases (dec w).1 <;> rfl
    rw [hdec]
    exact ⟨rfl, rfl, by rw [hleft]; exact blankEq_replicate_none_nil K', BlankEq.rfl_of _⟩

theorem fstMultiTapeTM0_out (w : List Bool) :
    multiTapeTm0CostModel.out fstMultiTapeTM0 w = (dec w).1 := by
  obtain ⟨K', w', _, hrun, _⟩ :=
    fstMultiMach_scan w [] 0 (3 * w.length + 2) (by dsimp only [List.length_nil]; omega)
  rw [fstMultiMach_init_eq w] at hrun
  change decodeCfg (runMultiClocked fstMultiMach (3 * w.length + 2) (initMultiCfg 1 0 w)).1.io =
    (dec w).1
  rw [hrun]
  dsimp only [List.reverse_nil, List.nil_append]
  cases hd : (dec w).1 with
  | nil => rfl
  | cons b bs =>
    dsimp only [initWorkTape, decodeCfg]
    rw [readBits_encodeRight]

theorem fstMultiTapeTM0_steps_le (w : List Bool) :
    multiTapeTm0CostModel.steps fstMultiTapeTM0 w ≤ 3 * w.length + 2 := by
  obtain ⟨_, _, steps, hrun, hle⟩ :=
    fstMultiMach_scan w [] 0 (3 * w.length + 2) (by dsimp only [List.length_nil]; omega)
  rw [fstMultiMach_init_eq w] at hrun
  change (runMultiClocked fstMultiMach (3 * w.length + 2) (initMultiCfg 1 0 w)).2 ≤
    3 * w.length + 2
  rw [hrun]
  dsimp only [List.length_nil] at hle
  exact hle

theorem fstMultiTapeTM0_poly : PolyProg multiTapeTm0CostModel fstMultiTapeTM0 :=
  ⟨3, 1, fun w => by
    rw [Nat.pow_one]
    have h := fstMultiTapeTM0_steps_le w
    omega⟩

def multiTapeProjection : Projection multiTapeTm0CostModel tpair where
  fst := fstMultiTapeTM0
  proj_out x y := by
    show multiTapeTm0CostModel.out fstMultiTapeTM0 (tpair x y) = x
    rw [fstMultiTapeTM0_out, dec_tpair]
  proj_poly := fstMultiTapeTM0_poly

theorem multiTape_p_sub_np {L : List Bool → Prop} (hL : InP multiTapeTm0CostModel L) :
    NP multiTapeTm0CostModel tpair L :=
  p_sub_np multiTapeProjection hL

theorem multiTape_verifier_poly_in_x {e : multiTapeTm0CostModel.Prog}
    (he : PolyProg multiTapeTm0CostModel e) (c k : Nat) :
    ∃ c' k', ∀ x y, y.length ≤ c * (x.length + 1) ^ k →
      multiTapeTm0CostModel.steps e (tpair x y) ≤ c' * (x.length + 1) ^ k' :=
  verifier_poly_in_x fnPairLen he c k

end MultiTapeTM0CostModel

/-! ### Part 13: Closed-Carrier State-Slot Growth & Fresh-State Class Merging (`HYP-B1`) -/

section ClosedCarrierBehavioralQuotient

open WitnessedDifference.BehavioralQuotient

def ClosedCarrier {State Context : Type _}
    (action : Context → State → State) (Active : State → Prop) : Prop :=
  ∀ (c : Context) (s : State), Active s → Active (action c s)

theorem closedCarrier_run_active {State Context : Type _}
    (action : Context → State → State) (Active : State → Prop)
    (hclosed : ClosedCarrier action Active) :
    ∀ (w : List Context) (s : State), Active s → Active (run action w s)
  | [], _, hs => hs
  | c :: rest, s, hs => closedCarrier_run_active action Active hclosed rest (action c s) (hclosed c s hs)

theorem closedCarrier_run_eq {State Context : Type _}
    (action action' : Context → State → State) (Active : State → Prop)
    (hclosed : ClosedCarrier action Active)
    (hagree : ∀ (c : Context) (s : State), Active s → action' c s = action c s) :
    ∀ (w : List Context) (s : State), Active s →
      run action' w s = run action w s
  | [], _, _ => rfl
  | c :: rest, s, hs => by
    change run action' rest (action' c s) = run action rest (action c s)
    rw [hagree c s hs]
    exact closedCarrier_run_eq action action' Active hclosed hagree rest (action c s) (hclosed c s hs)

theorem closedCarrier_behavioralEq_iff {State Context Readout : Type _}
    (action action' : Context → State → State)
    (observe observe' : State → Readout)
    (Active : State → Prop)
    (hclosed : ClosedCarrier action Active)
    (hact : ∀ (c : Context) (s : State), Active s → action' c s = action c s)
    (hobs : ∀ (s : State), Active s → observe' s = observe s)
    (x y : State) (hx : Active x) (hy : Active y) :
    BehavioralEq action' observe' x y ↔ BehavioralEq action observe x y := by
  constructor
  · intro h w
    have hx' := closedCarrier_run_eq action action' Active hclosed hact w x hx
    have hy' := closedCarrier_run_eq action action' Active hclosed hact w y hy
    have hax := closedCarrier_run_active action Active hclosed w x hx
    have hay := closedCarrier_run_active action Active hclosed w y hy
    have hw := h w
    rw [hx', hy', hobs _ hax, hobs _ hay] at hw
    exact hw
  · intro h w
    have hx' := closedCarrier_run_eq action action' Active hclosed hact w x hx
    have hy' := closedCarrier_run_eq action action' Active hclosed hact w y hy
    have hax := closedCarrier_run_active action Active hclosed w x hx
    have hay := closedCarrier_run_active action Active hclosed w y hy
    rw [hx', hy', hobs _ hax, hobs _ hay]
    exact h w

def liftSumAction {S1 S2 Context : Type _}
    (act1 : Context → S1 → S1) (act2 : Context → S2 → S1 ⊕ S2)
    (c : Context) : S1 ⊕ S2 → S1 ⊕ S2
  | .inl x => .inl (act1 c x)
  | .inr y => act2 c y

theorem sumLeftClosed_behavioralEq_iff {S1 S2 Context Readout : Type _}
    (act1 : Context → S1 → S1) (obs1 : S1 → Readout)
    (act2 : Context → S2 → S1 ⊕ S2) (obs2 : S2 → Readout)
    (x y : S1) :
    BehavioralEq (liftSumAction act1 act2) (Sum.elim obs1 obs2) (.inl x) (.inl y) ↔
      BehavioralEq act1 obs1 x y := by
  let emb : S1 → S1 ⊕ S2 := Sum.inl
  have hrun : ∀ (w : List Context) (s : S1),
      run (liftSumAction act1 act2) w (emb s) = emb (run act1 w s) := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons c rest ih =>
      intro s
      change run (liftSumAction act1 act2) rest (.inl (act1 c s)) = emb (run act1 rest (act1 c s))
      exact ih (act1 c s)
  constructor
  · intro h w
    have hw := h w
    rw [hrun w x, hrun w y] at hw
    exact hw
  · intro h w
    rw [hrun w x, hrun w y]
    exact h w

theorem freshState_merges_into_existing_class {State Context Readout : Type _}
    (action : Context → State → State) (observe : State → Readout)
    (u r : State)
    (hobs : observe u = observe r)
    (hsucc : ∀ c : Context, BehavioralEq action observe (action c u) (action c r)) :
    BehavioralEq action observe u r :=
  (behavioralEq_iff_obs_and_succ action observe u r).mpr ⟨hobs, hsucc⟩

end ClosedCarrierBehavioralQuotient

/-! ### Part 14: Multi-Tape TM0 PairTransport (`pmap`, `guard`, `OWE-54`) and Exponential Separation -/

section MultiTapePairTransport

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.PolyTimeClasses

private theorem replicate_default_add (a b : Nat) :
    List.replicate a (default : TmCell) ++ List.replicate b default =
      List.replicate (a + b) default := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, ih, Nat.succ_add, List.replicate_succ]

private theorem blankEq_refl_list (l : List TmCell) : BlankEq l l :=
  ⟨0, 0, rfl⟩

private theorem blankEq_trans_list {a b c : List TmCell}
    (hab : BlankEq a b) (hbc : BlankEq b c) : BlankEq a c := by
  obtain ⟨na, mb, h1⟩ := hab
  obtain ⟨nb, mc, h2⟩ := hbc
  refine ⟨na + nb, mc + mb, ?_⟩
  have h1' : a ++ List.replicate (na + nb) default = b ++ List.replicate (nb + mb) default := by
    rw [← replicate_default_add na nb, ← List.append_assoc, h1, List.append_assoc,
      replicate_default_add, Nat.add_comm mb nb]
  have h2' : b ++ List.replicate (nb + mb) default = c ++ List.replicate (mc + mb) default := by
    rw [← replicate_default_add nb mb, ← List.append_assoc, h2, List.append_assoc,
      replicate_default_add]
  exact h1'.trans h2'

private theorem cfgEq_trans {Λ : Type} {a b c : Cfg TmCell Λ}
    (hab : CfgEq a b) (hbc : CfgEq b c) : CfgEq a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1,
    blankEq_trans_list hab.2.2.1 hbc.2.2.1,
    blankEq_trans_list hab.2.2.2 hbc.2.2.2⟩

private theorem cfgEq_refl_work {Λ : Type} (c : Cfg TmCell Λ) : CfgEq c c :=
  ⟨rfl, rfl, blankEq_refl_list _, blankEq_refl_list _⟩

private theorem cfgEq_symm_work {Λ : Type} {a b : Cfg TmCell Λ} (h : CfgEq a b) : CfgEq b a := by
  obtain ⟨n1, m1, h1⟩ := h.2.2.1
  obtain ⟨n2, m2, h2⟩ := h.2.2.2
  exact ⟨h.1.symm, h.2.1.symm, ⟨m1, n1, h1.symm⟩, ⟨m2, n2, h2.symm⟩⟩

private theorem allNone_blankEq {l : List TmCell}
    (h : ∀ x ∈ l, x = none) : BlankEq l [] := by
  induction l with
  | nil => exact ⟨0, 0, rfl⟩
  | cons a xs ih =>
    have ha : a = none := h a (List.mem_cons_self ..)
    have hxs : ∀ x ∈ xs, x = none := fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨n, m, hm⟩ := ih hxs
    refine ⟨n, m + 1, ?_⟩
    subst ha
    change none :: (xs ++ List.replicate n default) = List.replicate (m + 1) default
    rw [hm, List.nil_append, List.replicate_succ]
    rfl

private theorem blankEq_nil_allNone {l : List TmCell}
    (h : BlankEq l []) : ∀ x ∈ l, x = none := by
  obtain ⟨n, m, hm⟩ := h
  intro x hx
  have hx' : x ∈ l ++ List.replicate n default := List.mem_append_left _ hx
  rw [hm, List.nil_append] at hx'
  exact List.eq_of_mem_replicate hx'

private theorem runMultiClocked_step_eq {k : Nat} (M : MultiMachine k)
    (n : Nat) (c₀ c₁ c₂ : MultiCfg k) (s : Nat)
    (h1 : stepMulti M c₀ = some c₁)
    (h2 : runMultiClocked M n c₁ = (c₂, s)) :
    runMultiClocked M (n + 1) c₀ = (c₂, s + 1) := by
  change (match stepMulti M c₀ with
    | none => (c₀, 0)
    | some c' =>
      let r := runMultiClocked M n c'
      (r.1, r.2 + 1)) = (c₂, s + 1)
  rw [h1]
  dsimp only
  rw [h2]

private theorem runMultiClocked_chain {k : Nat} (M : MultiMachine k)
    (s f : Nat) (c₀ c₁ : MultiCfg k)
    (hs : runMultiClocked M s c₀ = (c₁, s)) :
    runMultiClocked M (s + f) c₀ =
      ((runMultiClocked M f c₁).1, s + (runMultiClocked M f c₁).2) := by
  induction s generalizing c₀ with
  | zero =>
    simp only [Nat.zero_add] at hs ⊢
    change (c₀, 0) = (c₁, 0) at hs
    injection hs with hc _
    subst hc
    rfl
  | succ s ih =>
    rw [Nat.succ_add]
    change (match stepMulti M c₀ with
      | none => (c₀, 0)
      | some c' =>
        let r := runMultiClocked M s c'
        (r.1, r.2 + 1)) = (c₁, s + 1) at hs
    cases hst : stepMulti M c₀ with
    | none =>
      rw [hst] at hs
      injection hs with _ h0
      exact absurd h0 (Nat.zero_ne_add_one s)
    | some c' =>
      rw [hst] at hs
      dsimp only at hs
      have hs' : runMultiClocked M s c' = (c₁, s) := by
        cases hrc : runMultiClocked M s c' with
        | mk r1 r2 =>
          rw [hrc] at hs
          injection hs with h1 h2
          subst h1
          have : r2 = s := Nat.add_right_cancel h2
          subst this
          rfl
      have hih := ih c' hs'
      have hstep := runMultiClocked_step_eq M (s + f) c₀ c' _ _ hst hih
      rw [hstep]
      exact Prod.ext rfl (by omega)

private theorem runMultiClocked_halted_const {k : Nat} (M : MultiMachine k)
    (f : Nat) (c : MultiCfg k) (hc : stepMulti M c = none) :
    runMultiClocked M f c = (c, 0) := by
  cases f with
  | zero => rfl
  | succ f =>
    change (match stepMulti M c with
      | none => (c, 0)
      | some c' =>
        let r := runMultiClocked M f c'
        (r.1, r.2 + 1)) = (c, 0)
    rw [hc]

private theorem runMultiClocked_finish {k : Nat} (M : MultiMachine k)
    (s extra : Nat) (c₀ c₁ : MultiCfg k)
    (hs : runMultiClocked M s c₀ = (c₁, s))
    (hhalt : stepMulti M c₁ = none) :
    runMultiClocked M (s + extra) c₀ = (c₁, s) := by
  rw [runMultiClocked_chain M s extra c₀ c₁ hs,
    runMultiClocked_halted_const M extra c₁ hhalt, Nat.add_zero]

private theorem encodeRight_cons (b : Bool) (bs : List Bool) :
    encodeRight (b :: bs) = some b :: encodeRight bs := rfl

private theorem encodeRight_nil : encodeRight [] = [] := rfl

private theorem encodeRight_append_list (a b : List Bool) :
    encodeRight (a ++ b) = encodeRight a ++ encodeRight b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, encodeRight_cons, ih]

private theorem readBits_encodeRight_append_blank (bs : List Bool) (r : List TmCell)
    (hr : ∀ c ∈ r, c = none) :
    readBits (encodeRight bs ++ r) = bs := by
  induction bs with
  | nil =>
    rw [encodeRight_nil, List.nil_append]
    cases r with
    | nil => rfl
    | cons x xs =>
      have hx : x = none := hr x (List.mem_cons_self ..)
      subst hx
      rfl
  | cons b bs ih =>
    rw [encodeRight_cons, List.cons_append]
    exact congrArg (b :: ·) ih

private theorem blankEq_encodeRight_decomp (bs : List Bool) (r : List TmCell)
    (hr : BlankEq r (encodeRight bs)) :
    ∃ ir, (∀ c ∈ ir, c = none) ∧ r = encodeRight bs ++ ir := by
  induction bs generalizing r with
  | nil =>
    refine ⟨r, blankEq_nil_allNone hr, rfl⟩
  | cons b bs ih =>
    obtain ⟨n, m, hnm⟩ := hr
    cases r with
    | nil =>
      rw [List.nil_append, encodeRight_cons] at hnm
      cases n with
      | zero => simp at hnm
      | succ n' =>
        rw [List.replicate_succ] at hnm
        injection hnm with hfalse
        have hbad : (none : TmCell) = some b := hfalse
        cases hbad
    | cons c cs =>
      rw [List.cons_append, encodeRight_cons, List.cons_append] at hnm
      injection hnm with hc htail
      subst hc
      have hsub : BlankEq cs (encodeRight bs) := ⟨n, m, htail⟩
      obtain ⟨ir, hir, rfl⟩ := ih cs hsub
      exact ⟨ir, hir, rfl⟩

private theorem dbl_append_list (a b : List Bool) : dbl (a ++ b) = dbl a ++ dbl b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, dbl, ih]

private def wrapWorkOps {k : Nat}
    (w0 w1 w2 : Option (Stmt TmCell))
    (whOps : Fin k → Option (Stmt TmCell)) :
    Fin (3 + k) → Option (Stmt TmCell) :=
  fun i =>
    match _ : i.1 with
    | 0 => w0
    | 1 => w1
    | 2 => w2
    | n + 3 => whOps ⟨n, by omega⟩

private def wrapWorks {k : Nat}
    (w0 w1 w2 : WorkTape)
    (wh : Fin k → WorkTape) :
    Fin (3 + k) → WorkTape :=
  fun i =>
    match _ : i.1 with
    | 0 => w0
    | 1 => w1
    | 2 => w2
    | n + 3 => wh ⟨n, by omega⟩

private theorem applyTapeOp_wrapWorks {k : Nat}
    (o0 o1 o2 : Option (Stmt TmCell)) (oh : Fin k → Option (Stmt TmCell))
    (w0 w1 w2 : WorkTape) (wh : Fin k → WorkTape) :
    (fun i : Fin (3 + k) =>
      applyTapeOp (wrapWorkOps o0 o1 o2 oh i) (wrapWorks w0 w1 w2 wh i)) =
    wrapWorks (applyTapeOp o0 w0) (applyTapeOp o1 w1) (applyTapeOp o2 w2)
      (fun j => applyTapeOp (oh j) (wh j)) := by
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => rfl

private theorem wrapWorks_all_empty (k : Nat) :
    wrapWorks emptyWorkTape emptyWorkTape emptyWorkTape (fun _ : Fin k => emptyWorkTape) =
    (fun _ : Fin (3 + k) => emptyWorkTape) := by
  funext i
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => rfl

private theorem wrapWorks_readHeads {k : Nat}
    (w0 w1 w2 : WorkTape) (wh : Fin k → WorkTape) :
    (fun j : Fin k => (wrapWorks w0 w1 w2 wh ⟨j.1 + 3, by omega⟩).head) =
    (fun j : Fin k => (wh j).head) := by
  funext j
  rfl

private theorem wrapWorks_zero {k : Nat} (w0 w1 w2 : WorkTape) (wh : Fin k → WorkTape)
    (h0 : 0 < 3 + k) :
    wrapWorks w0 w1 w2 wh ⟨0, h0⟩ = w0 := rfl

private theorem wrapWorks_one {k : Nat} (w0 w1 w2 : WorkTape) (wh : Fin k → WorkTape)
    (h1 : 1 < 3 + k) :
    wrapWorks w0 w1 w2 wh ⟨1, h1⟩ = w1 := rfl

private theorem wrapWorks_two {k : Nat} (w0 w1 w2 : WorkTape) (wh : Fin k → WorkTape)
    (h2 : 2 < 3 + k) :
    wrapWorks w0 w1 w2 wh ⟨2, h2⟩ = w2 := rfl

private abbrev noWork3 (k : Nat) : Fin (3 + k) → Option (Stmt TmCell) :=
  wrapWorkOps none none none (fun _ => none)

private abbrev opW0 (k : Nat) (s : Stmt TmCell) : Fin (3 + k) → Option (Stmt TmCell) :=
  wrapWorkOps (some s) none none (fun _ => none)

private abbrev opW1 (k : Nat) (s : Stmt TmCell) : Fin (3 + k) → Option (Stmt TmCell) :=
  wrapWorkOps none (some s) none (fun _ => none)

private abbrev opW2 (k : Nat) (s : Stmt TmCell) : Fin (3 + k) → Option (Stmt TmCell) :=
  wrapWorkOps none none (some s) (fun _ => none)

private def w0Active (xs : List Bool) (r0 : List TmCell) : WorkTape :=
  match xs with
  | [] => { q := (), head := none, left := [], right := r0 }
  | b :: xs' => { q := (), head := some b, left := xs'.map some, right := r0 }

private def ioReading (il : List TmCell) (xs : List Bool) (ir : List TmCell) : WorkTape :=
  match xs with
  | [] => { q := (), head := none, left := il, right := ir }
  | b :: bs => { q := (), head := some b, left := il, right := encodeRight bs ++ ir }

private def ioBefore (il : List TmCell) (acc : List Bool) (ir : List TmCell) : WorkTape :=
  { q := (), head := none, left := il, right := encodeRight acc ++ ir }

/-- `MultiMachine` implementing `pmap h`: decodes `(x, y) = dec w` from `io` onto
scratch tapes `w0, w1`, runs `h` starting at state `26 + h.start` with `w0, w1, w2`
preserved, captures `z = out h x` onto `w2`, and writes `tpair z y` cleanly back to `io`. -/
def pmapMultiMach (h : MultiTapeTM0) : MultiMachine (3 + h.numWork) :=
  fun q ioHd wHd =>
    let k := h.numWork
    let idx0 : Fin (3 + k) := ⟨0, by omega⟩
    let idx1 : Fin (3 + k) := ⟨1, by omega⟩
    let idx2 : Fin (3 + k) := ⟨2, by omega⟩
    match q with
    | 0 =>
      match ioHd with
      | none => some (9, none, opW0 k Stmt.moveLeft)
      | some false => some (1, some (Stmt.write none), noWork3 k)
      | some true => some (3, some (Stmt.write none), noWork3 k)
    | 1 => some (2, some Stmt.moveRight, noWork3 k)
    | 2 =>
      match ioHd with
      | none => some (9, none, opW0 k Stmt.moveLeft)
      | some false => some (5, some (Stmt.write none), opW0 k (Stmt.write (some false)))
      | some true => some (6, some (Stmt.write none), noWork3 k)
    | 3 => some (4, some Stmt.moveRight, noWork3 k)
    | 4 =>
      match ioHd with
      | none => some (9, none, opW0 k Stmt.moveLeft)
      | some true => some (5, some (Stmt.write none), opW0 k (Stmt.write (some true)))
      | some false => some (6, some (Stmt.write none), noWork3 k)
    | 5 => some (0, some Stmt.moveRight, opW0 k Stmt.moveRight)
    | 6 => some (7, some Stmt.moveRight, noWork3 k)
    | 7 =>
      match ioHd with
      | some b => some (8, some (Stmt.write none), opW1 k (Stmt.write (some b)))
      | none => some (9, none, opW0 k Stmt.moveLeft)
    | 8 => some (7, some Stmt.moveRight, opW1 k Stmt.moveRight)
    | 9 =>
      match wHd idx0 with
      | some b => some (10, some (Stmt.write (some b)), noWork3 k)
      | none => some (26 + h.start, some Stmt.moveRight, noWork3 k)
    | 10 => some (9, some Stmt.moveLeft, opW0 k Stmt.moveLeft)
    | 11 =>
      match ioHd with
      | some b => some (12, some (Stmt.write none), opW2 k (Stmt.write (some b)))
      | none => some (13, none, opW1 k Stmt.moveLeft)
    | 12 => some (11, some Stmt.moveRight, opW2 k Stmt.moveRight)
    | 13 =>
      match wHd idx1 with
      | some b => some (14, some (Stmt.write (some b)), noWork3 k)
      | none => some (15, some (Stmt.write (some false)), noWork3 k)
    | 14 => some (13, some Stmt.moveLeft, opW1 k Stmt.moveLeft)
    | 15 => some (16, some Stmt.moveLeft, noWork3 k)
    | 16 => some (17, some (Stmt.write (some true)), noWork3 k)
    | 17 => some (18, some Stmt.moveLeft, opW2 k Stmt.moveLeft)
    | 18 =>
      match wHd idx2 with
      | some b => some (19, some (Stmt.write (some b)), noWork3 k)
      | none => some (25, some Stmt.moveRight, noWork3 k)
    | 19 => some (20, some Stmt.moveLeft, noWork3 k)
    | 20 =>
      match wHd idx2 with
      | some b => some (21, some (Stmt.write (some b)), noWork3 k)
      | none => some (25, none, noWork3 k)
    | 21 => some (18, some Stmt.moveLeft, opW2 k Stmt.moveLeft)
    | 22 | 23 | 24 | 25 => none
    | n + 26 =>
      match h.mach n ioHd (fun j => wHd ⟨j.1 + 3, by omega⟩) with
      | none => some (11, none, noWork3 k)
      | some (q', ioOp, whOps) =>
        some (q' + 26, ioOp, wrapWorkOps none none none whOps)

private theorem runMultiClocked_succ {k : Nat} (M : MultiMachine k) (f : Nat) (c : MultiCfg k) :
    runMultiClocked M (f + 1) c =
      match stepMulti M c with
      | none => (c, 0)
      | some c' =>
        let r := runMultiClocked M f c'
        (r.1, r.2 + 1) := rfl

private theorem runMultiClocked_step {k : Nat} (M : MultiMachine k) (n : Nat)
    {c₀ c₁ c₂ : MultiCfg k} {s : Nat}
    (h1 : stepMulti M c₀ = some c₁)
    (h2 : runMultiClocked M n c₁ = (c₂, s)) :
    runMultiClocked M (n + 1) c₀ = (c₂, s + 1) :=
  runMultiClocked_step_eq M n c₀ c₁ c₂ s h1 h2

private theorem allNone_cons_none {x : TmCell} {xs : List TmCell} (hx : x = none)
    (hxs : ∀ c ∈ xs, c = none) : ∀ c ∈ (x :: xs), c = none := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc'
  · exact hx
  · exact hxs c hc'

private theorem allNone_tail (l : List TmCell) (hl : ∀ c ∈ l, c = none) :
    ∀ c ∈ l.tail, c = none := by
  intro c hc
  cases l with
  | nil => contradiction
  | cons _ xs => exact hl c (List.mem_cons_of_mem _ hc)

private theorem allNone_eq_replicate (l : List TmCell) (hl : ∀ c ∈ l, c = none) :
    l = List.replicate l.length none := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = none := hl x (List.mem_cons_self ..)
    have hxs : ∀ c ∈ xs, c = none := fun c hc => hl c (List.mem_cons_of_mem _ hc)
    subst hx
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (none :: ·) (ih hxs)

private theorem moveLeft_map_some (xs : List Bool) (r : List TmCell) :
    applyTapeOp (some Stmt.moveLeft) { q := (), head := none, left := xs.map some, right := r } =
    w0Active xs (none :: r) := by
  cases xs <;> rfl

private theorem moveLeft_w0Active_cons (b : Bool) (bs : List Bool) (r : List TmCell) :
    applyTapeOp (some Stmt.moveLeft) (w0Active (b :: bs) r) =
    w0Active bs (some b :: r) := by
  cases bs <;> rfl

private theorem moveLeft_ioWritten (il : List TmCell) (hil : ∀ c ∈ il, c = none)
    (b : Bool) (acc : List Bool) (ir : List TmCell) :
    applyTapeOp (some Stmt.moveLeft)
      { q := (), head := some b, left := il, right := encodeRight acc ++ ir } =
    ioBefore il.tail (b :: acc) ir := by
  cases il with
  | nil => rfl
  | cons x xs =>
    have hx : x = none := hil x (List.mem_cons_self ..)
    subst hx
    rfl

private theorem moveRight_ioBlank (il : List TmCell) (bs : List Bool) :
    applyTapeOp (some Stmt.moveRight)
      { q := (), head := none, left := il, right := encodeRight bs ++ [] } =
    ioReading (none :: il) bs [] := by
  rw [List.append_nil]
  cases bs with
  | nil => rfl
  | cons b bs' =>
    dsimp only [ioReading]
    rw [encodeRight_cons, List.append_nil]
    rfl

private theorem moveRight_ioBlank_cons (il : List TmCell) (b : Bool) (bs : List Bool)
    (ir : List TmCell) :
    applyTapeOp (some Stmt.moveRight)
      { q := (), head := none, left := il, right := encodeRight (b :: bs) ++ ir } =
    ioReading (none :: il) (b :: bs) ir := rfl

private theorem moveRight_ioBlank_tail (il ir : List TmCell) (hir : ∀ c ∈ ir, c = none) :
    applyTapeOp (some Stmt.moveRight) { q := (), head := none, left := il, right := ir } =
    ioReading (none :: il) [] ir.tail := by
  cases ir with
  | nil => rfl
  | cons c cs =>
    have hc : c = none := hir c (List.mem_cons_self ..)
    subst hc
    rfl

private theorem initWorkTape_eq_ioReading (u : List Bool) :
    initWorkTape u = ioReading [] u [] := by
  cases u with
  | nil => rfl
  | cons b bs =>
    dsimp only [initWorkTape, initCfg, ioReading, encodeRight]
    rw [List.append_nil]

private theorem pmap_phase1_copyY (h : MultiTapeTM0)
    (y revX prevY : List Bool) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none)
    (wh : Fin h.numWork → WorkTape) :
    ∃ il', (∀ c ∈ il', c = none) ∧
      runMultiClocked (pmapMultiMach h) (2 * y.length + 1)
        { q := 7, io := ioReading il y [],
          work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
            { q := (), head := none, left := prevY.map some, right := [] }
            emptyWorkTape wh } =
      ({ q := 9,
         io := { q := (), head := none, left := il', right := [] },
         work := wrapWorks (w0Active revX [none])
           { q := (), head := none, left := (y.reverse ++ prevY).map some, right := [] }
           emptyWorkTape wh },
       2 * y.length + 1) := by
  induction y generalizing prevY il with
  | nil =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti (pmapMultiMach h)
        { q := 7, io := ioReading il [] [],
          work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
            { q := (), head := none, left := prevY.map some, right := [] }
            emptyWorkTape wh } =
        some { q := 9,
               io := { q := (), head := none, left := il, right := [] },
               work := wrapWorks (w0Active revX [none])
                 { q := (), head := none, left := prevY.map some, right := [] }
                 emptyWorkTape wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioReading]
      rw [applyTapeOp_wrapWorks, moveLeft_map_some]
      rfl
    exact runMultiClocked_step (pmapMultiMach h) 0 hstep rfl
  | cons b bs ih =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    obtain ⟨il', hil', hih⟩ := ih (b :: prevY) (none :: il) hil1
    refine ⟨il', hil', ?_⟩
    have hstep1 : stepMulti (pmapMultiMach h)
        { q := 7,
          io := ioReading il (b :: bs) [],
          work := wrapWorks
            { q := (), head := none, left := revX.map some, right := [] }
            { q := (), head := none, left := prevY.map some, right := [] }
            emptyWorkTape wh } =
        some { q := 8,
               io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
               work := wrapWorks
                 { q := (), head := none, left := revX.map some, right := [] }
                 { q := (), head := some b, left := prevY.map some, right := [] }
                 emptyWorkTape wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioReading]
      rw [applyTapeOp_wrapWorks]
      rfl
    have hstep2 : stepMulti (pmapMultiMach h)
        { q := 8,
          io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
          work := wrapWorks
            { q := (), head := none, left := revX.map some, right := [] }
            { q := (), head := some b, left := prevY.map some, right := [] }
            emptyWorkTape wh } =
        some { q := 7,
               io := ioReading (none :: il) bs [],
               work := wrapWorks
                 { q := (), head := none, left := revX.map some, right := [] }
                 { q := (), head := none, left := (b :: prevY).map some, right := [] }
                 emptyWorkTape wh } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [applyTapeOp_wrapWorks, moveRight_ioBlank]
      rfl
    have h2 := runMultiClocked_step (pmapMultiMach h) (2 * bs.length + 1) hstep2 hih
    have h1 := runMultiClocked_step (pmapMultiMach h) ((2 * bs.length + 1) + 1) hstep1 h2
    have hsteps : 2 * (b :: bs).length + 1 = ((2 * bs.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem pmap_phase1_aux (h : MultiTapeTM0) (N : Nat) :
    ∀ (w : List Bool), w.length ≤ N →
    ∀ revX il, (∀ c ∈ il, c = none) →
    ∀ (wh : Fin h.numWork → WorkTape),
    ∃ il' s, s ≤ 2 * w.length + 3 ∧ (∀ c ∈ il', c = none) ∧
      runMultiClocked (pmapMultiMach h) s
        { q := 0, io := ioReading il w [],
          work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
            emptyWorkTape emptyWorkTape wh } =
      ({ q := 9,
         io := { q := (), head := none, left := il', right := [] },
         work := wrapWorks (w0Active ((dec w).1.reverse ++ revX) [none])
           { q := (), head := none, left := (dec w).2.reverse.map some, right := [] }
           emptyWorkTape wh },
       s) := by
  induction N with
  | zero =>
    intro w hlen revX il hil wh
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hwnil
    have hstep : stepMulti (pmapMultiMach h)
        { q := 0, io := ioReading il [] [],
          work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
            emptyWorkTape emptyWorkTape wh } =
        some { q := 9,
               io := { q := (), head := none, left := il, right := [] },
               work := wrapWorks (w0Active revX [none]) emptyWorkTape emptyWorkTape wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioReading]
      rw [applyTapeOp_wrapWorks, moveLeft_map_some]
      rfl
    exact ⟨il, 1, by omega, hil, runMultiClocked_step (pmapMultiMach h) 0 hstep rfl⟩
  | succ N ih =>
    intro w hlen revX il hil wh
    match w with
    | [] =>
      have hstep : stepMulti (pmapMultiMach h)
          { q := 0, io := ioReading il [] [],
            work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
              emptyWorkTape emptyWorkTape wh } =
          some { q := 9,
                 io := { q := (), head := none, left := il, right := [] },
                 work := wrapWorks (w0Active revX [none]) emptyWorkTape emptyWorkTape wh } := by
        dsimp only [stepMulti, pmapMultiMach, ioReading]
        rw [applyTapeOp_wrapWorks, moveLeft_map_some]
        rfl
      exact ⟨il, 1, by omega, hil, runMultiClocked_step (pmapMultiMach h) 0 hstep rfl⟩
    | [b] =>
      have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
      refine ⟨none :: il, 3, by simp, hil1, ?_⟩
      cases b with
      | false =>
        have hs1 : stepMulti (pmapMultiMach h)
            { q := 0, io := ioReading il [false] [],
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 1, io := { q := (), head := none, left := il, right := [] },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach, ioReading, encodeRight]
          rw [applyTapeOp_wrapWorks]
          rfl
        have hs2 : stepMulti (pmapMultiMach h)
            { q := 1, io := { q := (), head := none, left := il, right := [] },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 2, io := { q := (), head := none, left := none :: il, right := [] },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach]
          rw [applyTapeOp_wrapWorks]
          rfl
        have hs3 : stepMulti (pmapMultiMach h)
            { q := 2, io := { q := (), head := none, left := none :: il, right := [] },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 9, io := { q := (), head := none, left := none :: il, right := [] },
                   work := wrapWorks (w0Active revX [none]) emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach]
          rw [applyTapeOp_wrapWorks, moveLeft_map_some]
          rfl
        exact runMultiClocked_step (pmapMultiMach h) 2 hs1
          (runMultiClocked_step (pmapMultiMach h) 1 hs2
            (runMultiClocked_step (pmapMultiMach h) 0 hs3 rfl))
      | true =>
        have hs1 : stepMulti (pmapMultiMach h)
            { q := 0, io := ioReading il [true] [],
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 3, io := { q := (), head := none, left := il, right := [] },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach, ioReading, encodeRight]
          rw [applyTapeOp_wrapWorks]
          rfl
        have hs2 : stepMulti (pmapMultiMach h)
            { q := 3, io := { q := (), head := none, left := il, right := [] },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 4, io := { q := (), head := none, left := none :: il, right := [] },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach]
          rw [applyTapeOp_wrapWorks]
          rfl
        have hs3 : stepMulti (pmapMultiMach h)
            { q := 4, io := { q := (), head := none, left := none :: il, right := [] },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 9, io := { q := (), head := none, left := none :: il, right := [] },
                   work := wrapWorks (w0Active revX [none]) emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach]
          rw [applyTapeOp_wrapWorks, moveLeft_map_some]
          rfl
        exact runMultiClocked_step (pmapMultiMach h) 2 hs1
          (runMultiClocked_step (pmapMultiMach h) 1 hs2
            (runMultiClocked_step (pmapMultiMach h) 0 hs3 rfl))
    | a :: b :: rest =>
      have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
      have hil2 : ∀ c ∈ (none :: none :: il), c = none := allNone_cons_none rfl hil1
      by_cases hab : a = b
      · subst hab
        have hrest_len : rest.length ≤ N := by simp at hlen; omega
        obtain ⟨il', s_r, hs_r, hil', hih⟩ := ih rest hrest_len (a :: revX) (none :: none :: il) hil2 wh
        refine ⟨il', s_r + 4, by simp [List.length_cons]; omega, hil', ?_⟩
        have hs1 : stepMulti (pmapMultiMach h)
            { q := 0, io := ioReading il (a :: a :: rest) [],
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := cond a 3 1,
                   io := { q := (), head := none, left := il, right := some a :: (encodeRight rest ++ []) },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          cases a <;>
          · dsimp only [stepMulti, pmapMultiMach, ioReading, encodeRight_cons, List.cons_append]
            rw [applyTapeOp_wrapWorks]
            rfl
        have hs2 : stepMulti (pmapMultiMach h)
            { q := cond a 3 1,
              io := { q := (), head := none, left := il, right := some a :: (encodeRight rest ++ []) },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := cond a 4 2,
                   io := { q := (), head := some a, left := none :: il, right := encodeRight rest ++ [] },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          cases a <;>
          · dsimp only [stepMulti, pmapMultiMach, cond]
            rw [applyTapeOp_wrapWorks]
            rfl
        have hs3 : stepMulti (pmapMultiMach h)
            { q := cond a 4 2,
              io := { q := (), head := some a, left := none :: il, right := encodeRight rest ++ [] },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 5,
                   io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
                   work := wrapWorks { q := (), head := some a, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          cases a <;>
          · dsimp only [stepMulti, pmapMultiMach, cond]
            rw [applyTapeOp_wrapWorks]
            rfl
        have hs4 : stepMulti (pmapMultiMach h)
            { q := 5,
              io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
              work := wrapWorks { q := (), head := some a, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 0,
                   io := ioReading (none :: none :: il) rest [],
                   work := wrapWorks { q := (), head := none, left := (a :: revX).map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach]
          rw [applyTapeOp_wrapWorks, moveRight_ioBlank]
          rfl
        have hr4 := runMultiClocked_step (pmapMultiMach h) s_r hs4 hih
        have hr3 := runMultiClocked_step (pmapMultiMach h) (s_r + 1) hs3 hr4
        have hr2 := runMultiClocked_step (pmapMultiMach h) (s_r + 2) hs2 hr3
        have hr1 := runMultiClocked_step (pmapMultiMach h) (s_r + 3) hs1 hr2
        rw [hr1]
        have hdec_pos : dec (a :: a :: rest) = (a :: (dec rest).1, (dec rest).2) := if_pos rfl
        rw [hdec_pos]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.add_assoc]
      · obtain ⟨il', hil', hcopy⟩ := pmap_phase1_copyY h rest revX [] (none :: none :: il) hil2 wh
        refine ⟨il', (2 * rest.length + 1) + 4, by simp [List.length_cons]; omega, hil', ?_⟩
        have hs1 : stepMulti (pmapMultiMach h)
            { q := 0, io := ioReading il (a :: b :: rest) [],
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := cond a 3 1,
                   io := { q := (), head := none, left := il, right := some b :: (encodeRight rest ++ []) },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          cases a <;>
          · dsimp only [stepMulti, pmapMultiMach, ioReading, encodeRight_cons, List.cons_append]
            rw [applyTapeOp_wrapWorks]
            rfl
        have hs2 : stepMulti (pmapMultiMach h)
            { q := cond a 3 1,
              io := { q := (), head := none, left := il, right := some b :: (encodeRight rest ++ []) },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := cond a 4 2,
                   io := { q := (), head := some b, left := none :: il, right := encodeRight rest ++ [] },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          cases a <;>
          · dsimp only [stepMulti, pmapMultiMach, cond]
            rw [applyTapeOp_wrapWorks]
            rfl
        have hs3 : stepMulti (pmapMultiMach h)
            { q := cond a 4 2,
              io := { q := (), head := some b, left := none :: il, right := encodeRight rest ++ [] },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 6,
                   io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          cases a <;> cases b <;> first
            | exact absurd rfl hab
            | · dsimp only [stepMulti, pmapMultiMach, cond]
                rw [applyTapeOp_wrapWorks]
                rfl
        have hs4 : stepMulti (pmapMultiMach h)
            { q := 6,
              io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
              work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                emptyWorkTape emptyWorkTape wh } =
            some { q := 7,
                   io := ioReading (none :: none :: il) rest [],
                   work := wrapWorks { q := (), head := none, left := revX.map some, right := [] }
                     emptyWorkTape emptyWorkTape wh } := by
          dsimp only [stepMulti, pmapMultiMach]
          rw [applyTapeOp_wrapWorks, moveRight_ioBlank]
          rfl
        have hr4 := runMultiClocked_step (pmapMultiMach h) (2 * rest.length + 1) hs4 hcopy
        have hr3 := runMultiClocked_step (pmapMultiMach h) ((2 * rest.length + 1) + 1) hs3 hr4
        have hr2 := runMultiClocked_step (pmapMultiMach h) ((2 * rest.length + 1) + 2) hs2 hr3
        have hr1 := runMultiClocked_step (pmapMultiMach h) ((2 * rest.length + 1) + 3) hs1 hr2
        rw [hr1]
        have hdec_neg : dec (a :: b :: rest) = ([], rest) := if_neg hab
        rw [hdec_neg]
        simp only [List.reverse_nil, List.nil_append, List.append_nil, Nat.add_assoc]

private theorem pmap_phase2 (h : MultiTapeTM0)
    (xs acc : List Bool) (il r0 : List TmCell)
    (hil : ∀ c ∈ il, c = none) (w1 w2 : WorkTape) (wh : Fin h.numWork → WorkTape) :
    ∃ il', (∀ c ∈ il', c = none) ∧
      runMultiClocked (pmapMultiMach h) (2 * xs.length + 1)
        { q := 9, io := ioBefore il acc [],
          work := wrapWorks (w0Active xs r0) w1 w2 wh } =
      ({ q := 26 + h.start,
         io := applyTapeOp (some Stmt.moveRight) (ioBefore il' (xs.reverse ++ acc) []),
         work := wrapWorks (w0Active [] (xs.reverse.map some ++ r0)) w1 w2 wh },
       2 * xs.length + 1) := by
  induction xs generalizing acc il r0 with
  | nil =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti (pmapMultiMach h)
        { q := 9, io := ioBefore il acc [],
          work := wrapWorks (w0Active [] r0) w1 w2 wh } =
        some { q := 26 + h.start,
               io := applyTapeOp (some Stmt.moveRight) (ioBefore il acc []),
               work := wrapWorks (w0Active [] r0) w1 w2 wh } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [wrapWorks_zero]
      dsimp only [w0Active]
      rw [applyTapeOp_wrapWorks]
      rfl
    rw [show 2 * ([] : List Bool).length + 1 = 0 + 1 from rfl]
    simp only [List.reverse_nil, List.nil_append, List.map_nil]
    exact runMultiClocked_step (pmapMultiMach h) 0 hstep rfl
  | cons b bs ih =>
    have hil_tail : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    obtain ⟨il', hil', hih⟩ := ih (b :: acc) il.tail (some b :: r0) hil_tail
    refine ⟨il', hil', ?_⟩
    have hstep1 : stepMulti (pmapMultiMach h)
        { q := 9, io := ioBefore il acc [],
          work := wrapWorks (w0Active (b :: bs) r0) w1 w2 wh } =
        some { q := 10,
               io := { q := (), head := some b, left := il, right := encodeRight acc ++ [] },
               work := wrapWorks (w0Active (b :: bs) r0) w1 w2 wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioBefore]
      rw [wrapWorks_zero]
      dsimp only [w0Active]
      rw [applyTapeOp_wrapWorks]
      rfl
    have hstep2 : stepMulti (pmapMultiMach h)
        { q := 10,
          io := { q := (), head := some b, left := il, right := encodeRight acc ++ [] },
          work := wrapWorks (w0Active (b :: bs) r0) w1 w2 wh } =
        some { q := 9, io := ioBefore il.tail (b :: acc) [],
               work := wrapWorks (w0Active bs (some b :: r0)) w1 w2 wh } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [applyTapeOp_wrapWorks, moveLeft_ioWritten il hil b acc [], moveLeft_w0Active_cons b bs r0]
      rfl
    have h2 := runMultiClocked_step (pmapMultiMach h) (2 * bs.length + 1) hstep2 hih
    have h1 := runMultiClocked_step (pmapMultiMach h) ((2 * bs.length + 1) + 1) hstep1 h2
    have hsteps : 2 * (b :: bs).length + 1 = ((2 * bs.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_append,
      List.map_cons, List.map_nil]

private theorem ioBefore_moveRight_cfgEq (il ir : List TmCell) (xs : List Bool)
    (hil : ∀ c ∈ il, c = none) (hir : ∀ c ∈ ir, c = none) :
    CfgEq (applyTapeOp (some Stmt.moveRight) (ioBefore il xs ir)) (initWorkTape xs) := by
  have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
  cases xs with
  | nil =>
    cases ir with
    | nil => exact ⟨rfl, rfl, allNone_blankEq hil1, ⟨0, 0, rfl⟩⟩
    | cons c cs =>
      have hc : c = none := hir c (List.mem_cons_self ..)
      have hir' : ∀ x ∈ cs, x = none := fun x hx => hir x (List.mem_cons_of_mem _ hx)
      subst hc
      exact ⟨rfl, rfl, allNone_blankEq hil1, allNone_blankEq hir'⟩
  | cons b bs =>
    have hir_rep : ir = List.replicate ir.length default := allNone_eq_replicate ir hir
    refine ⟨rfl, rfl, allNone_blankEq hil1, ⟨0, ir.length, ?_⟩⟩
    change (encodeRight bs ++ ir) ++ [] = encodeRight bs ++ List.replicate ir.length default
    rw [List.append_nil]
    exact congrArg (encodeRight bs ++ ·) hir_rep

private theorem pmap_lift_h (h : MultiTapeTM0) (f : Nat) (c₀ : MultiCfg h.numWork)
    (w0 w1 w2 : WorkTape) :
    stepMulti h.mach (runMultiClocked h.mach f c₀).1 = none →
    runMultiClocked (pmapMultiMach h) ((runMultiClocked h.mach f c₀).2 + 1)
      { q := c₀.q + 26, io := c₀.io, work := wrapWorks w0 w1 w2 c₀.work } =
    ({ q := 11, io := (runMultiClocked h.mach f c₀).1.io,
       work := wrapWorks w0 w1 w2 (runMultiClocked h.mach f c₀).1.work },
     (runMultiClocked h.mach f c₀).2 + 1) := by
  induction f generalizing c₀ with
  | zero =>
    intro hhalt
    have hhalt0 : stepMulti h.mach c₀ = none := hhalt
    have hmach_none : h.mach c₀.q c₀.io.head (fun j => (c₀.work j).head) = none := by
      dsimp only [stepMulti] at hhalt0
      cases hm : h.mach c₀.q c₀.io.head (fun j => (c₀.work j).head) with
      | none => rfl
      | some val => rw [hm] at hhalt0; contradiction
    have hstep : stepMulti (pmapMultiMach h)
        { q := c₀.q + 26, io := c₀.io, work := wrapWorks w0 w1 w2 c₀.work } =
        some { q := 11, io := c₀.io, work := wrapWorks w0 w1 w2 c₀.work } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [wrapWorks_readHeads, hmach_none]
      dsimp only
      rw [applyTapeOp_wrapWorks]
      rfl
    exact runMultiClocked_step (pmapMultiMach h) 0 hstep rfl
  | succ f ih =>
    intro hhalt
    cases hst : stepMulti h.mach c₀ with
    | none =>
      have hres : runMultiClocked h.mach (f + 1) c₀ = (c₀, 0) :=
        runMultiClocked_halted_const h.mach (f + 1) c₀ hst
      have hmach_none : h.mach c₀.q c₀.io.head (fun j => (c₀.work j).head) = none := by
        dsimp only [stepMulti] at hst
        cases hm : h.mach c₀.q c₀.io.head (fun j => (c₀.work j).head) with
        | none => rfl
        | some val => rw [hm] at hst; contradiction
      have hstep : stepMulti (pmapMultiMach h)
          { q := c₀.q + 26, io := c₀.io, work := wrapWorks w0 w1 w2 c₀.work } =
          some { q := 11, io := c₀.io, work := wrapWorks w0 w1 w2 c₀.work } := by
        dsimp only [stepMulti, pmapMultiMach]
        rw [wrapWorks_readHeads, hmach_none]
        dsimp only
        rw [applyTapeOp_wrapWorks]
        rfl
      rw [hres]
      exact runMultiClocked_step (pmapMultiMach h) 0 hstep rfl
    | some c1 =>
      have hm_some : ∃ q' ioOp whOps,
          h.mach c₀.q c₀.io.head (fun j => (c₀.work j).head) = some (q', ioOp, whOps) ∧
          c1 = { q := q', io := applyTapeOp ioOp c₀.io,
                 work := fun j => applyTapeOp (whOps j) (c₀.work j) } := by
        dsimp only [stepMulti] at hst
        cases hm : h.mach c₀.q c₀.io.head (fun j => (c₀.work j).head) with
        | none => rw [hm] at hst; contradiction
        | some v =>
          rcases v with ⟨q', ioOp, whOps⟩
          rw [hm] at hst
          dsimp only at hst
          injection hst with hc1
          exact ⟨q', ioOp, whOps, rfl, hc1.symm⟩
      rcases hm_some with ⟨q', ioOp, whOps, hm, rfl⟩
      let c1' : MultiCfg h.numWork :=
        { q := q',
          io := applyTapeOp ioOp c₀.io,
          work := fun j => applyTapeOp (whOps j) (c₀.work j) }
      have hres : runMultiClocked h.mach (f + 1) c₀ =
          ((runMultiClocked h.mach f c1').1, (runMultiClocked h.mach f c1').2 + 1) := by
        rw [runMultiClocked_succ, hst]
      have hhalt1 : stepMulti h.mach (runMultiClocked h.mach f c1').1 = none := by
        have hfst : (runMultiClocked h.mach (f + 1) c₀).1 = (runMultiClocked h.mach f c1').1 := by
          rw [hres]
        rw [hfst] at hhalt
        exact hhalt
      have hih := ih c1' hhalt1
      have hstep : stepMulti (pmapMultiMach h)
          { q := c₀.q + 26, io := c₀.io, work := wrapWorks w0 w1 w2 c₀.work } =
          some { q := q' + 26, io := c1'.io, work := wrapWorks w0 w1 w2 c1'.work } := by
        dsimp only [stepMulti, pmapMultiMach]
        rw [wrapWorks_readHeads, hm]
        dsimp only
        rw [applyTapeOp_wrapWorks]
        rfl
      rw [hres]
      exact runMultiClocked_step (pmapMultiMach h) ((runMultiClocked h.mach f c1').2 + 1) hstep hih

private theorem pmap_phase3 (h : MultiTapeTM0)
    (zs prevZ : List Bool) (il ir : List TmCell)
    (hil : ∀ c ∈ il, c = none) (hir : ∀ c ∈ ir, c = none)
    (w0 w1 : WorkTape) (wh : Fin h.numWork → WorkTape) :
    ∃ il' ir', (∀ c ∈ il', c = none) ∧ (∀ c ∈ ir', c = none) ∧
      runMultiClocked (pmapMultiMach h) (2 * zs.length + 1)
        { q := 11, io := ioReading il zs ir,
          work := wrapWorks w0 w1 { q := (), head := none, left := prevZ.map some, right := [] } wh } =
      ({ q := 13, io := ioReading il' [] ir',
         work := wrapWorks w0 (applyTapeOp (some Stmt.moveLeft) w1)
           { q := (), head := none, left := (zs.reverse ++ prevZ).map some, right := [] } wh },
       2 * zs.length + 1) := by
  induction zs generalizing prevZ il ir with
  | nil =>
    refine ⟨il, ir, hil, hir, ?_⟩
    have hstep : stepMulti (pmapMultiMach h)
        { q := 11, io := ioReading il [] ir,
          work := wrapWorks w0 w1 { q := (), head := none, left := prevZ.map some, right := [] } wh } =
        some { q := 13, io := ioReading il [] ir,
               work := wrapWorks w0 (applyTapeOp (some Stmt.moveLeft) w1)
                 { q := (), head := none, left := prevZ.map some, right := [] } wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioReading]
      rw [applyTapeOp_wrapWorks]
      rfl
    simpa only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.reverse_nil, List.nil_append] using
      runMultiClocked_step (pmapMultiMach h) 0 hstep rfl
  | cons b bs ih =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    have hir_tail : ∀ c ∈ ir.tail, c = none := allNone_tail ir hir
    have hstep1 : stepMulti (pmapMultiMach h)
        { q := 11, io := ioReading il (b :: bs) ir,
          work := wrapWorks w0 w1 { q := (), head := none, left := prevZ.map some, right := [] } wh } =
        some { q := 12,
               io := { q := (), head := none, left := il, right := encodeRight bs ++ ir },
               work := wrapWorks w0 w1 { q := (), head := some b, left := prevZ.map some, right := [] } wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioReading]
      rw [applyTapeOp_wrapWorks]
      rfl
    cases bs with
    | nil =>
      obtain ⟨il', ir', hil', hir', hih⟩ := ih (b :: prevZ) (none :: il) ir.tail hil1 hir_tail
      refine ⟨il', ir', hil', hir', ?_⟩
      have hstep2 : stepMulti (pmapMultiMach h)
          { q := 12,
            io := { q := (), head := none, left := il, right := encodeRight [] ++ ir },
            work := wrapWorks w0 w1 { q := (), head := some b, left := prevZ.map some, right := [] } wh } =
          some { q := 11,
                 io := ioReading (none :: il) [] ir.tail,
                 work := wrapWorks w0 w1 { q := (), head := none, left := (b :: prevZ).map some, right := [] } wh } := by
        dsimp only [stepMulti, pmapMultiMach]
        rw [applyTapeOp_wrapWorks, encodeRight_nil, List.nil_append, moveRight_ioBlank_tail il ir hir]
        rfl
      have h2 := runMultiClocked_step (pmapMultiMach h) (2 * ([] : List Bool).length + 1) hstep2 hih
      have h1 := runMultiClocked_step (pmapMultiMach h) ((2 * ([] : List Bool).length + 1) + 1) hstep1 h2
      have hsteps : 2 * [b].length + 1 = ((2 * ([] : List Bool).length + 1) + 1) + 1 := by simp
      rw [hsteps, h1]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
    | cons b' bs' =>
      obtain ⟨il', ir', hil', hir', hih⟩ := ih (b :: prevZ) (none :: il) ir hil1 hir
      refine ⟨il', ir', hil', hir', ?_⟩
      have hstep2 : stepMulti (pmapMultiMach h)
          { q := 12,
            io := { q := (), head := none, left := il, right := encodeRight (b' :: bs') ++ ir },
            work := wrapWorks w0 w1 { q := (), head := some b, left := prevZ.map some, right := [] } wh } =
          some { q := 11,
                 io := ioReading (none :: il) (b' :: bs') ir,
                 work := wrapWorks w0 w1 { q := (), head := none, left := (b :: prevZ).map some, right := [] } wh } := by
        dsimp only [stepMulti, pmapMultiMach]
        rw [applyTapeOp_wrapWorks, moveRight_ioBlank_cons]
        rfl
      have h2 := runMultiClocked_step (pmapMultiMach h) (2 * (b' :: bs').length + 1) hstep2 hih
      have h1 := runMultiClocked_step (pmapMultiMach h) ((2 * (b' :: bs').length + 1) + 1) hstep1 h2
      have hsteps : 2 * (b :: b' :: bs').length + 1 = ((2 * (b' :: bs').length + 1) + 1) + 1 := by
        simp only [List.length_cons]; omega
      rw [hsteps, h1]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact Prod.ext rfl (by omega)

private theorem pmap_phase4_copyY (h : MultiTapeTM0)
    (ys acc : List Bool) (il ir r1 : List TmCell)
    (hil : ∀ c ∈ il, c = none) (w0 w2 : WorkTape) (wh : Fin h.numWork → WorkTape) :
    ∃ il' w1', (∀ c ∈ il', c = none) ∧
      runMultiClocked (pmapMultiMach h) (2 * ys.length + 1)
        { q := 13, io := ioBefore il acc ir,
          work := wrapWorks w0 (w0Active ys r1) w2 wh } =
      ({ q := 15,
         io := { q := (), head := some false, left := il', right := encodeRight (ys.reverse ++ acc) ++ ir },
         work := wrapWorks w0 w1' w2 wh },
       2 * ys.length + 1) := by
  induction ys generalizing acc il r1 with
  | nil =>
    refine ⟨il, w0Active [] r1, hil, ?_⟩
    have hstep : stepMulti (pmapMultiMach h)
        { q := 13, io := ioBefore il acc ir,
          work := wrapWorks w0 (w0Active [] r1) w2 wh } =
        some { q := 15,
               io := { q := (), head := some false, left := il, right := encodeRight acc ++ ir },
               work := wrapWorks w0 (w0Active [] r1) w2 wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioBefore]
      rw [wrapWorks_one]
      dsimp only [w0Active]
      rw [applyTapeOp_wrapWorks]
      rfl
    rw [show 2 * ([] : List Bool).length + 1 = 0 + 1 from rfl, List.reverse_nil, List.nil_append]
    exact runMultiClocked_step (pmapMultiMach h) 0 hstep rfl
  | cons b bs ih =>
    have hil_tail : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    obtain ⟨il', w1', hil', hih⟩ := ih (b :: acc) il.tail (some b :: r1) hil_tail
    refine ⟨il', w1', hil', ?_⟩
    have hstep1 : stepMulti (pmapMultiMach h)
        { q := 13, io := ioBefore il acc ir,
          work := wrapWorks w0 (w0Active (b :: bs) r1) w2 wh } =
        some { q := 14,
               io := { q := (), head := some b, left := il, right := encodeRight acc ++ ir },
               work := wrapWorks w0 (w0Active (b :: bs) r1) w2 wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioBefore]
      rw [wrapWorks_one]
      dsimp only [w0Active]
      rw [applyTapeOp_wrapWorks]
      rfl
    have hstep2 : stepMulti (pmapMultiMach h)
        { q := 14,
          io := { q := (), head := some b, left := il, right := encodeRight acc ++ ir },
          work := wrapWorks w0 (w0Active (b :: bs) r1) w2 wh } =
        some { q := 13, io := ioBefore il.tail (b :: acc) ir,
               work := wrapWorks w0 (w0Active bs (some b :: r1)) w2 wh } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [applyTapeOp_wrapWorks, moveLeft_ioWritten il hil b acc ir, moveLeft_w0Active_cons b bs r1]
      rfl
    have h2 := runMultiClocked_step (pmapMultiMach h) (2 * bs.length + 1) hstep2 hih
    have h1 := runMultiClocked_step (pmapMultiMach h) ((2 * bs.length + 1) + 1) hstep1 h2
    have hsteps : 2 * (b :: bs).length + 1 = ((2 * bs.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem pmap_phase4_dblZ (h : MultiTapeTM0)
    (zs acc : List Bool) (il ir r2 : List TmCell)
    (hil : ∀ c ∈ il, c = none) (w0 w1 : WorkTape) (wh : Fin h.numWork → WorkTape) :
    ∃ il' w2', (∀ c ∈ il', c = none) ∧
      runMultiClocked (pmapMultiMach h) (4 * zs.length + 1)
        { q := 18, io := ioBefore il acc ir,
          work := wrapWorks w0 w1 (w0Active zs r2) wh } =
      ({ q := 25,
         io := applyTapeOp (some Stmt.moveRight) (ioBefore il' (dbl zs.reverse ++ acc) ir),
         work := wrapWorks w0 w1 w2' wh },
       4 * zs.length + 1) := by
  induction zs generalizing acc il r2 with
  | nil =>
    refine ⟨il, w0Active [] r2, hil, ?_⟩
    have hstep : stepMulti (pmapMultiMach h)
        { q := 18, io := ioBefore il acc ir,
          work := wrapWorks w0 w1 (w0Active [] r2) wh } =
        some { q := 25,
               io := applyTapeOp (some Stmt.moveRight) (ioBefore il acc ir),
               work := wrapWorks w0 w1 (w0Active [] r2) wh } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [wrapWorks_two]
      dsimp only [w0Active]
      rw [applyTapeOp_wrapWorks]
      rfl
    rw [show 4 * ([] : List Bool).length + 1 = 0 + 1 from rfl, List.reverse_nil, dbl, List.nil_append]
    exact runMultiClocked_step (pmapMultiMach h) 0 hstep rfl
  | cons b bs ih =>
    have hil1 : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    have hil2 : ∀ c ∈ il.tail.tail, c = none := allNone_tail il.tail hil1
    obtain ⟨il', w2', hil', hih⟩ := ih (b :: b :: acc) il.tail.tail (some b :: r2) hil2
    refine ⟨il', w2', hil', ?_⟩
    have hstep1 : stepMulti (pmapMultiMach h)
        { q := 18, io := ioBefore il acc ir,
          work := wrapWorks w0 w1 (w0Active (b :: bs) r2) wh } =
        some { q := 19,
               io := { q := (), head := some b, left := il, right := encodeRight acc ++ ir },
               work := wrapWorks w0 w1 (w0Active (b :: bs) r2) wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioBefore]
      rw [wrapWorks_two]
      dsimp only [w0Active]
      rw [applyTapeOp_wrapWorks]
      rfl
    have hstep2 : stepMulti (pmapMultiMach h)
        { q := 19,
          io := { q := (), head := some b, left := il, right := encodeRight acc ++ ir },
          work := wrapWorks w0 w1 (w0Active (b :: bs) r2) wh } =
        some { q := 20,
               io := ioBefore il.tail (b :: acc) ir,
               work := wrapWorks w0 w1 (w0Active (b :: bs) r2) wh } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [applyTapeOp_wrapWorks, moveLeft_ioWritten il hil b acc ir]
      rfl
    have hstep3 : stepMulti (pmapMultiMach h)
        { q := 20,
          io := ioBefore il.tail (b :: acc) ir,
          work := wrapWorks w0 w1 (w0Active (b :: bs) r2) wh } =
        some { q := 21,
               io := { q := (), head := some b, left := il.tail, right := encodeRight (b :: acc) ++ ir },
               work := wrapWorks w0 w1 (w0Active (b :: bs) r2) wh } := by
      dsimp only [stepMulti, pmapMultiMach, ioBefore]
      rw [wrapWorks_two]
      dsimp only [w0Active]
      rw [applyTapeOp_wrapWorks]
      rfl
    have hstep4 : stepMulti (pmapMultiMach h)
        { q := 21,
          io := { q := (), head := some b, left := il.tail, right := encodeRight (b :: acc) ++ ir },
          work := wrapWorks w0 w1 (w0Active (b :: bs) r2) wh } =
        some { q := 18,
               io := ioBefore il.tail.tail (b :: b :: acc) ir,
               work := wrapWorks w0 w1 (w0Active bs (some b :: r2)) wh } := by
      dsimp only [stepMulti, pmapMultiMach]
      rw [applyTapeOp_wrapWorks, moveLeft_ioWritten il.tail hil1 b (b :: acc) ir, moveLeft_w0Active_cons b bs r2]
      rfl
    have hr4 := runMultiClocked_step (pmapMultiMach h) (4 * bs.length + 1) hstep4 hih
    have hr3 := runMultiClocked_step (pmapMultiMach h) ((4 * bs.length + 1) + 1) hstep3 hr4
    have hr2 := runMultiClocked_step (pmapMultiMach h) (((4 * bs.length + 1) + 1) + 1) hstep2 hr3
    have hr1 := runMultiClocked_step (pmapMultiMach h) ((((4 * bs.length + 1) + 1) + 1) + 1) hstep1 hr2
    have hsteps : 4 * (b :: bs).length + 1 = ((((4 * bs.length + 1) + 1) + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, hr1]
    simp only [List.reverse_cons, dbl_append_list, dbl, List.append_assoc, List.cons_append,
      List.nil_append]

private theorem pmapMultiTapeTM0_trace (h : MultiTapeTM0) (w : List Bool) :
    let x := (dec w).1
    let y := (dec w).2
    let z := (multiTapeRun h x).1
    let sh := (multiTapeRun h x).2
    ∃ s_tot il' ir' wh' w0' w1' w2',
      (∀ c ∈ il', c = none) ∧ (∀ c ∈ ir', c = none) ∧
      s_tot ≤ 12 * w.length + 7 * sh + 11 ∧
      runMultiClocked (pmapMultiMach h) s_tot (initMultiCfg (3 + h.numWork) 0 w) =
        ({ q := 25,
           io := applyTapeOp (some Stmt.moveRight) (ioBefore il' (tpair z y) ir'),
           work := wrapWorks w0' w1' w2' wh' }, s_tot) := by
  have hlen : w.length ≤ w.length := Nat.le_refl _
  obtain ⟨il1, s1, hs1, hil1, hrun1⟩ :=
    pmap_phase1_aux h w.length w hlen [] [] (fun _ hc => by contradiction) (fun _ => emptyWorkTape)
  have hdec_eq : (dec w).1.reverse ++ [] = (dec w).1.reverse := List.append_nil _
  rw [hdec_eq] at hrun1
  have hinit_eq : initMultiCfg (3 + h.numWork) 0 w =
      { q := 0, io := ioReading [] w [],
        work := wrapWorks { q := (), head := none, left := [].map some, right := [] }
          emptyWorkTape emptyWorkTape (fun _ => emptyWorkTape) } := by
    dsimp only [initMultiCfg]
    rw [initWorkTape_eq_ioReading w, ← wrapWorks_all_empty h.numWork]
    rfl
  rw [← hinit_eq] at hrun1
  let x := (dec w).1
  let y := (dec w).2
  change runMultiClocked (pmapMultiMach h) s1 (initMultiCfg (3 + h.numWork) 0 w) =
    ({ q := 9, io := ioBefore il1 [] [],
       work := wrapWorks (w0Active x.reverse [none])
         { q := (), head := none, left := y.reverse.map some, right := [] }
         emptyWorkTape (fun _ => emptyWorkTape) }, s1) at hrun1
  obtain ⟨il2, hil2, hrun2⟩ := pmap_phase2 h x.reverse [] il1 [none] hil1
    { q := (), head := none, left := y.reverse.map some, right := [] }
    emptyWorkTape (fun _ => emptyWorkTape)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, Nat.add_comm 26 h.start] at hrun2
  let io_h := applyTapeOp (some Stmt.moveRight) (ioBefore il2 x [])
  have hcfg_h : CfgEq io_h (initWorkTape x) :=
    ioBefore_moveRight_cfgEq il2 [] x hil2 (fun _ hc => by contradiction)
  let c0_h : MultiCfg h.numWork := { q := h.start, io := io_h, work := fun _ => emptyWorkTape }
  have hmcfg : MultiCfgEq c0_h (initMultiCfg h.numWork h.start x) :=
    ⟨rfl, hcfg_h, fun _ => ⟨rfl, rfl, ⟨0, 0, rfl⟩, ⟨0, 0, rfl⟩⟩⟩
  have hcongr := runMultiClocked_congr h.mach (h.fuel x) hmcfg
  have hhalt_h : stepMulti h.mach (runMultiClocked h.mach (h.fuel x) c0_h).1 = none :=
    stepMulti_congr_none (MultiCfgEq.symm_of hcongr.1) (h.halted x)
  let c_end := (runMultiClocked h.mach (h.fuel x) c0_h).1
  let s_h := (runMultiClocked h.mach (h.fuel x) c0_h).2
  have hlift := pmap_lift_h h (h.fuel x) c0_h
    (w0Active [] (x.map some ++ [none]))
    { q := (), head := none, left := y.reverse.map some, right := [] }
    emptyWorkTape hhalt_h
  change runMultiClocked (pmapMultiMach h) (s_h + 1)
      { q := h.start + 26, io := io_h,
        work := wrapWorks (w0Active [] (x.map some ++ [none]))
          { q := (), head := none, left := y.reverse.map some, right := [] }
          emptyWorkTape (fun _ => emptyWorkTape) } =
    ({ q := 11, io := c_end.io,
       work := wrapWorks (w0Active [] (x.map some ++ [none]))
         { q := (), head := none, left := y.reverse.map some, right := [] }
         emptyWorkTape c_end.work }, s_h + 1) at hlift
  let c_ref := runMultiClocked h.mach (h.fuel x) (initMultiCfg h.numWork h.start x)
  let z := (multiTapeRun h x).1
  have hz_eq : z = decodeCfg c_ref.1.io := rfl
  have hsh_eq : s_h = (multiTapeRun h x).2 := hcongr.2
  have hcfg_end : CfgEq c_end.io (initWorkTape z) :=
    cfgEq_trans hcongr.1.2.1 (by rw [hz_eq]; exact h.clean x)
  have hz_decomp : ∃ ir_z, (∀ c ∈ ir_z, c = none) ∧
      c_end.io = ioReading c_end.io.left z ir_z := by
    rcases hcfg_end with ⟨_, hhd, _, hrt⟩
    dsimp only [z] at hhd hrt ⊢
    generalize hio_g : c_end.io = io_v at hhd hrt ⊢
    generalize hz_gen : (multiTapeRun h x).1 = z' at hhd hrt ⊢
    cases z' with
    | nil =>
      refine ⟨io_v.right, blankEq_nil_allNone hrt, ?_⟩
      cases io_v with
      | mk qv hdv lv rv =>
        cases qv
        dsimp only [initWorkTape, initCfg, ioReading] at hhd ⊢
        subst hhd
        rfl
    | cons bz bsz =>
      obtain ⟨ir, hir, hr_eq⟩ := blankEq_encodeRight_decomp bsz io_v.right hrt
      refine ⟨ir, hir, ?_⟩
      cases io_v with
      | mk qv hdv lv rv =>
        cases qv
        dsimp only [initWorkTape, initCfg, ioReading] at hhd hr_eq ⊢
        subst hhd hr_eq
        rfl
  obtain ⟨ir_z, hir_z, hio_end⟩ := hz_decomp
  have hinit_left : (initWorkTape z).left = [] := by cases z <;> rfl
  have hcfg_left : BlankEq c_end.io.left [] := hinit_left ▸ hcfg_end.2.2.1
  have hil_end : ∀ c ∈ c_end.io.left, c = none := blankEq_nil_allNone hcfg_left
  obtain ⟨il3, ir3, hil3, hir3, hrun3⟩ := pmap_phase3 h z [] c_end.io.left ir_z hil_end hir_z
    (w0Active [] (x.map some ++ [none]))
    { q := (), head := none, left := y.reverse.map some, right := [] } c_end.work
  rw [← hio_end, List.append_nil] at hrun3
  have hw1_move : applyTapeOp (some Stmt.moveLeft)
      { q := (), head := none, left := y.reverse.map some, right := [] } =
      w0Active y.reverse [none] := moveLeft_map_some y.reverse []
  rw [hw1_move] at hrun3
  rw [show ({ q := (), head := none, left := ([] : List Bool).map some, right := [] } : WorkTape) =
    emptyWorkTape from rfl] at hrun3
  obtain ⟨il4a, w1', hil4a, hrun4a⟩ := pmap_phase4_copyY h y.reverse [] il3 ir3 [none] hil3
    (w0Active [] (x.map some ++ [none]))
    { q := (), head := none, left := z.reverse.map some, right := [] } c_end.work
  rw [List.reverse_reverse, List.append_nil] at hrun4a
  rw [show ioBefore il3 [] ir3 = ioReading il3 [] ir3 from rfl] at hrun4a
  have hsep1 : stepMulti (pmapMultiMach h)
      { q := 15,
        io := { q := (), head := some false, left := il4a, right := encodeRight y ++ ir3 },
        work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
          { q := (), head := none, left := z.reverse.map some, right := [] } c_end.work } =
      some { q := 16,
             io := ioBefore il4a.tail (false :: y) ir3,
             work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
               { q := (), head := none, left := z.reverse.map some, right := [] } c_end.work } := by
    dsimp only [stepMulti, pmapMultiMach]
    rw [applyTapeOp_wrapWorks, moveLeft_ioWritten il4a hil4a false y ir3]
    rfl
  have hsep2 : stepMulti (pmapMultiMach h)
      { q := 16,
        io := ioBefore il4a.tail (false :: y) ir3,
        work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
          { q := (), head := none, left := z.reverse.map some, right := [] } c_end.work } =
      some { q := 17,
             io := { q := (), head := some true, left := il4a.tail, right := encodeRight (false :: y) ++ ir3 },
             work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
               { q := (), head := none, left := z.reverse.map some, right := [] } c_end.work } := by
    dsimp only [stepMulti, pmapMultiMach, ioBefore]
    rw [applyTapeOp_wrapWorks]
    rfl
  have hil4a_t : ∀ c ∈ il4a.tail, c = none := allNone_tail il4a hil4a
  have hsep3 : stepMulti (pmapMultiMach h)
      { q := 17,
        io := { q := (), head := some true, left := il4a.tail, right := encodeRight (false :: y) ++ ir3 },
        work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
          { q := (), head := none, left := z.reverse.map some, right := [] } c_end.work } =
      some { q := 18,
             io := ioBefore il4a.tail.tail (true :: false :: y) ir3,
             work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
               (w0Active z.reverse [none]) c_end.work } := by
    dsimp only [stepMulti, pmapMultiMach]
    rw [applyTapeOp_wrapWorks, moveLeft_ioWritten il4a.tail hil4a_t true (false :: y) ir3,
      moveLeft_map_some z.reverse []]
    rfl
  have hsep : runMultiClocked (pmapMultiMach h) 3
      { q := 15,
        io := { q := (), head := some false, left := il4a, right := encodeRight y ++ ir3 },
        work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
          { q := (), head := none, left := z.reverse.map some, right := [] } c_end.work } =
      ({ q := 18,
         io := ioBefore il4a.tail.tail (true :: false :: y) ir3,
         work := wrapWorks (w0Active [] (x.map some ++ [none])) w1'
           (w0Active z.reverse [none]) c_end.work }, 3) :=
    runMultiClocked_step (pmapMultiMach h) 2 hsep1
      (runMultiClocked_step (pmapMultiMach h) 1 hsep2
        (runMultiClocked_step (pmapMultiMach h) 0 hsep3 rfl))
  have hil4a_tt : ∀ c ∈ il4a.tail.tail, c = none := allNone_tail il4a.tail hil4a_t
  obtain ⟨il4b, w2', hil4b, hrun4b⟩ :=
    pmap_phase4_dblZ h z.reverse (true :: false :: y) il4a.tail.tail ir3 [none] hil4a_tt
      (w0Active [] (x.map some ++ [none])) w1' c_end.work
  rw [List.reverse_reverse] at hrun4b
  have hc12 := runMultiClocked_chain (pmapMultiMach h) s1 (2 * x.length + 1) _ _ hrun1
  rw [hrun2] at hc12
  have hc13 := runMultiClocked_chain (pmapMultiMach h) (s1 + (2 * x.length + 1)) (s_h + 1) _ _ hc12
  rw [hlift] at hc13
  have hc14 := runMultiClocked_chain (pmapMultiMach h) (s1 + (2 * x.length + 1) + (s_h + 1))
    (2 * z.length + 1) _ _ hc13
  rw [hrun3] at hc14
  have hc15 := runMultiClocked_chain (pmapMultiMach h)
    (s1 + (2 * x.length + 1) + (s_h + 1) + (2 * z.length + 1)) (2 * y.length + 1) _ _ hc14
  rw [show y.reverse.length = y.length from List.length_reverse] at hrun4a
  rw [hrun4a] at hc15
  have hc16 := runMultiClocked_chain (pmapMultiMach h)
    (s1 + (2 * x.length + 1) + (s_h + 1) + (2 * z.length + 1) + (2 * y.length + 1)) 3 _ _ hc15
  rw [hsep] at hc16
  have hc17 := runMultiClocked_chain (pmapMultiMach h)
    (s1 + (2 * x.length + 1) + (s_h + 1) + (2 * z.length + 1) + (2 * y.length + 1) + 3)
    (4 * z.reverse.length + 1) _ _ hc16
  rw [hrun4b] at hc17
  have hz_len : z.length ≤ s_h + x.length := by
    rw [hz_eq, hsh_eq]
    exact runMultiClocked_size_law h.mach h.start (h.fuel x) x
  have hdec_x : x.length ≤ w.length := (dec_length w).1
  have hdec_y : y.length ≤ w.length := (dec_length w).2
  have hz_rev : z.reverse.length = z.length := List.length_reverse
  let s_tot := s1 + (2 * x.length + 1) + (s_h + 1) + (2 * z.length + 1) +
    (2 * y.length + 1) + 3 + (4 * z.reverse.length + 1)
  have hs_bound : s_tot ≤ 12 * w.length + 7 * (multiTapeRun h x).2 + 11 := by
    omega
  refine ⟨s_tot, il4b, ir3, c_end.work, w0Active [] (x.map some ++ [none]), w1', w2',
    hil4b, hir3, hs_bound, ?_⟩
  change runMultiClocked (pmapMultiMach h) s_tot (initMultiCfg (3 + h.numWork) 0 w) =
    ({ q := 25,
       io := applyTapeOp (some Stmt.moveRight) (ioBefore il4b (tpair z y) ir3),
       work := wrapWorks (w0Active [] (x.map some ++ [none])) w1' w2' c_end.work }, s_tot)
  exact hc17

/-- Wrapper `MultiTapeTM0` implementing `PairTransport.pmap` on `multiTapeTm0CostModel`. -/
def pmapMultiTapeTM0 (h : MultiTapeTM0) : MultiTapeTM0 where
  numWork := 3 + h.numWork
  start := 0
  mach := pmapMultiMach h
  fuel w := 12 * w.length + 7 * h.fuel (dec w).1 + 12
  halted w := by
    obtain ⟨s_tot, il', ir', wh', w0', w1', w2', _, _, hs_bound, htrace⟩ :=
      pmapMultiTapeTM0_trace h w
    have hsh_le : (multiTapeRun h (dec w).1).2 ≤ h.fuel (dec w).1 :=
      runMultiClocked_steps_le h.mach (h.fuel (dec w).1) (initMultiCfg h.numWork h.start (dec w).1)
    have hs_le_fuel : s_tot ≤ 12 * w.length + 7 * h.fuel (dec w).1 + 12 := by omega
    obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hs_le_fuel
    change stepMulti (pmapMultiMach h)
      (runMultiClocked (pmapMultiMach h) (12 * w.length + 7 * h.fuel (dec w).1 + 12)
        (initMultiCfg (3 + h.numWork) 0 w)).1 = none
    rw [hextra, runMultiClocked_finish (pmapMultiMach h) s_tot extra _ _ htrace rfl]
    rfl
  clean w := by
    obtain ⟨s_tot, il', ir', wh', w0', w1', w2', hil', hir', hs_bound, htrace⟩ :=
      pmapMultiTapeTM0_trace h w
    have hsh_le : (multiTapeRun h (dec w).1).2 ≤ h.fuel (dec w).1 :=
      runMultiClocked_steps_le h.mach (h.fuel (dec w).1) (initMultiCfg h.numWork h.start (dec w).1)
    have hs_le_fuel : s_tot ≤ 12 * w.length + 7 * h.fuel (dec w).1 + 12 := by omega
    obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hs_le_fuel
    change CfgEq
      (runMultiClocked (pmapMultiMach h) (12 * w.length + 7 * h.fuel (dec w).1 + 12)
        (initMultiCfg (3 + h.numWork) 0 w)).1.io
      (initWorkTape (decodeCfg
        (runMultiClocked (pmapMultiMach h) (12 * w.length + 7 * h.fuel (dec w).1 + 12)
          (initMultiCfg (3 + h.numWork) 0 w)).1.io))
    rw [hextra, runMultiClocked_finish (pmapMultiMach h) s_tot extra _ _ htrace rfl]
    dsimp only
    have hcfg : CfgEq
        (applyTapeOp (some Stmt.moveRight) (ioBefore il' (tpair (multiTapeRun h (dec w).1).1 (dec w).2) ir'))
        (initWorkTape (tpair (multiTapeRun h (dec w).1).1 (dec w).2)) :=
      ioBefore_moveRight_cfgEq il' ir' (tpair (multiTapeRun h (dec w).1).1 (dec w).2) hil' hir'
    have hdec : decodeCfg
        (applyTapeOp (some Stmt.moveRight) (ioBefore il' (tpair (multiTapeRun h (dec w).1).1 (dec w).2) ir')) =
        tpair (multiTapeRun h (dec w).1).1 (dec w).2 := by
      rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
    rw [hdec]
    exact hcfg

theorem pmapMultiTapeTM0_out (h : MultiTapeTM0) (x y : List Bool) :
    multiTapeTm0CostModel.out (pmapMultiTapeTM0 h) (tpair x y) =
    tpair (multiTapeTm0CostModel.out h x) y := by
  let w := tpair x y
  obtain ⟨s_tot, il', ir', wh', w0', w1', w2', hil', hir', hs_bound, htrace⟩ :=
    pmapMultiTapeTM0_trace h w
  have hsh_le : (multiTapeRun h (dec w).1).2 ≤ h.fuel (dec w).1 :=
    runMultiClocked_steps_le h.mach (h.fuel (dec w).1) (initMultiCfg h.numWork h.start (dec w).1)
  have hs_le_fuel : s_tot ≤ 12 * w.length + 7 * h.fuel (dec w).1 + 12 := by omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hs_le_fuel
  change decodeCfg
    (runMultiClocked (pmapMultiMach h) ((pmapMultiTapeTM0 h).fuel w)
      (initMultiCfg (3 + h.numWork) 0 w)).1.io =
    tpair (multiTapeTm0CostModel.out h x) y
  have hfuel : (pmapMultiTapeTM0 h).fuel w = s_tot + extra := hextra
  rw [hfuel, runMultiClocked_finish (pmapMultiMach h) s_tot extra _ _ htrace rfl]
  dsimp only
  have hcfg : CfgEq
      (applyTapeOp (some Stmt.moveRight) (ioBefore il' (tpair (multiTapeRun h (dec w).1).1 (dec w).2) ir'))
      (initWorkTape (tpair (multiTapeRun h (dec w).1).1 (dec w).2)) :=
    ioBefore_moveRight_cfgEq il' ir' (tpair (multiTapeRun h (dec w).1).1 (dec w).2) hil' hir'
  rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
  have hdec_w : dec w = (x, y) := dec_tpair x y
  rw [hdec_w]
  rfl

theorem pmapMultiTapeTM0_steps_le (h : MultiTapeTM0) (w : List Bool) :
    multiTapeTm0CostModel.steps (pmapMultiTapeTM0 h) w ≤
    12 * w.length + 7 * multiTapeTm0CostModel.steps h (dec w).1 + 11 := by
  obtain ⟨s_tot, il', ir', wh', w0', w1', w2', _, _, hs_bound, htrace⟩ :=
    pmapMultiTapeTM0_trace h w
  have hsh_le : (multiTapeRun h (dec w).1).2 ≤ h.fuel (dec w).1 :=
    runMultiClocked_steps_le h.mach (h.fuel (dec w).1) (initMultiCfg h.numWork h.start (dec w).1)
  have hs_le_fuel : s_tot ≤ 12 * w.length + 7 * h.fuel (dec w).1 + 12 := by omega
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le hs_le_fuel
  change (runMultiClocked (pmapMultiMach h) ((pmapMultiTapeTM0 h).fuel w)
    (initMultiCfg (3 + h.numWork) 0 w)).2 ≤ _
  have hfuel : (pmapMultiTapeTM0 h).fuel w = s_tot + extra := hextra
  rw [hfuel, runMultiClocked_finish (pmapMultiMach h) s_tot extra _ _ htrace rfl]
  exact hs_bound

theorem pmapMultiTapeTM0_poly (h : MultiTapeTM0)
    (hp : PolyProg multiTapeTm0CostModel h) :
    PolyProg multiTapeTm0CostModel (pmapMultiTapeTM0 h) := by
  rcases hp with ⟨c, k, hc⟩
  refine ⟨7 * c + 12, max k 1, fun w => ?_⟩
  have hstep := pmapMultiTapeTM0_steps_le h w
  have hhw : multiTapeTm0CostModel.steps h (dec w).1 ≤ c * ((dec w).1.length + 1) ^ k :=
    hc (dec w).1
  have hdx : (dec w).1.length + 1 ≤ w.length + 1 := Nat.add_le_add_right (dec_length w).1 1
  have hpowx : ((dec w).1.length + 1) ^ k ≤ (w.length + 1) ^ k :=
    Nat.pow_le_pow_left hdx k
  have hpowk : (w.length + 1) ^ k ≤ (w.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left k 1)
  have hpow1 : w.length + 1 ≤ (w.length + 1) ^ max k 1 := by
    have h1 := Nat.pow_le_pow_right (Nat.succ_pos w.length) (Nat.le_max_right k 1)
    rwa [Nat.pow_one] at h1
  have hA : 7 * multiTapeTm0CostModel.steps h (dec w).1 ≤ 7 * c * (w.length + 1) ^ max k 1 := by
    have h1 : multiTapeTm0CostModel.steps h (dec w).1 ≤ c * (w.length + 1) ^ max k 1 :=
      Nat.le_trans hhw (Nat.le_trans (Nat.mul_le_mul_left c hpowx) (Nat.mul_le_mul_left c hpowk))
    calc 7 * multiTapeTm0CostModel.steps h (dec w).1
        ≤ 7 * (c * (w.length + 1) ^ max k 1) := Nat.mul_le_mul_left 7 h1
      _ = 7 * c * (w.length + 1) ^ max k 1 := (Nat.mul_assoc 7 c _).symm
  have hB : 12 * w.length + 11 ≤ 12 * (w.length + 1) ^ max k 1 := by omega
  calc multiTapeTm0CostModel.steps (pmapMultiTapeTM0 h) w
      ≤ 12 * w.length + 7 * multiTapeTm0CostModel.steps h (dec w).1 + 11 := hstep
    _ = (7 * multiTapeTm0CostModel.steps h (dec w).1) + (12 * w.length + 11) := by omega
    _ ≤ 7 * c * (w.length + 1) ^ max k 1 + 12 * (w.length + 1) ^ max k 1 := Nat.add_le_add hA hB
    _ = (7 * c + 12) * (w.length + 1) ^ max k 1 := (Nat.add_mul (7 * c) 12 _).symm

/-! #### Guard construction via `encGuard1` and `seqMultiTapeTM0` -/

private theorem allNone_nil_list : ∀ c ∈ ([] : List TmCell), c = none := fun _ h => by contradiction

private theorem moveRight_map_some_end (revXs : List Bool) (a : Bool) :
    applyTapeOp (some Stmt.moveRight)
      { q := (), head := some a, left := revXs.map some, right := [] } =
    { q := (), head := none, left := (a :: revXs).map some, right := [] } := rfl

private theorem applyTapeOp_work1 (op : Option (Stmt TmCell)) (w0 : WorkTape) :
    (fun (_ : Fin 1) => applyTapeOp op w0) = (fun _ => applyTapeOp op w0) := rfl

private def prependBitMach (b : Bool) : MultiMachine 1 :=
  fun q ioHd wh =>
    match q with
    | 0 =>
      match ioHd with
      | some a => some (1, some (Stmt.write none), fun _ => some (Stmt.write (some a)))
      | none => some (2, none, fun _ => some Stmt.moveLeft)
    | 1 => some (0, some Stmt.moveRight, fun _ => some Stmt.moveRight)
    | 2 =>
      match wh ⟨0, Nat.zero_lt_one⟩ with
      | some c => some (3, some (Stmt.write (some c)), fun _ => none)
      | none => some (4, some (Stmt.write (some b)), fun _ => none)
    | 3 => some (2, some Stmt.moveLeft, fun _ => some Stmt.moveLeft)
    | _ + 4 => none

private theorem prependBit_phase1 (b : Bool) (u revPrev : List Bool) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) :
    ∃ il', (∀ c ∈ il', c = none) ∧
      runMultiClocked (prependBitMach b) (2 * u.length + 1)
        { q := 0, io := ioReading il u [],
          work := fun _ => { q := (), head := none, left := revPrev.map some, right := [] } } =
      ({ q := 2, io := ioBefore il' [] [],
         work := fun _ => w0Active (u.reverse ++ revPrev) [none] },
       2 * u.length + 1) := by
  induction u generalizing revPrev il with
  | nil =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti (prependBitMach b)
        { q := 0, io := ioReading il [] [],
          work := fun _ => { q := (), head := none, left := revPrev.map some, right := [] } } =
        some { q := 2, io := ioBefore il [] [],
               work := fun _ => w0Active revPrev [none] } := by
      dsimp only [stepMulti, prependBitMach, ioReading, ioBefore]
      rw [applyTapeOp_work1, moveLeft_map_some revPrev []]
      rfl
    rw [show 2 * ([] : List Bool).length + 1 = 0 + 1 from rfl, List.reverse_nil, List.nil_append]
    exact runMultiClocked_step (prependBitMach b) 0 hstep rfl
  | cons a rest ih =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    obtain ⟨il', hil', hih⟩ := ih (a :: revPrev) (none :: il) hil1
    refine ⟨il', hil', ?_⟩
    have hs1 : stepMulti (prependBitMach b)
        { q := 0, io := ioReading il (a :: rest) [],
          work := fun _ => { q := (), head := none, left := revPrev.map some, right := [] } } =
        some { q := 1, io := { q := (), head := none, left := il, right := encodeRight rest ++ [] },
               work := fun _ => { q := (), head := some a, left := revPrev.map some, right := [] } } := by
      dsimp only [stepMulti, prependBitMach, ioReading, encodeRight_cons, List.cons_append]
      rfl
    have hs2 : stepMulti (prependBitMach b)
        { q := 1, io := { q := (), head := none, left := il, right := encodeRight rest ++ [] },
          work := fun _ => { q := (), head := some a, left := revPrev.map some, right := [] } } =
        some { q := 0, io := ioReading (none :: il) rest [],
               work := fun _ => { q := (), head := none, left := (a :: revPrev).map some, right := [] } } := by
      dsimp only [stepMulti, prependBitMach]
      rw [moveRight_ioBlank, applyTapeOp_work1, moveRight_map_some_end]
    have h2 := runMultiClocked_step (prependBitMach b) (2 * rest.length + 1) hs2 hih
    have h1 := runMultiClocked_step (prependBitMach b) ((2 * rest.length + 1) + 1) hs1 h2
    have hsteps : 2 * (a :: rest).length + 1 = ((2 * rest.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem prependBit_phase2 (b : Bool) (us acc : List Bool) (il r0 : List TmCell)
    (hil : ∀ c ∈ il, c = none) :
    ∃ il' w0', (∀ c ∈ il', c = none) ∧
      runMultiClocked (prependBitMach b) (2 * us.length + 1)
        { q := 2, io := ioBefore il acc [],
          work := fun _ => w0Active us r0 } =
      ({ q := 4, io := { q := (), head := some b, left := il', right := encodeRight (us.reverse ++ acc) ++ [] },
         work := fun _ => w0' },
       2 * us.length + 1) := by
  induction us generalizing acc il r0 with
  | nil =>
    refine ⟨il, w0Active [] r0, hil, ?_⟩
    have hstep : stepMulti (prependBitMach b)
        { q := 2, io := ioBefore il acc [], work := fun _ => w0Active [] r0 } =
        some { q := 4, io := { q := (), head := some b, left := il, right := encodeRight acc ++ [] },
               work := fun _ => w0Active [] r0 } := by
      dsimp only [stepMulti, prependBitMach, ioBefore, w0Active]
      rfl
    rw [show 2 * ([] : List Bool).length + 1 = 0 + 1 from rfl, List.reverse_nil, List.nil_append]
    exact runMultiClocked_step (prependBitMach b) 0 hstep rfl
  | cons a rest ih =>
    have hil1 : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    obtain ⟨il', w0', hil', hih⟩ := ih (a :: acc) il.tail (some a :: r0) hil1
    refine ⟨il', w0', hil', ?_⟩
    have hs1 : stepMulti (prependBitMach b)
        { q := 2, io := ioBefore il acc [], work := fun _ => w0Active (a :: rest) r0 } =
        some { q := 3, io := { q := (), head := some a, left := il, right := encodeRight acc ++ [] },
               work := fun _ => w0Active (a :: rest) r0 } := by
      dsimp only [stepMulti, prependBitMach, ioBefore, w0Active]
      rfl
    have hs2 : stepMulti (prependBitMach b)
        { q := 3, io := { q := (), head := some a, left := il, right := encodeRight acc ++ [] },
          work := fun _ => w0Active (a :: rest) r0 } =
        some { q := 2, io := ioBefore il.tail (a :: acc) [], work := fun _ => w0Active rest (some a :: r0) } := by
      dsimp only [stepMulti, prependBitMach]
      rw [moveLeft_ioWritten il hil a acc [], applyTapeOp_work1, moveLeft_w0Active_cons a rest r0]
    have h2 := runMultiClocked_step (prependBitMach b) (2 * rest.length + 1) hs2 hih
    have h1 := runMultiClocked_step (prependBitMach b) ((2 * rest.length + 1) + 1) hs1 h2
    have hsteps : 2 * (a :: rest).length + 1 = ((2 * rest.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem prependBit_trace (b : Bool) (w : List Bool) :
    ∃ il' w0', (∀ c ∈ il', c = none) ∧
      runMultiClocked (prependBitMach b) (4 * w.length + 2) (initMultiCfg 1 0 w) =
      ({ q := 4, io := { q := (), head := some b, left := il', right := encodeRight w ++ [] },
         work := fun _ => w0' },
       4 * w.length + 2) := by
  obtain ⟨il1, hil1, hp1⟩ := prependBit_phase1 b w [] [] allNone_nil_list
  rw [List.append_nil] at hp1
  have hinit_eq : initMultiCfg 1 0 w =
      { q := 0, io := ioReading [] w [],
        work := fun _ => { q := (), head := none, left := [].map some, right := [] } } := by
    dsimp only [initMultiCfg]
    rw [initWorkTape_eq_ioReading w]
    rfl
  rw [← hinit_eq] at hp1
  obtain ⟨il2, w0', hil2, hp2⟩ := prependBit_phase2 b w.reverse [] il1 [none] hil1
  rw [List.reverse_reverse, List.length_reverse] at hp2
  simp only [List.append_nil] at hp2 ⊢
  have hchain := runMultiClocked_chain (prependBitMach b) (2 * w.length + 1) (2 * w.length + 1) _ _ hp1
  rw [hp2] at hchain
  dsimp only at hchain
  have hsteps : 4 * w.length + 2 = (2 * w.length + 1) + (2 * w.length + 1) := by omega
  rw [hsteps]
  exact ⟨il2, w0', hil2, hchain⟩

/-- Prefix-bit prepender `MultiTapeTM0`: `w ↦ b :: w` in `4 * |w| + 2` steps. -/
def prependBitMultiTapeTM0 (b : Bool) : MultiTapeTM0 where
  numWork := 1
  start := 0
  mach := prependBitMach b
  fuel w := 4 * w.length + 2
  halted w := by
    obtain ⟨il', w0', _, htr⟩ := prependBit_trace b w
    change stepMulti (prependBitMach b)
      (runMultiClocked (prependBitMach b) (4 * w.length + 2) (initMultiCfg 1 0 w)).1 = none
    rw [htr]
    rfl
  clean w := by
    obtain ⟨il', w0', hil', htr⟩ := prependBit_trace b w
    change CfgEq
      (runMultiClocked (prependBitMach b) (4 * w.length + 2) (initMultiCfg 1 0 w)).1.io
      (initWorkTape (decodeCfg
        (runMultiClocked (prependBitMach b) (4 * w.length + 2) (initMultiCfg 1 0 w)).1.io))
    rw [htr]
    dsimp only
    have hcfg : CfgEq
        ({ q := (), head := some b, left := il', right := encodeRight w ++ [] } : WorkTape)
        (initWorkTape (b :: w)) :=
      ⟨rfl, rfl, allNone_blankEq hil', ⟨0, 0, List.append_nil _⟩⟩
    have hdec : decodeCfg
        ({ q := (), head := some b, left := il', right := encodeRight w ++ [] } : WorkTape) =
        b :: w := by
      rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
    rw [hdec]
    exact hcfg

theorem prependBitMultiTapeTM0_out (b : Bool) (w : List Bool) :
    multiTapeTm0CostModel.out (prependBitMultiTapeTM0 b) w = b :: w := by
  obtain ⟨il', w0', hil', htr⟩ := prependBit_trace b w
  change decodeCfg
    (runMultiClocked (prependBitMach b) (4 * w.length + 2) (initMultiCfg 1 0 w)).1.io = b :: w
  rw [htr]
  dsimp only
  have hcfg : CfgEq
      ({ q := (), head := some b, left := il', right := encodeRight w ++ [] } : WorkTape)
      (initWorkTape (b :: w)) :=
    ⟨rfl, rfl, allNone_blankEq hil', ⟨0, 0, List.append_nil _⟩⟩
  rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]

theorem prependBitMultiTapeTM0_steps_le (b : Bool) (w : List Bool) :
    multiTapeTm0CostModel.steps (prependBitMultiTapeTM0 b) w ≤ 4 * w.length + 2 := by
  change (runMultiClocked (prependBitMach b) (4 * w.length + 2) (initMultiCfg 1 0 w)).2 ≤ _
  exact runMultiClocked_steps_le _ _ _

theorem prependBitMultiTapeTM0_poly (b : Bool) :
    PolyProg multiTapeTm0CostModel (prependBitMultiTapeTM0 b) :=
  ⟨4, 1, fun w => by
    have h := prependBitMultiTapeTM0_steps_le b w
    rw [Nat.pow_one]
    omega⟩

private def repeatPrependTrue : Nat → MultiTapeTM0 → MultiTapeTM0
  | 0, m => m
  | n + 1, m => seqMultiTapeTM0 (prependBitMultiTapeTM0 true) (repeatPrependTrue n m)

private theorem repeatPrependTrue_out (n : Nat) (m : MultiTapeTM0) (w : List Bool) :
    multiTapeTm0CostModel.out (repeatPrependTrue n m) w =
      List.replicate n true ++ multiTapeTm0CostModel.out m w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (multiTapeRun (seqMultiTapeTM0 (prependBitMultiTapeTM0 true) (repeatPrependTrue n m)) w).1 = _
    rw [seqMultiTapeTM0_out]
    change multiTapeTm0CostModel.out (prependBitMultiTapeTM0 true)
        (multiTapeTm0CostModel.out (repeatPrependTrue n m) w) = _
    rw [prependBitMultiTapeTM0_out, ih, List.replicate_succ, List.cons_append]

private theorem repeatPrependTrue_poly (n : Nat) {m : MultiTapeTM0}
    (hm : PolyProg multiTapeTm0CostModel m) :
    PolyProg multiTapeTm0CostModel (repeatPrependTrue n m) := by
  induction n with
  | zero => exact hm
  | succ n ih => exact comp_poly ih (prependBitMultiTapeTM0_poly true)

/-- Flat unary-prefix guard encoding: `m` leading `true` bits, separator `false`, then payload `w`. -/
def encGuard1 (m : Nat) (w : List Bool) : List Bool :=
  List.replicate m true ++ false :: w

/-- Initializes `encGuard1` bound to `c` on input `w`: outputs `List.replicate c true ++ false :: w`. -/
def initGuard1MultiTapeTM0 (c : Nat) : MultiTapeTM0 :=
  repeatPrependTrue c (prependBitMultiTapeTM0 false)

theorem initGuard1MultiTapeTM0_out (c : Nat) (w : List Bool) :
    multiTapeTm0CostModel.out (initGuard1MultiTapeTM0 c) w = encGuard1 c w := by
  unfold initGuard1MultiTapeTM0 encGuard1
  rw [repeatPrependTrue_out]
  change List.replicate c true ++ multiTapeTm0CostModel.out (prependBitMultiTapeTM0 false) w = _
  rw [prependBitMultiTapeTM0_out]

theorem initGuard1MultiTapeTM0_poly (c : Nat) :
    PolyProg multiTapeTm0CostModel (initGuard1MultiTapeTM0 c) :=
  repeatPrependTrue_poly c (prependBitMultiTapeTM0_poly false)

/-! ##### Shared `WorkTape` 3-tuple helpers and `encGuard1` step multiplier -/

private def work3 (w0 w1 w2 : WorkTape) : Fin 3 → WorkTape
  | ⟨0, _⟩ => w0
  | ⟨1, _⟩ => w1
  | ⟨_ + 2, _⟩ => w2

private def op3 (o0 o1 o2 : Option (Stmt TmCell)) : Fin 3 → Option (Stmt TmCell)
  | ⟨0, _⟩ => o0
  | ⟨1, _⟩ => o1
  | ⟨_ + 2, _⟩ => o2

private theorem work3_all_empty :
    work3 emptyWorkTape emptyWorkTape emptyWorkTape = (fun _ : Fin 3 => emptyWorkTape) := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | i <;> first | rfl | omega

private theorem applyTapeOp_work3 (o0 o1 o2 : Option (Stmt TmCell)) (w0 w1 w2 : WorkTape) :
    (fun i : Fin 3 => applyTapeOp (op3 o0 o1 o2 i) (work3 w0 w1 w2 i)) =
    work3 (applyTapeOp o0 w0) (applyTapeOp o1 w1) (applyTapeOp o2 w2) := by
  funext ⟨i, hi⟩
  rcases i with _ | _ | i <;> first | rfl | omega

private theorem work3_zero (w0 w1 w2 : WorkTape) : work3 w0 w1 w2 ⟨0, by decide⟩ = w0 := rfl
private theorem work3_one (w0 w1 w2 : WorkTape) : work3 w0 w1 w2 ⟨1, by decide⟩ = w1 := rfl
private theorem work3_two (w0 w1 w2 : WorkTape) : work3 w0 w1 w2 ⟨2, by decide⟩ = w2 := rfl

private theorem work3_zero_head (w0 w1 w2 : WorkTape) (h : 0 < 3) :
    (work3 w0 w1 w2 ⟨0, h⟩).head = w0.head := rfl
private theorem work3_one_head (w0 w1 w2 : WorkTape) (h : 1 < 3) :
    (work3 w0 w1 w2 ⟨1, h⟩).head = w1.head := rfl
private theorem work3_two_head (w0 w1 w2 : WorkTape) (h : 2 < 3) :
    (work3 w0 w1 w2 ⟨2, h⟩).head = w2.head := rfl

private def splitLeadingTrues : List Bool → Nat × Option (List Bool)
  | [] => (0, none)
  | false :: rest => (0, some rest)
  | true :: rest =>
    let p := splitLeadingTrues rest
    (p.1 + 1, p.2)

private theorem splitLeadingTrues_encGuard1 (m : Nat) (w : List Bool) :
    splitLeadingTrues (encGuard1 m w) = (m, some w) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [encGuard1, List.replicate_succ, List.cons_append, splitLeadingTrues] at ih ⊢
    rw [ih]

private theorem splitLeadingTrues_le (v : List Bool) :
    (splitLeadingTrues v).1 ≤ v.length := by
  induction v with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    cases b with
    | false => exact Nat.zero_le _
    | true =>
      dsimp only [splitLeadingTrues, List.length_cons]
      omega

private theorem splitLeadingTrues_some_length (v rest : List Bool)
    (h : (splitLeadingTrues v).2 = some rest) :
    (splitLeadingTrues v).1 + 1 + rest.length = v.length := by
  induction v with
  | nil => cases h
  | cons b bs ih =>
    cases b with
    | false =>
      dsimp only [splitLeadingTrues] at h ⊢
      injection h with hr
      subst hr
      simp only [List.length_cons]; omega
    | true =>
      dsimp only [splitLeadingTrues, List.length_cons] at h ⊢
      have := ih h
      omega

private def unaryWorkTape (m : Nat) (l0 r0 : List TmCell) : WorkTape :=
  { q := (), head := none, left := List.replicate m (some true) ++ l0, right := r0 }

private theorem unaryWorkTape_empty (m : Nat) :
    unaryWorkTape m [] [] =
      { q := (), head := none, left := List.replicate m (some true), right := [] } := by
  dsimp only [unaryWorkTape]
  rw [List.append_nil]

private theorem moveLeft_unaryWorkTape (m : Nat) (l0 r0 : List TmCell) (hl0 : ∀ c ∈ l0, c = none) :
    applyTapeOp (some Stmt.moveLeft) (unaryWorkTape m l0 r0) =
    match m with
    | 0 => { q := (), head := none, left := l0.tail, right := none :: r0 }
    | m' + 1 => { q := (), head := some true, left := List.replicate m' (some true) ++ l0, right := none :: r0 } := by
  cases m with
  | zero =>
    dsimp only [unaryWorkTape, List.replicate_zero, List.nil_append]
    cases l0 with
    | nil => rfl
    | cons c cs =>
      have hc : c = none := hl0 c (List.mem_cons_self ..)
      subst hc
      rfl
  | succ m' => rfl

private theorem moveRight_map_some_unary (k : Nat) :
    applyTapeOp (some Stmt.moveRight)
      { q := (), head := some true, left := List.replicate k (some true), right := [] } =
    { q := (), head := none, left := List.replicate (k + 1) (some true), right := [] } := rfl

private def w0InnerLeft (rem done : Nat) (l0 r0 : List TmCell) : WorkTape :=
  match rem with
  | 0 => { q := (), head := none, left := l0.tail, right := List.replicate done (some true) ++ (none :: r0) }
  | k + 1 =>
    { q := (), head := some true, left := List.replicate k (some true) ++ l0,
      right := List.replicate done (some true) ++ (none :: r0) }

private theorem moveLeft_w0InnerLeft (k done : Nat) (l0 r0 : List TmCell)
    (hl0 : ∀ c ∈ l0, c = none) :
    applyTapeOp (some Stmt.moveLeft) (w0InnerLeft (k + 1) done l0 r0) =
      w0InnerLeft k (done + 1) l0 r0 := by
  cases k with
  | zero =>
    dsimp only [w0InnerLeft, List.replicate_zero, List.nil_append]
    cases l0 with
    | nil => rfl
    | cons c cs =>
      have hc : c = none := hl0 c (List.mem_cons_self ..)
      subst hc
      simp only [applyTapeOp, step, singleTapeMach, List.tail_cons, List.replicate_succ, List.cons_append]
      rfl
  | succ k' =>
    dsimp only [w0InnerLeft, List.replicate_succ, List.cons_append, applyTapeOp, step, singleTapeMach]
    rfl

private def w0Rewind (doneCount rem : Nat) (l0' r0 : List TmCell) : WorkTape :=
  match rem with
  | 0 => { q := (), head := none, left := List.replicate doneCount (some true) ++ l0', right := r0 }
  | k + 1 =>
    { q := (), head := some true, left := List.replicate doneCount (some true) ++ l0',
      right := List.replicate k (some true) ++ (none :: r0) }

private theorem moveRight_w0Rewind (doneCount k : Nat) (l0' r0 : List TmCell) :
    applyTapeOp (some Stmt.moveRight) (w0Rewind doneCount (k + 1) l0' r0) =
      w0Rewind (doneCount + 1) k l0' r0 := by
  cases k with
  | zero => rfl
  | succ k' => rfl

private theorem moveRight_w0InnerLeft_zero (done : Nat) (l0 r0 : List TmCell) :
    applyTapeOp (some Stmt.moveRight) (w0InnerLeft 0 (done + 1) l0 r0) =
      w0Rewind 0 (done + 1) (none :: l0.tail) r0 := rfl

private theorem replicate_true_append_cons (k : Nat) (acc : List Bool) :
    List.replicate k true ++ true :: acc = List.replicate (k + 1) true ++ acc := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (true :: ·) ih

private theorem replicate_true_add (a b : Nat) :
    List.replicate a true ++ List.replicate b true = List.replicate (a + b) true := by
  induction a with
  | zero => simp only [List.replicate_zero, List.nil_append, Nat.zero_add]
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, ih, show a + 1 + b = (a + b) + 1 by omega,
      List.replicate_succ]

private def mulByXSuccMach : MultiMachine 3 :=
  fun q ioHd wh =>
    match q with
    -- States 0..2: scan leading trues onto w0; on false push 1 true onto w2 and move to state 3
    | 0 =>
      match ioHd with
      | some true => some (1, some (Stmt.write none), op3 (some (Stmt.write (some true))) none none)
      | some false => some (2, some (Stmt.write none), op3 none none (some (Stmt.write (some true))))
      | none => none
    | 1 => some (0, some Stmt.moveRight, op3 (some Stmt.moveRight) none none)
    | 2 => some (3, some Stmt.moveRight, op3 none none (some Stmt.moveRight))
    -- States 3..10: scan `rest` pairs onto `w1`, adding 1 true onto `w2` per equal pair `(a = b)`
    | 3 =>
      match ioHd with
      | some false => some (4, some (Stmt.write none), op3 none (some (Stmt.write (some false))) none)
      | some true => some (5, some (Stmt.write none), op3 none (some (Stmt.write (some true))) none)
      | none => some (11, none, op3 none (some Stmt.moveLeft) none)
    | 4 => some (6, some Stmt.moveRight, op3 none (some Stmt.moveRight) none)
    | 5 => some (7, some Stmt.moveRight, op3 none (some Stmt.moveRight) none)
    | 6 =>
      match ioHd with
      | some false =>
        some (8, some (Stmt.write none), op3 none (some (Stmt.write (some false))) (some (Stmt.write (some true))))
      | some true => some (9, some (Stmt.write none), op3 none (some (Stmt.write (some true))) none)
      | none => some (11, none, op3 none (some Stmt.moveLeft) none)
    | 7 =>
      match ioHd with
      | some true =>
        some (8, some (Stmt.write none), op3 none (some (Stmt.write (some true))) (some (Stmt.write (some true))))
      | some false => some (9, some (Stmt.write none), op3 none (some (Stmt.write (some false))) none)
      | none => some (11, none, op3 none (some Stmt.moveLeft) none)
    | 8 => some (3, some Stmt.moveRight, op3 none (some Stmt.moveRight) (some Stmt.moveRight))
    | 9 => some (10, some Stmt.moveRight, op3 none (some Stmt.moveRight) none)
    | 10 =>
      match ioHd with
      | some b => some (9, some (Stmt.write none), op3 none (some (Stmt.write (some b))) none)
      | none => some (11, none, op3 none (some Stmt.moveLeft) none)
    -- States 11..13: copy `rest` backwards from w1 onto IO, then emit separator `false`
    | 11 =>
      match wh ⟨1, by decide⟩ with
      | some b => some (12, some (Stmt.write (some b)), op3 none none none)
      | none => some (13, some (Stmt.write (some false)), op3 none none none)
    | 12 => some (11, some Stmt.moveLeft, op3 none (some Stmt.moveLeft) none)
    | 13 => some (14, some Stmt.moveLeft, op3 none none none)
    -- States 14..19: multiply unary w2 (`|x|+1`) by unary w0 (`m`), emitting trues onto IO
    | 14 => some (15, none, op3 none none (some Stmt.moveLeft))
    | 15 =>
      match wh ⟨2, by decide⟩ with
      | some _ => some (16, none, op3 (some Stmt.moveLeft) none none)
      | none => some (20, some Stmt.moveRight, op3 none none none)
    | 16 =>
      match wh ⟨0, by decide⟩ with
      | some _ => some (17, some (Stmt.write (some true)), op3 none none none)
      | none => some (14, none, op3 none none none)
    | 17 => some (18, some Stmt.moveLeft, op3 (some Stmt.moveLeft) none none)
    | 18 =>
      match wh ⟨0, by decide⟩ with
      | some _ => some (17, some (Stmt.write (some true)), op3 none none none)
      | none => some (19, none, op3 (some Stmt.moveRight) none none)
    | 19 =>
      match wh ⟨0, by decide⟩ with
      | some _ => some (19, none, op3 (some Stmt.moveRight) none none)
      | none => some (14, none, op3 none none none)
    | _ + 20 => none

private theorem mulByXSucc_readM (v : List Bool) (m0 : Nat) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) :
    let p := splitLeadingTrues v
    match p.2 with
    | none =>
      ∃ il', (∀ c ∈ il', c = none) ∧
        runMultiClocked mulByXSuccMach (2 * p.1)
          { q := 0, io := ioReading il v [],
            work := work3 (unaryWorkTape m0 [] []) emptyWorkTape emptyWorkTape } =
        ({ q := 0, io := ioReading il' [] [],
           work := work3 (unaryWorkTape (m0 + p.1) [] []) emptyWorkTape emptyWorkTape },
         2 * p.1)
    | some rest =>
      ∃ il', (∀ c ∈ il', c = none) ∧
        runMultiClocked mulByXSuccMach (2 * p.1 + 2)
          { q := 0, io := ioReading il v [],
            work := work3 (unaryWorkTape m0 [] []) emptyWorkTape emptyWorkTape } =
        ({ q := 3, io := ioReading il' rest [],
           work := work3 (unaryWorkTape (m0 + p.1) [] []) emptyWorkTape (unaryWorkTape 1 [] []) },
         2 * p.1 + 2) := by
  induction v generalizing m0 il with
  | nil =>
    refine ⟨il, hil, ?_⟩
    simp only [splitLeadingTrues, Nat.mul_zero, Nat.add_zero]
    rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
      refine ⟨none :: il, hil1, ?_⟩
      have hs1 : stepMulti mulByXSuccMach
          { q := 0, io := ioReading il (false :: bs) [],
            work := work3 (unaryWorkTape m0 [] []) emptyWorkTape emptyWorkTape } =
          some { q := 2, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
                 work := work3 (unaryWorkTape m0 [] []) emptyWorkTape
                   { q := (), head := some true, left := [], right := [] } } := by
        dsimp only [stepMulti, mulByXSuccMach, ioReading, encodeRight_cons, List.cons_append]
        rw [applyTapeOp_work3]
        rfl
      have hs2 : stepMulti mulByXSuccMach
          { q := 2, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
            work := work3 (unaryWorkTape m0 [] []) emptyWorkTape
              { q := (), head := some true, left := [], right := [] } } =
          some { q := 3, io := ioReading (none :: il) bs [],
                 work := work3 (unaryWorkTape m0 [] []) emptyWorkTape (unaryWorkTape 1 [] []) } := by
        dsimp only [stepMulti, mulByXSuccMach]
        rw [moveRight_ioBlank, applyTapeOp_work3]
        rfl
      have h2 := runMultiClocked_step mulByXSuccMach 0 hs2 rfl
      have h1 := runMultiClocked_step mulByXSuccMach 1 hs1 h2
      dsimp only [splitLeadingTrues]
      rw [show 2 * 0 + 2 = 2 from rfl, Nat.add_zero]
      exact h1
    | true =>
      have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
      have hs1 : stepMulti mulByXSuccMach
          { q := 0, io := ioReading il (true :: bs) [],
            work := work3 (unaryWorkTape m0 [] []) emptyWorkTape emptyWorkTape } =
          some { q := 1, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
                 work := work3 { q := (), head := some true, left := List.replicate m0 (some true), right := [] }
                   emptyWorkTape emptyWorkTape } := by
        dsimp only [stepMulti, mulByXSuccMach, ioReading, encodeRight_cons, List.cons_append]
        rw [applyTapeOp_work3, unaryWorkTape_empty]
        rfl
      have hs2 : stepMulti mulByXSuccMach
          { q := 1, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
            work := work3 { q := (), head := some true, left := List.replicate m0 (some true), right := [] }
              emptyWorkTape emptyWorkTape } =
          some { q := 0, io := ioReading (none :: il) bs [],
                 work := work3 (unaryWorkTape (m0 + 1) [] []) emptyWorkTape emptyWorkTape } := by
        dsimp only [stepMulti, mulByXSuccMach]
        rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_unary, unaryWorkTape_empty]
        rfl
      have hih := ih (m0 + 1) (none :: il) hil1
      dsimp only [splitLeadingTrues] at hih ⊢
      cases hrem : (splitLeadingTrues bs).2 with
      | none =>
        rw [hrem] at hih
        obtain ⟨il', hil', hrun⟩ := hih
        refine ⟨il', hil', ?_⟩
        have h2 := runMultiClocked_step mulByXSuccMach (2 * (splitLeadingTrues bs).1) hs2 hrun
        have h1 := runMultiClocked_step mulByXSuccMach (2 * (splitLeadingTrues bs).1 + 1) hs1 h2
        rw [show 2 * ((splitLeadingTrues bs).1 + 1) = (2 * (splitLeadingTrues bs).1 + 1) + 1 by omega,
          show m0 + ((splitLeadingTrues bs).1 + 1) = (m0 + 1) + (splitLeadingTrues bs).1 by omega]
        exact h1
      | some rest =>
        rw [hrem] at hih
        obtain ⟨il', hil', hrun⟩ := hih
        refine ⟨il', hil', ?_⟩
        have h2 := runMultiClocked_step mulByXSuccMach (2 * (splitLeadingTrues bs).1 + 2) hs2 hrun
        have h1 := runMultiClocked_step mulByXSuccMach (2 * (splitLeadingTrues bs).1 + 3) hs1 h2
        rw [show 2 * ((splitLeadingTrues bs).1 + 1) + 2 = (2 * (splitLeadingTrues bs).1 + 3) + 1 by omega,
          show m0 + ((splitLeadingTrues bs).1 + 1) = (m0 + 1) + (splitLeadingTrues bs).1 by omega]
        exact h1

private theorem mulByXSucc_copyTail (u acc1 : List Bool) (c2 : Nat) (w0 : WorkTape) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) :
    ∃ il', (∀ c ∈ il', c = none) ∧
      runMultiClocked mulByXSuccMach (2 * u.length + 1)
        { q := 10, io := ioReading il u [],
          work := work3 w0 { q := (), head := none, left := acc1.map some, right := [] } (unaryWorkTape c2 [] []) } =
      ({ q := 11, io := ioBefore il' [] [],
         work := work3 w0 (w0Active (u.reverse ++ acc1) [none]) (unaryWorkTape c2 [] []) },
       2 * u.length + 1) := by
  induction u generalizing acc1 il with
  | nil =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti mulByXSuccMach
        { q := 10, io := ioReading il [] [],
          work := work3 w0 { q := (), head := none, left := acc1.map some, right := [] } (unaryWorkTape c2 [] []) } =
        some { q := 11, io := ioBefore il [] [],
               work := work3 w0 (w0Active acc1 [none]) (unaryWorkTape c2 [] []) } := by
      dsimp only [stepMulti, mulByXSuccMach, ioReading, ioBefore]
      rw [applyTapeOp_work3, moveLeft_map_some acc1 []]
      rfl
    rw [show 2 * ([] : List Bool).length + 1 = 0 + 1 from rfl, List.reverse_nil, List.nil_append]
    exact runMultiClocked_step mulByXSuccMach 0 hstep rfl
  | cons a rest ih =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    obtain ⟨il', hil', hih⟩ := ih (a :: acc1) (none :: il) hil1
    refine ⟨il', hil', ?_⟩
    have hs1 : stepMulti mulByXSuccMach
        { q := 10, io := ioReading il (a :: rest) [],
          work := work3 w0 { q := (), head := none, left := acc1.map some, right := [] } (unaryWorkTape c2 [] []) } =
        some { q := 9, io := { q := (), head := none, left := il, right := encodeRight rest ++ [] },
               work := work3 w0 { q := (), head := some a, left := acc1.map some, right := [] }
                 (unaryWorkTape c2 [] []) } := by
      dsimp only [stepMulti, mulByXSuccMach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]
      rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := 9, io := { q := (), head := none, left := il, right := encodeRight rest ++ [] },
          work := work3 w0 { q := (), head := some a, left := acc1.map some, right := [] }
            (unaryWorkTape c2 [] []) } =
        some { q := 10, io := ioReading (none :: il) rest [],
               work := work3 w0 { q := (), head := none, left := (a :: acc1).map some, right := [] }
                 (unaryWorkTape c2 [] []) } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]
      rfl
    have h2 := runMultiClocked_step mulByXSuccMach (2 * rest.length + 1) hs2 hih
    have h1 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 1) + 1) hs1 h2
    have hsteps : 2 * (a :: rest).length + 1 = ((2 * rest.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem mulByXSucc_readRest (u acc1 : List Bool) (c2 : Nat) (w0 : WorkTape) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) :
    ∃ il', (∀ c ∈ il', c = none) ∧
      runMultiClocked mulByXSuccMach (2 * u.length + 1)
        { q := 3, io := ioReading il u [],
          work := work3 w0 { q := (), head := none, left := acc1.map some, right := [] } (unaryWorkTape c2 [] []) } =
      ({ q := 11, io := ioBefore il' [] [],
         work := work3 w0 (w0Active (u.reverse ++ acc1) [none]) (unaryWorkTape (c2 + (dec u).1.length) [] []) },
       2 * u.length + 1) := by
  match u with
  | [] =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti mulByXSuccMach
        { q := 3, io := ioReading il [] [],
          work := work3 w0 { q := (), head := none, left := acc1.map some, right := [] } (unaryWorkTape c2 [] []) } =
        some { q := 11, io := ioBefore il [] [],
               work := work3 w0 (w0Active acc1 [none]) (unaryWorkTape c2 [] []) } := by
      dsimp only [stepMulti, mulByXSuccMach, ioReading, ioBefore]
      rw [applyTapeOp_work3, moveLeft_map_some acc1 []]
      rfl
    rw [show 2 * ([] : List Bool).length + 1 = 0 + 1 from rfl, List.reverse_nil, List.nil_append,
      show (dec []).1.length = 0 from rfl, Nat.add_zero]
    exact runMultiClocked_step mulByXSuccMach 0 hstep rfl
  | [a] =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    refine ⟨none :: il, hil1, ?_⟩
    have hs1 : stepMulti mulByXSuccMach
        { q := 3, io := ioReading il [a] [],
          work := work3 w0 { q := (), head := none, left := acc1.map some, right := [] } (unaryWorkTape c2 [] []) } =
        some { q := cond a 5 4,
               io := { q := (), head := none, left := il, right := [] },
               work := work3 w0 { q := (), head := some a, left := acc1.map some, right := [] }
                 (unaryWorkTape c2 [] []) } := by
      cases a <;> dsimp only [stepMulti, mulByXSuccMach, ioReading, encodeRight_nil, List.nil_append] <;>
        rw [applyTapeOp_work3] <;> rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := cond a 5 4,
          io := { q := (), head := none, left := il, right := [] },
          work := work3 w0 { q := (), head := some a, left := acc1.map some, right := [] }
            (unaryWorkTape c2 [] []) } =
        some { q := cond a 7 6,
               io := ioReading (none :: il) [] [],
               work := work3 w0 { q := (), head := none, left := (a :: acc1).map some, right := [] }
                 (unaryWorkTape c2 [] []) } := by
      cases a <;> dsimp only [stepMulti, mulByXSuccMach, cond, ioReading] <;>
        rw [applyTapeOp_work3, moveRight_map_some_end] <;> rfl
    have hs3 : stepMulti mulByXSuccMach
        { q := cond a 7 6,
          io := ioReading (none :: il) [] [],
          work := work3 w0 { q := (), head := none, left := (a :: acc1).map some, right := [] }
            (unaryWorkTape c2 [] []) } =
        some { q := 11, io := ioBefore (none :: il) [] [],
               work := work3 w0 (w0Active (a :: acc1) [none]) (unaryWorkTape c2 [] []) } := by
      cases a <;> dsimp only [stepMulti, mulByXSuccMach, cond, ioReading, ioBefore] <;>
        rw [applyTapeOp_work3, moveLeft_map_some (_ :: acc1) []] <;> rfl
    have h3 := runMultiClocked_step mulByXSuccMach 0 hs3 rfl
    have h2 := runMultiClocked_step mulByXSuccMach 1 hs2 h3
    have h1 := runMultiClocked_step mulByXSuccMach 2 hs1 h2
    rw [show 2 * ([a] : List Bool).length + 1 = 3 from rfl,
      show [a].reverse ++ acc1 = a :: acc1 from rfl,
      show (dec [a]).1.length = 0 from rfl, Nat.add_zero]
    exact h1
  | a :: b :: rest =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    have hil2 : ∀ c ∈ (none :: none :: il), c = none := allNone_cons_none rfl hil1
    have hs1 : stepMulti mulByXSuccMach
        { q := 3, io := ioReading il (a :: b :: rest) [],
          work := work3 w0 { q := (), head := none, left := acc1.map some, right := [] } (unaryWorkTape c2 [] []) } =
        some { q := cond a 5 4,
               io := { q := (), head := none, left := il, right := encodeRight (b :: rest) ++ [] },
               work := work3 w0 { q := (), head := some a, left := acc1.map some, right := [] }
                 (unaryWorkTape c2 [] []) } := by
      cases a <;> dsimp only [stepMulti, mulByXSuccMach, ioReading, encodeRight_cons, List.cons_append] <;>
        rw [applyTapeOp_work3] <;> rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := cond a 5 4,
          io := { q := (), head := none, left := il, right := encodeRight (b :: rest) ++ [] },
          work := work3 w0 { q := (), head := some a, left := acc1.map some, right := [] }
            (unaryWorkTape c2 [] []) } =
        some { q := cond a 7 6,
               io := ioReading (none :: il) (b :: rest) [],
               work := work3 w0 { q := (), head := none, left := (a :: acc1).map some, right := [] }
                 (unaryWorkTape c2 [] []) } := by
      cases a <;> dsimp only [stepMulti, mulByXSuccMach, cond] <;>
        rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end] <;> rfl
    by_cases hab : a = b
    · subst hab
      have hs3 : stepMulti mulByXSuccMach
          { q := cond a 7 6,
            io := ioReading (none :: il) (a :: rest) [],
            work := work3 w0 { q := (), head := none, left := (a :: acc1).map some, right := [] }
              (unaryWorkTape c2 [] []) } =
          some { q := 8, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
                 work := work3 w0 { q := (), head := some a, left := (a :: acc1).map some, right := [] }
                   { q := (), head := some true, left := List.replicate c2 (some true), right := [] } } := by
        cases a <;> dsimp only [stepMulti, mulByXSuccMach, cond, ioReading, encodeRight_cons, List.cons_append] <;>
          rw [applyTapeOp_work3, unaryWorkTape_empty] <;> rfl
      have hs4 : stepMulti mulByXSuccMach
          { q := 8, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
            work := work3 w0 { q := (), head := some a, left := (a :: acc1).map some, right := [] }
              { q := (), head := some true, left := List.replicate c2 (some true), right := [] } } =
          some { q := 3, io := ioReading (none :: none :: il) rest [],
                 work := work3 w0 { q := (), head := none, left := (a :: a :: acc1).map some, right := [] }
                   (unaryWorkTape (c2 + 1) [] []) } := by
        dsimp only [stepMulti, mulByXSuccMach]
        rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end, moveRight_map_some_unary,
          unaryWorkTape_empty]
        rfl
      obtain ⟨il', hil', hih⟩ := mulByXSucc_readRest rest (a :: a :: acc1) (c2 + 1) w0 (none :: none :: il) hil2
      refine ⟨il', hil', ?_⟩
      have h4 := runMultiClocked_step mulByXSuccMach (2 * rest.length + 1) hs4 hih
      have h3 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 1) + 1) hs3 h4
      have h2 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 1) + 2) hs2 h3
      have h1 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 1) + 3) hs1 h2
      rw [show 2 * (a :: a :: rest).length + 1 = ((2 * rest.length + 1) + 3) + 1 by
          simp only [List.length_cons]; omega,
        show (dec (a :: a :: rest)).1.length = (dec rest).1.length + 1 by
          simp only [dec, if_true, List.length_cons],
        show c2 + ((dec rest).1.length + 1) = (c2 + 1) + (dec rest).1.length by omega]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h1 ⊢
      exact h1
    · have hs3 : stepMulti mulByXSuccMach
          { q := cond a 7 6,
            io := ioReading (none :: il) (b :: rest) [],
            work := work3 w0 { q := (), head := none, left := (a :: acc1).map some, right := [] }
              (unaryWorkTape c2 [] []) } =
          some { q := 9, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
                 work := work3 w0 { q := (), head := some b, left := (a :: acc1).map some, right := [] }
                   (unaryWorkTape c2 [] []) } := by
        cases a <;> cases b <;> first | exact absurd rfl hab |
          (dsimp only [stepMulti, mulByXSuccMach, cond, ioReading, encodeRight_cons, List.cons_append];
           rw [applyTapeOp_work3]; rfl)
      have hs4 : stepMulti mulByXSuccMach
          { q := 9, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
            work := work3 w0 { q := (), head := some b, left := (a :: acc1).map some, right := [] }
              (unaryWorkTape c2 [] []) } =
          some { q := 10, io := ioReading (none :: none :: il) rest [],
                 work := work3 w0 { q := (), head := none, left := (b :: a :: acc1).map some, right := [] }
                   (unaryWorkTape c2 [] []) } := by
        dsimp only [stepMulti, mulByXSuccMach]
        rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]
        rfl
      obtain ⟨il', hil', hih⟩ := mulByXSucc_copyTail rest (b :: a :: acc1) c2 w0 (none :: none :: il) hil2
      refine ⟨il', hil', ?_⟩
      have h4 := runMultiClocked_step mulByXSuccMach (2 * rest.length + 1) hs4 hih
      have h3 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 1) + 1) hs3 h4
      have h2 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 1) + 2) hs2 h3
      have h1 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 1) + 3) hs1 h2
      rw [show 2 * (a :: b :: rest).length + 1 = ((2 * rest.length + 1) + 3) + 1 by
          simp only [List.length_cons]; omega,
        show (dec (a :: b :: rest)).1 = [] by simp only [dec, if_neg hab],
        show ([] : List Bool).length = 0 from rfl, Nat.add_zero]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append] at h1 ⊢
      exact h1

private theorem mulByXSucc_emitRest (us acc : List Bool) (il r1 : List TmCell)
    (hil : ∀ c ∈ il, c = none) (w0 w2 : WorkTape) :
    ∃ (il' : List TmCell) (w1' : WorkTape), (∀ c ∈ il', c = none) ∧
      runMultiClocked mulByXSuccMach (2 * us.length + 2)
        { q := 11, io := ioBefore il acc [],
          work := work3 w0 (w0Active us r1) w2 } =
      ({ q := 14, io := ioBefore il'.tail (false :: (us.reverse ++ acc)) [],
         work := work3 w0 w1' w2 },
       2 * us.length + 2) := by
  induction us generalizing acc il r1 with
  | nil =>
    refine ⟨il, w0Active [] r1, hil, ?_⟩
    have hs1 : stepMulti mulByXSuccMach
        { q := 11, io := ioBefore il acc [], work := work3 w0 (w0Active [] r1) w2 } =
        some { q := 13, io := { q := (), head := some false, left := il, right := encodeRight acc ++ [] },
               work := work3 w0 (w0Active [] r1) w2 } := by
      dsimp only [stepMulti, mulByXSuccMach, ioBefore, w0Active]
      rw [work3_one_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := 13, io := { q := (), head := some false, left := il, right := encodeRight acc ++ [] },
          work := work3 w0 (w0Active [] r1) w2 } =
        some { q := 14, io := ioBefore il.tail (false :: acc) [],
               work := work3 w0 (w0Active [] r1) w2 } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [moveLeft_ioWritten il hil false acc [], applyTapeOp_work3]
      rfl
    have h2 := runMultiClocked_step mulByXSuccMach 0 hs2 rfl
    have h1 := runMultiClocked_step mulByXSuccMach 1 hs1 h2
    rw [show 2 * ([] : List Bool).length + 2 = 2 from rfl, List.reverse_nil, List.nil_append]
    exact h1
  | cons a rest ih =>
    have hil1 : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    obtain ⟨il', w1', hil', hih⟩ := ih (a :: acc) il.tail (some a :: r1) hil1
    refine ⟨il', w1', hil', ?_⟩
    have hs1 : stepMulti mulByXSuccMach
        { q := 11, io := ioBefore il acc [], work := work3 w0 (w0Active (a :: rest) r1) w2 } =
        some { q := 12, io := { q := (), head := some a, left := il, right := encodeRight acc ++ [] },
               work := work3 w0 (w0Active (a :: rest) r1) w2 } := by
      dsimp only [stepMulti, mulByXSuccMach, ioBefore, w0Active]
      rw [work3_one_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := 12, io := { q := (), head := some a, left := il, right := encodeRight acc ++ [] },
          work := work3 w0 (w0Active (a :: rest) r1) w2 } =
        some { q := 11, io := ioBefore il.tail (a :: acc) [],
               work := work3 w0 (w0Active rest (some a :: r1)) w2 } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [moveLeft_ioWritten il hil a acc [], applyTapeOp_work3, moveLeft_w0Active_cons a rest r1]
      rfl
    have h2 := runMultiClocked_step mulByXSuccMach (2 * rest.length + 2) hs2 hih
    have h1 := runMultiClocked_step mulByXSuccMach ((2 * rest.length + 2) + 1) hs1 h2
    have hsteps : 2 * (a :: rest).length + 2 = ((2 * rest.length + 2) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem mulByXSucc_innerLeftLoop (rem done : Nat) (acc : List Bool) (il l0 r0 : List TmCell)
    (hil : ∀ c ∈ il, c = none) (hl0 : ∀ c ∈ l0, c = none) (w1 w2 : WorkTape) :
    ∃ il', (∀ c ∈ il', c = none) ∧
      runMultiClocked mulByXSuccMach (2 * rem + 1)
        { q := 18, io := ioBefore il acc [],
          work := work3 (w0InnerLeft rem (done + 1) l0 r0) w1 w2 } =
      ({ q := 19, io := ioBefore il' (List.replicate rem true ++ acc) [],
         work := work3 (w0Rewind 0 (rem + done + 1) (none :: l0.tail) r0) w1 w2 },
       2 * rem + 1) := by
  induction rem generalizing done acc il with
  | zero =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti mulByXSuccMach
        { q := 18, io := ioBefore il acc [],
          work := work3 (w0InnerLeft 0 (done + 1) l0 r0) w1 w2 } =
        some { q := 19, io := ioBefore il acc [],
               work := work3 (w0Rewind 0 (done + 1) (none :: l0.tail) r0) w1 w2 } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [work3_zero_head, show (w0InnerLeft 0 (done + 1) l0 r0).head = none from rfl]
      dsimp only
      rw [applyTapeOp_work3, moveRight_w0InnerLeft_zero]
      rfl
    simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
    exact runMultiClocked_step mulByXSuccMach 0 hstep rfl
  | succ rem' ih =>
    have hil1 : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    obtain ⟨il', hil', hih⟩ := ih (done + 1) (true :: acc) il.tail hil1
    refine ⟨il', hil', ?_⟩
    have hs1 : stepMulti mulByXSuccMach
        { q := 18, io := ioBefore il acc [],
          work := work3 (w0InnerLeft (rem' + 1) (done + 1) l0 r0) w1 w2 } =
        some { q := 17, io := { q := (), head := some true, left := il, right := encodeRight acc ++ [] },
               work := work3 (w0InnerLeft (rem' + 1) (done + 1) l0 r0) w1 w2 } := by
      dsimp only [stepMulti, mulByXSuccMach, ioBefore, w0InnerLeft]
      rw [work3_zero_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := 17, io := { q := (), head := some true, left := il, right := encodeRight acc ++ [] },
          work := work3 (w0InnerLeft (rem' + 1) (done + 1) l0 r0) w1 w2 } =
        some { q := 18, io := ioBefore il.tail (true :: acc) [],
               work := work3 (w0InnerLeft rem' ((done + 1) + 1) l0 r0) w1 w2 } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [moveLeft_ioWritten il hil true acc [], applyTapeOp_work3,
        moveLeft_w0InnerLeft rem' (done + 1) l0 r0 hl0]
      rfl
    have h2 := runMultiClocked_step mulByXSuccMach (2 * rem' + 1) hs2 hih
    have h1 := runMultiClocked_step mulByXSuccMach ((2 * rem' + 1) + 1) hs1 h2
    rw [show 2 * (rem' + 1) + 1 = 2 * rem' + 1 + 1 + 1 by omega, h1,
      replicate_true_append_cons rem' acc,
      show rem' + (done + 1) + 1 = rem' + 1 + done + 1 by omega]

private theorem mulByXSucc_rewindW0 (doneCount rem : Nat) (io : WorkTape) (l0' r0 : List TmCell)
    (w1 w2 : WorkTape) :
    runMultiClocked mulByXSuccMach (rem + 1)
      { q := 19, io := io, work := work3 (w0Rewind doneCount rem l0' r0) w1 w2 } =
    ({ q := 14, io := io, work := work3 (unaryWorkTape (doneCount + rem) l0' r0) w1 w2 },
     rem + 1) := by
  induction rem generalizing doneCount with
  | zero =>
    have hstep : stepMulti mulByXSuccMach
        { q := 19, io := io, work := work3 (w0Rewind doneCount 0 l0' r0) w1 w2 } =
        some { q := 14, io := io, work := work3 (unaryWorkTape doneCount l0' r0) w1 w2 } := by
      dsimp only [stepMulti, mulByXSuccMach, w0Rewind]
      rw [work3_zero_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    rw [Nat.zero_add, Nat.add_zero]
    exact runMultiClocked_step mulByXSuccMach 0 hstep rfl
  | succ rem' ih =>
    have hs1 : stepMulti mulByXSuccMach
        { q := 19, io := io, work := work3 (w0Rewind doneCount (rem' + 1) l0' r0) w1 w2 } =
        some { q := 19, io := io, work := work3 (w0Rewind (doneCount + 1) rem' l0' r0) w1 w2 } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [work3_zero_head, show (w0Rewind doneCount (rem' + 1) l0' r0).head = some true from rfl]
      dsimp only
      rw [applyTapeOp_work3, moveRight_w0Rewind]
      rfl
    have hih := ih (doneCount + 1)
    rw [show doneCount + 1 + rem' = doneCount + (rem' + 1) by omega] at hih
    exact runMultiClocked_step mulByXSuccMach (rem' + 1) hs1 hih

private def innerIterSteps (m : Nat) : Nat :=
  if m = 0 then 1 else 3 * m + 2

private theorem mulByXSucc_innerW0 (m : Nat) (acc : List Bool) (il l0 r0 : List TmCell)
    (w1 w2 : WorkTape) (hil : ∀ c ∈ il, c = none) (hl0 : ∀ c ∈ l0, c = none) :
    ∃ il' l0' r0', (∀ c ∈ il', c = none) ∧ (∀ c ∈ l0', c = none) ∧
      runMultiClocked mulByXSuccMach (innerIterSteps m)
        { q := 16, io := ioBefore il acc [],
          work := work3 (applyTapeOp (some Stmt.moveLeft) (unaryWorkTape m l0 r0)) w1 w2 } =
      ({ q := 14, io := ioBefore il' (List.replicate m true ++ acc) [],
         work := work3 (unaryWorkTape m l0' r0') w1 w2 },
       innerIterSteps m) := by
  cases m with
  | zero =>
    refine ⟨il, l0.tail, none :: r0, hil, allNone_tail l0 hl0, ?_⟩
    have hstep : stepMulti mulByXSuccMach
        { q := 16, io := ioBefore il acc [],
          work := work3 (applyTapeOp (some Stmt.moveLeft) (unaryWorkTape 0 l0 r0)) w1 w2 } =
        some { q := 14, io := ioBefore il acc [],
               work := work3 (unaryWorkTape 0 l0.tail (none :: r0)) w1 w2 } := by
      rw [moveLeft_unaryWorkTape 0 l0 r0 hl0]
      dsimp only [stepMulti, mulByXSuccMach]
      rw [work3_zero_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    dsimp only [innerIterSteps, if_pos rfl, List.replicate_zero, List.nil_append]
    exact runMultiClocked_step mulByXSuccMach 0 hstep rfl
  | succ m' =>
    have hil1 : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    obtain ⟨il', hil', hleft⟩ := mulByXSucc_innerLeftLoop m' 0 (true :: acc) il.tail l0 r0 hil1 hl0 w1 w2
    have hrew := mulByXSucc_rewindW0 0 (m' + 1)
      (ioBefore il' (List.replicate m' true ++ (true :: acc)) []) (none :: l0.tail) r0 w1 w2
    rw [Nat.zero_add] at hrew
    have hs1 : stepMulti mulByXSuccMach
        { q := 16, io := ioBefore il acc [],
          work := work3 (applyTapeOp (some Stmt.moveLeft) (unaryWorkTape (m' + 1) l0 r0)) w1 w2 } =
        some { q := 17, io := { q := (), head := some true, left := il, right := encodeRight acc ++ [] },
               work := work3 (applyTapeOp (some Stmt.moveLeft) (unaryWorkTape (m' + 1) l0 r0)) w1 w2 } := by
      rw [moveLeft_unaryWorkTape (m' + 1) l0 r0 hl0]
      dsimp only [stepMulti, mulByXSuccMach, ioBefore]
      rw [work3_zero_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := 17, io := { q := (), head := some true, left := il, right := encodeRight acc ++ [] },
          work := work3 (applyTapeOp (some Stmt.moveLeft) (unaryWorkTape (m' + 1) l0 r0)) w1 w2 } =
        some { q := 18, io := ioBefore il.tail (true :: acc) [],
               work := work3 (w0InnerLeft m' 1 l0 r0) w1 w2 } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [moveLeft_ioWritten il hil true acc [], applyTapeOp_work3, moveLeft_unaryWorkTape (m' + 1) l0 r0 hl0]
      have hw0 : applyTapeOp (some Stmt.moveLeft)
          ({ q := (), head := some true, left := List.replicate m' (some true) ++ l0, right := none :: r0 } : WorkTape) =
          w0InnerLeft m' 1 l0 r0 :=
        moveLeft_w0InnerLeft m' 0 l0 r0 hl0
      rw [hw0]
      rfl
    refine ⟨il', none :: l0.tail, r0, hil', allNone_cons_none rfl (allNone_tail l0 hl0), ?_⟩
    have hchain := runMultiClocked_chain mulByXSuccMach (2 * m' + 1) ((m' + 1) + 1) _ _ hleft
    rw [show m' + 0 + 1 = m' + 1 by omega] at hchain
    rw [hrew] at hchain
    dsimp only at hchain
    have h2 := runMultiClocked_step mulByXSuccMach ((2 * m' + 1) + ((m' + 1) + 1)) hs2 hchain
    have h1 := runMultiClocked_step mulByXSuccMach (((2 * m' + 1) + ((m' + 1) + 1)) + 1) hs1 h2
    have hsteps : innerIterSteps (m' + 1) = (((2 * m' + 1) + ((m' + 1) + 1)) + 1) + 1 := by
      dsimp only [innerIterSteps]
      have hne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
      rw [if_neg hne]
      omega
    rw [hsteps, ← replicate_true_append_cons m' acc]
    exact h1

private def outerIterSteps (m : Nat) : Nat := 2 + innerIterSteps m

private def w2Pre (j : Nat) (prevHd : TmCell) (l2 r2 : List TmCell) : WorkTape :=
  { q := (), head := prevHd, left := List.replicate j (some true) ++ l2, right := r2 }

private theorem moveLeft_w2Pre (j : Nat) (prevHd : TmCell) (l2 r2 : List TmCell)
    (hl2 : ∀ c ∈ l2, c = none) :
    applyTapeOp (some Stmt.moveLeft) (w2Pre j prevHd l2 r2) =
    match j with
    | 0 => { q := (), head := none, left := l2.tail, right := prevHd :: r2 }
    | j' + 1 => w2Pre j' (some true) l2 (prevHd :: r2) := by
  cases j with
  | zero =>
    dsimp only [w2Pre, List.replicate_zero, List.nil_append]
    cases l2 with
    | nil => rfl
    | cons c cs =>
      have hc : c = none := hl2 c (List.mem_cons_self ..)
      subst hc
      rfl
  | succ j' => rfl

private theorem mulByXSucc_outerW2 (j m : Nat) (acc : List Bool) (il l0 r0 l2 r2 : List TmCell)
    (prevHd : TmCell) (w1 : WorkTape)
    (hil : ∀ c ∈ il, c = none) (hl0 : ∀ c ∈ l0, c = none) (hl2 : ∀ c ∈ l2, c = none) :
    ∃ il' w0' w2', (∀ c ∈ il', c = none) ∧
      runMultiClocked mulByXSuccMach (j * outerIterSteps m + 2)
        { q := 14, io := ioBefore il acc [],
          work := work3 (unaryWorkTape m l0 r0) w1 (w2Pre j prevHd l2 r2) } =
      ({ q := 20,
         io := applyTapeOp (some Stmt.moveRight) (ioBefore il' (List.replicate (j * m) true ++ acc) []),
         work := work3 w0' w1 w2' },
       j * outerIterSteps m + 2) := by
  induction j generalizing acc il l0 r0 r2 prevHd with
  | zero =>
    refine ⟨il, unaryWorkTape m l0 r0,
      { q := (), head := none, left := l2.tail, right := prevHd :: r2 }, hil, ?_⟩
    have hs1 : stepMulti mulByXSuccMach
        { q := 14, io := ioBefore il acc [],
          work := work3 (unaryWorkTape m l0 r0) w1 (w2Pre 0 prevHd l2 r2) } =
        some { q := 15, io := ioBefore il acc [],
               work := work3 (unaryWorkTape m l0 r0) w1
                 { q := (), head := none, left := l2.tail, right := prevHd :: r2 } } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [applyTapeOp_work3, moveLeft_w2Pre 0 prevHd l2 r2 hl2]
      rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := 15, io := ioBefore il acc [],
          work := work3 (unaryWorkTape m l0 r0) w1
            { q := (), head := none, left := l2.tail, right := prevHd :: r2 } } =
        some { q := 20, io := applyTapeOp (some Stmt.moveRight) (ioBefore il acc []),
               work := work3 (unaryWorkTape m l0 r0) w1
                 { q := (), head := none, left := l2.tail, right := prevHd :: r2 } } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [work3_two_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    have h2 := runMultiClocked_step mulByXSuccMach 0 hs2 rfl
    have h1 := runMultiClocked_step mulByXSuccMach 1 hs1 h2
    simp only [Nat.zero_mul, List.replicate_zero, List.nil_append]
    exact h1
  | succ j' ih =>
    have hs1 : stepMulti mulByXSuccMach
        { q := 14, io := ioBefore il acc [],
          work := work3 (unaryWorkTape m l0 r0) w1 (w2Pre (j' + 1) prevHd l2 r2) } =
        some { q := 15, io := ioBefore il acc [],
               work := work3 (unaryWorkTape m l0 r0) w1 (w2Pre j' (some true) l2 (prevHd :: r2)) } := by
      dsimp only [stepMulti, mulByXSuccMach]
      rw [applyTapeOp_work3, moveLeft_w2Pre (j' + 1) prevHd l2 r2 hl2]
      rfl
    have hs2 : stepMulti mulByXSuccMach
        { q := 15, io := ioBefore il acc [],
          work := work3 (unaryWorkTape m l0 r0) w1 (w2Pre j' (some true) l2 (prevHd :: r2)) } =
        some { q := 16, io := ioBefore il acc [],
               work := work3 (applyTapeOp (some Stmt.moveLeft) (unaryWorkTape m l0 r0)) w1
                 (w2Pre j' (some true) l2 (prevHd :: r2)) } := by
      dsimp only [stepMulti, mulByXSuccMach, w2Pre]
      rw [work3_two_head]
      dsimp only
      rw [applyTapeOp_work3]
      rfl
    obtain ⟨il1, l01, r01, hil1, hl01, hinner⟩ :=
      mulByXSucc_innerW0 m acc il l0 r0 w1 (w2Pre j' (some true) l2 (prevHd :: r2)) hil hl0
    obtain ⟨il2, w0', w2', hil2, htail⟩ :=
      ih (List.replicate m true ++ acc) il1 l01 r01 (prevHd :: r2) (some true) hil1 hl01
    refine ⟨il2, w0', w2', hil2, ?_⟩
    have hchain := runMultiClocked_chain mulByXSuccMach (innerIterSteps m) (j' * outerIterSteps m + 2) _ _ hinner
    rw [htail] at hchain
    dsimp only at hchain
    have h2 := runMultiClocked_step mulByXSuccMach (innerIterSteps m + (j' * outerIterSteps m + 2)) hs2 hchain
    have h1 := runMultiClocked_step mulByXSuccMach ((innerIterSteps m + (j' * outerIterSteps m + 2)) + 1) hs1 h2
    have hsteps : (j' + 1) * outerIterSteps m + 2 =
        ((innerIterSteps m + (j' * outerIterSteps m + 2)) + 1) + 1 := by
      dsimp only [outerIterSteps]
      rw [Nat.succ_mul]
      omega
    rw [hsteps, h1, ← List.append_assoc, replicate_true_add, ← Nat.succ_mul]

private def mulByXSuccSteps (v : List Bool) : Nat :=
  let p := splitLeadingTrues v
  match p.2 with
  | none => 2 * p.1
  | some rest =>
    (2 * p.1 + 2) + (2 * rest.length + 1) + (2 * rest.length + 2) +
      (((dec rest).1.length + 1) * outerIterSteps p.1 + 2)

private theorem mulByXSuccSteps_le (v : List Bool) :
    mulByXSuccSteps v ≤ 12 * (v.length + 1) ^ 2 := by
  have hm_le : (splitLeadingTrues v).1 ≤ v.length := splitLeadingTrues_le v
  cases h2 : (splitLeadingTrues v).2 with
  | none =>
    simp only [mulByXSuccSteps, h2]
    have hsq : v.length ≤ (v.length + 1) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_trans (Nat.le_add_right _ 1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    omega
  | some rest =>
    simp only [mulByXSuccSteps, h2]
    have hlen : (splitLeadingTrues v).1 + 1 + rest.length = v.length :=
      splitLeadingTrues_some_length v rest h2
    have hx_le : (dec rest).1.length ≤ rest.length := (dec_length rest).1
    have houter : outerIterSteps (splitLeadingTrues v).1 ≤ 3 * v.length + 4 := by
      dsimp only [outerIterSteps, innerIterSteps]
      split <;> omega
    have hmul : ((dec rest).1.length + 1) * outerIterSteps (splitLeadingTrues v).1 ≤
        (v.length + 1) * (3 * v.length + 4) :=
      Nat.mul_le_mul (by omega) houter
    have hquad : (v.length + 1) * (3 * v.length + 4) ≤ 4 * (v.length + 1) ^ 2 := by
      rw [Nat.pow_two]
      have h1 : 3 * v.length + 4 ≤ 4 * (v.length + 1) := by omega
      calc (v.length + 1) * (3 * v.length + 4)
          ≤ (v.length + 1) * (4 * (v.length + 1)) := Nat.mul_le_mul_left _ h1
        _ = 4 * ((v.length + 1) * (v.length + 1)) := Nat.mul_left_comm _ 4 _
    have hsq : v.length + 1 ≤ (v.length + 1) ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega

private theorem mulByXSucc_trace (v : List Bool) :
    ∃ (cFinal : MultiCfg 3),
      stepMulti mulByXSuccMach cFinal = none ∧
      runMultiClocked mulByXSuccMach (12 * (v.length + 1) ^ 2) (initMultiCfg 3 0 v) =
        (cFinal, mulByXSuccSteps v) ∧
      match (splitLeadingTrues v).2 with
      | none => CfgEq cFinal.io (initWorkTape [])
      | some rest =>
        CfgEq cFinal.io
          (initWorkTape (encGuard1 ((splitLeadingTrues v).1 * ((dec rest).1.length + 1)) rest)) := by
  have hrm := mulByXSucc_readM v 0 [] allNone_nil_list
  dsimp only at hrm
  have hinit : initMultiCfg 3 0 v =
      { q := 0, io := ioReading [] v [],
        work := work3 (unaryWorkTape 0 [] []) emptyWorkTape emptyWorkTape } := by
    dsimp only [initMultiCfg]
    rw [initWorkTape_eq_ioReading v, ← work3_all_empty]
    rfl
  cases h2 : (splitLeadingTrues v).2 with
  | none =>
    rw [h2] at hrm
    obtain ⟨il', hil', hrun⟩ := hrm
    rw [← hinit, Nat.zero_add] at hrun
    have hhalt : stepMulti mulByXSuccMach
        { q := 0, io := ioReading il' [] [],
          work := work3 (unaryWorkTape (splitLeadingTrues v).1 [] []) emptyWorkTape emptyWorkTape } = none := rfl
    have hfin := runMultiClocked_finish mulByXSuccMach (2 * (splitLeadingTrues v).1)
      (12 * (v.length + 1) ^ 2 - 2 * (splitLeadingTrues v).1) _ _ hrun hhalt
    have hle := mulByXSuccSteps_le v
    dsimp only [mulByXSuccSteps] at hle
    rw [h2] at hle
    have hdiff : 2 * (splitLeadingTrues v).1 + (12 * (v.length + 1) ^ 2 - 2 * (splitLeadingTrues v).1) =
        12 * (v.length + 1) ^ 2 := Nat.add_sub_cancel' hle
    rw [hdiff] at hfin
    refine ⟨_, hhalt, ?_, ?_⟩
    · rw [hfin]
      simp only [mulByXSuccSteps, h2]
    · exact ⟨rfl, rfl, allNone_blankEq hil', ⟨0, 0, rfl⟩⟩
  | some rest =>
    rw [h2] at hrm
    obtain ⟨il1, hil1, hrun1⟩ := hrm
    rw [← hinit, Nat.zero_add] at hrun1
    have hstepRest := mulByXSucc_readRest rest [] 1 (unaryWorkTape (splitLeadingTrues v).1 [] []) il1 hil1
    obtain ⟨il2, hil2, hrun2⟩ := hstepRest
    rw [List.append_nil, show ([] : List Bool).map some = [] from rfl] at hrun2
    dsimp only [emptyWorkTape] at hrun1
    have hstepEmit := mulByXSucc_emitRest rest.reverse [] il2 [none] hil2
      (unaryWorkTape (splitLeadingTrues v).1 [] []) (unaryWorkTape (1 + (dec rest).1.length) [] [])
    obtain ⟨il3, w1', hil3, hrun3⟩ := hstepEmit
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hrun3
    have hil3' : ∀ c ∈ il3.tail, c = none := allNone_tail il3 hil3
    have hstepOuter := mulByXSucc_outerW2 ((dec rest).1.length + 1) (splitLeadingTrues v).1
      (false :: rest) il3.tail [] [] [] [] none w1' hil3' allNone_nil_list allNone_nil_list
    obtain ⟨il4, w0', w2', hil4, hrun4⟩ := hstepOuter
    rw [show w2Pre ((dec rest).1.length + 1) none [] [] = unaryWorkTape (1 + (dec rest).1.length) [] [] by
      dsimp only [w2Pre, unaryWorkTape]; rw [Nat.add_comm]] at hrun4
    have hc34 := runMultiClocked_chain mulByXSuccMach (2 * rest.length + 2)
      (((dec rest).1.length + 1) * outerIterSteps (splitLeadingTrues v).1 + 2) _ _ hrun3
    rw [hrun4] at hc34
    dsimp only at hc34
    have hc234 := runMultiClocked_chain mulByXSuccMach (2 * rest.length + 1)
      ((2 * rest.length + 2) + (((dec rest).1.length + 1) * outerIterSteps (splitLeadingTrues v).1 + 2))
      _ _ hrun2
    rw [hc34] at hc234
    dsimp only at hc234
    have hc1234 := runMultiClocked_chain mulByXSuccMach (2 * (splitLeadingTrues v).1 + 2)
      ((2 * rest.length + 1) + ((2 * rest.length + 2) +
        (((dec rest).1.length + 1) * outerIterSteps (splitLeadingTrues v).1 + 2)))
      _ _ hrun1
    rw [hc234] at hc1234
    dsimp only at hc1234
    have hhalt : stepMulti mulByXSuccMach
        { q := 20,
          io := applyTapeOp (some Stmt.moveRight)
            (ioBefore il4 (List.replicate (((dec rest).1.length + 1) * (splitLeadingTrues v).1) true ++
              false :: rest) []),
          work := work3 w0' w1' w2' } = none := rfl
    have hstepsEq : mulByXSuccSteps v =
        (2 * (splitLeadingTrues v).1 + 2) + ((2 * rest.length + 1) + ((2 * rest.length + 2) +
          (((dec rest).1.length + 1) * outerIterSteps (splitLeadingTrues v).1 + 2))) := by
      dsimp only [mulByXSuccSteps]
      rw [h2]
      dsimp only
      omega
    rw [← hstepsEq] at hc1234
    have hle := mulByXSuccSteps_le v
    have hfin := runMultiClocked_finish mulByXSuccMach (mulByXSuccSteps v)
      (12 * (v.length + 1) ^ 2 - mulByXSuccSteps v) _ _ hc1234 hhalt
    rw [Nat.add_sub_cancel' hle] at hfin
    refine ⟨_, hhalt, hfin, ?_⟩
    dsimp only
    rw [Nat.mul_comm ((splitLeadingTrues v).1) ((dec rest).1.length + 1)]
    exact ioBefore_moveRight_cfgEq il4 [] _ hil4 (fun _ h => by contradiction)

/-- Multiplier on `encGuard1`: `encGuard1 m rest ↦ encGuard1 (m * ((dec rest).1.length + 1)) rest`. -/
def mulByXSuccMultiTapeTM0 : MultiTapeTM0 where
  numWork := 3
  start := 0
  mach := mulByXSuccMach
  fuel v := 12 * (v.length + 1) ^ 2
  halted v := by
    obtain ⟨cFinal, hhalt, hrun, _⟩ := mulByXSucc_trace v
    change stepMulti mulByXSuccMach
      (runMultiClocked mulByXSuccMach (12 * (v.length + 1) ^ 2) (initMultiCfg 3 0 v)).1 = none
    rw [hrun]
    exact hhalt
  clean v := by
    obtain ⟨cFinal, _, hrun, hcfg⟩ := mulByXSucc_trace v
    change CfgEq
      (runMultiClocked mulByXSuccMach (12 * (v.length + 1) ^ 2) (initMultiCfg 3 0 v)).1.io
      (initWorkTape (decodeCfg
        (runMultiClocked mulByXSuccMach (12 * (v.length + 1) ^ 2) (initMultiCfg 3 0 v)).1.io))
    rw [hrun]
    dsimp only
    cases h2 : (splitLeadingTrues v).2 with
    | none =>
      rw [h2] at hcfg
      rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
      exact hcfg
    | some rest =>
      rw [h2] at hcfg
      rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
      exact hcfg

theorem mulByXSuccMultiTapeTM0_out (m : Nat) (rest : List Bool) :
    multiTapeTm0CostModel.out mulByXSuccMultiTapeTM0 (encGuard1 m rest) =
      encGuard1 (m * ((dec rest).1.length + 1)) rest := by
  obtain ⟨cFinal, _, hrun, hcfg⟩ := mulByXSucc_trace (encGuard1 m rest)
  change decodeCfg
    (runMultiClocked mulByXSuccMach (12 * ((encGuard1 m rest).length + 1) ^ 2)
      (initMultiCfg 3 0 (encGuard1 m rest))).1.io = _
  rw [hrun]
  dsimp only
  rw [splitLeadingTrues_encGuard1 m rest] at hcfg
  dsimp only at hcfg
  rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]

theorem mulByXSuccMultiTapeTM0_poly :
    PolyProg multiTapeTm0CostModel mulByXSuccMultiTapeTM0 :=
  ⟨12, 2, fun v => by
    change (runMultiClocked mulByXSuccMach (12 * (v.length + 1) ^ 2) (initMultiCfg 3 0 v)).2 ≤ _
    exact runMultiClocked_steps_le _ _ _⟩

/-- Polynomial-bound unary-prefix initializer on `encGuard1`:
`w ↦ encGuard1 (c * ((dec w).1.length + 1) ^ k) w`. -/
def guardPowXSucc (c k : Nat) : MultiTapeTM0 :=
  match k with
  | 0 => initGuard1MultiTapeTM0 c
  | k' + 1 => seqMultiTapeTM0 mulByXSuccMultiTapeTM0 (guardPowXSucc c k')

theorem guardPowXSucc_out (c k : Nat) (w : List Bool) :
    multiTapeTm0CostModel.out (guardPowXSucc c k) w =
      encGuard1 (c * ((dec w).1.length + 1) ^ k) w := by
  induction k with
  | zero =>
    dsimp only [guardPowXSucc]
    rw [initGuard1MultiTapeTM0_out, Nat.pow_zero, Nat.mul_one]
  | succ k' ih =>
    dsimp only [guardPowXSucc]
    change (multiTapeRun (seqMultiTapeTM0 mulByXSuccMultiTapeTM0 (guardPowXSucc c k')) w).1 = _
    rw [seqMultiTapeTM0_out]
    change multiTapeTm0CostModel.out mulByXSuccMultiTapeTM0
      (multiTapeTm0CostModel.out (guardPowXSucc c k') w) = _
    rw [ih, mulByXSuccMultiTapeTM0_out, Nat.mul_assoc, ← Nat.pow_succ]

theorem guardPowXSucc_poly (c k : Nat) :
    PolyProg multiTapeTm0CostModel (guardPowXSucc c k) := by
  induction k with
  | zero => exact initGuard1MultiTapeTM0_poly c
  | succ k' ih => exact comp_poly ih mulByXSuccMultiTapeTM0_poly

/-! ##### `cmpGuard1MultiTapeTM0` and `runIfTrueMultiTapeTM0` -/

private def unaryCmpTape (k : Nat) (r : List TmCell) : WorkTape :=
  match k with
  | 0 => { q := (), head := none, left := [], right := r }
  | k' + 1 => { q := (), head := some true, left := List.replicate k' (some true), right := r }

private theorem moveLeft_unaryWorkTape_to_cmp (m : Nat) :
    applyTapeOp (some Stmt.moveLeft) (unaryWorkTape m [] []) = unaryCmpTape m [none] := by
  rw [unaryWorkTape_empty]
  cases m <;> rfl

private theorem moveLeft_unaryCmpTape (k : Nat) (r : List TmCell) :
    applyTapeOp (some Stmt.moveLeft) (unaryCmpTape (k + 1) r) =
      unaryCmpTape k (some true :: r) := by
  cases k <;> rfl

private theorem unaryCmpTape_head_succ (k : Nat) (r : List TmCell) :
    (unaryCmpTape (k + 1) r).head = some true := rfl

private def cmpGuard1Mach : MultiMachine 3 :=
  fun q ioHd wh =>
    match q with
    | 0 =>
      match ioHd with
      | some true => some (1, some (Stmt.write none), op3 (some (Stmt.write (some true))) none none)
      | some false => some (2, some (Stmt.write none), op3 none none none)
      | none => none
    | 1 => some (0, some Stmt.moveRight, op3 (some Stmt.moveRight) none none)
    | 2 => some (3, some Stmt.moveRight, op3 none none none)
    | 3 =>
      match ioHd with
      | some false => some (4, some (Stmt.write none), op3 none (some (Stmt.write (some false))) none)
      | some true => some (5, some (Stmt.write none), op3 none (some (Stmt.write (some true))) none)
      | none => some (12, none, op3 none (some Stmt.moveLeft) none)
    | 4 => some (6, some Stmt.moveRight, op3 none (some Stmt.moveRight) none)
    | 5 => some (7, some Stmt.moveRight, op3 none (some Stmt.moveRight) none)
    | 6 =>
      match ioHd with
      | some false => some (8, some (Stmt.write none), op3 none (some (Stmt.write (some false))) none)
      | some true => some (9, some (Stmt.write none), op3 none (some (Stmt.write (some true))) none)
      | none => some (12, none, op3 none (some Stmt.moveLeft) none)
    | 7 =>
      match ioHd with
      | some true => some (8, some (Stmt.write none), op3 none (some (Stmt.write (some true))) none)
      | some false => some (9, some (Stmt.write none), op3 none (some (Stmt.write (some false))) none)
      | none => some (12, none, op3 none (some Stmt.moveLeft) none)
    | 8 => some (3, some Stmt.moveRight, op3 none (some Stmt.moveRight) none)
    | 9 => some (10, some Stmt.moveRight, op3 none (some Stmt.moveRight) none)
    | 10 =>
      match ioHd with
      | some b =>
        some (11, some (Stmt.write none),
          op3 none (some (Stmt.write (some b))) (some (Stmt.write (some true))))
      | none => some (12, none, op3 none (some Stmt.moveLeft) none)
    | 11 =>
      some (10, some Stmt.moveRight, op3 none (some Stmt.moveRight) (some Stmt.moveRight))
    | 12 =>
      match wh ⟨1, by decide⟩ with
      | some b => some (13, some (Stmt.write (some b)), op3 none none none)
      | none => some (14, none, op3 (some Stmt.moveLeft) none (some Stmt.moveLeft))
    | 13 => some (12, some Stmt.moveLeft, op3 none (some Stmt.moveLeft) none)
    | 14 =>
      match wh ⟨2, by decide⟩ with
      | none => some (15, some (Stmt.write (some true)), op3 none none none)
      | some _ =>
        match wh ⟨0, by decide⟩ with
        | none => some (15, some (Stmt.write (some false)), op3 none none none)
        | some _ => some (14, none, op3 (some Stmt.moveLeft) none (some Stmt.moveLeft))
    | _ + 15 => none

private theorem cmpGuard1_readM (v : List Bool) (il : List TmCell) (mPrev : Nat)
    (hil : ∀ c ∈ il, c = none) :
    match (splitLeadingTrues v).2 with
    | none =>
      ∃ (il' : List TmCell), (∀ c ∈ il', c = none) ∧
        runMultiClocked cmpGuard1Mach (2 * v.length)
          { q := 0, io := ioReading il v [],
            work := work3 (unaryWorkTape mPrev [] []) emptyWorkTape emptyWorkTape } =
        ({ q := 0, io := ioReading il' [] [],
           work := work3 (unaryWorkTape (mPrev + v.length) [] []) emptyWorkTape emptyWorkTape },
         2 * v.length)
    | some rest =>
      ∃ (il' : List TmCell), (∀ c ∈ il', c = none) ∧
        runMultiClocked cmpGuard1Mach (2 * (splitLeadingTrues v).1 + 2)
          { q := 0, io := ioReading il v [],
            work := work3 (unaryWorkTape mPrev [] []) emptyWorkTape emptyWorkTape } =
        ({ q := 3, io := ioReading il' rest [],
           work := work3 (unaryWorkTape (mPrev + (splitLeadingTrues v).1) [] [])
             emptyWorkTape emptyWorkTape },
         2 * (splitLeadingTrues v).1 + 2) := by
  induction v generalizing il mPrev with
  | nil =>
    refine ⟨il, hil, ?_⟩
    rfl
  | cons b bs ih =>
    cases b with
    | false =>
      have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
      refine ⟨none :: il, hil1, ?_⟩
      have hs1 : stepMulti cmpGuard1Mach
          { q := 0, io := ioReading il (false :: bs) [],
            work := work3 (unaryWorkTape mPrev [] []) emptyWorkTape emptyWorkTape } =
          some { q := 2, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
                 work := work3 (unaryWorkTape mPrev [] []) emptyWorkTape emptyWorkTape } := by
        dsimp only [stepMulti, cmpGuard1Mach, ioReading]
        rw [applyTapeOp_work3]
        rfl
      have hs2 : stepMulti cmpGuard1Mach
          { q := 2, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
            work := work3 (unaryWorkTape mPrev [] []) emptyWorkTape emptyWorkTape } =
          some { q := 3, io := ioReading (none :: il) bs [],
                 work := work3 (unaryWorkTape mPrev [] []) emptyWorkTape emptyWorkTape } := by
        dsimp only [stepMulti, cmpGuard1Mach]
        rw [moveRight_ioBlank, applyTapeOp_work3]
        rfl
      have h2 := runMultiClocked_step cmpGuard1Mach 0 hs2 rfl
      exact runMultiClocked_step cmpGuard1Mach 1 hs1 h2
    | true =>
      have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
      have hs1 : stepMulti cmpGuard1Mach
          { q := 0, io := ioReading il (true :: bs) [],
            work := work3 (unaryWorkTape mPrev [] []) emptyWorkTape emptyWorkTape } =
          some { q := 1, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
                 work := work3 { q := (), head := some true, left := List.replicate mPrev (some true), right := [] }
                   emptyWorkTape emptyWorkTape } := by
        dsimp only [stepMulti, cmpGuard1Mach, ioReading]
        rw [applyTapeOp_work3, unaryWorkTape_empty]
        rfl
      have hs2 : stepMulti cmpGuard1Mach
          { q := 1, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
            work := work3 { q := (), head := some true, left := List.replicate mPrev (some true), right := [] }
              emptyWorkTape emptyWorkTape } =
          some { q := 0, io := ioReading (none :: il) bs [],
                 work := work3 (unaryWorkTape (mPrev + 1) [] []) emptyWorkTape emptyWorkTape } := by
        dsimp only [stepMulti, cmpGuard1Mach]
        rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_unary, unaryWorkTape_empty]
        rfl
      have hrec := ih (none :: il) (mPrev + 1) hil1
      dsimp only [splitLeadingTrues] at hrec ⊢
      cases h2 : (splitLeadingTrues bs).2 with
      | none =>
        rw [h2] at hrec
        obtain ⟨il', hil', hrun⟩ := hrec
        refine ⟨il', hil', ?_⟩
        rw [show mPrev + (true :: bs).length = (mPrev + 1) + bs.length by simp only [List.length_cons]; omega,
          show 2 * (true :: bs).length = (2 * bs.length + 1) + 1 by simp only [List.length_cons]; omega]
        exact runMultiClocked_step cmpGuard1Mach (2 * bs.length + 1) hs1
          (runMultiClocked_step cmpGuard1Mach (2 * bs.length) hs2 hrun)
      | some rest =>
        rw [h2] at hrec
        obtain ⟨il', hil', hrun⟩ := hrec
        refine ⟨il', hil', ?_⟩
        rw [show mPrev + ((splitLeadingTrues bs).1 + 1) = (mPrev + 1) + (splitLeadingTrues bs).1 by omega,
          show 2 * ((splitLeadingTrues bs).1 + 1) + 2 =
            ((2 * (splitLeadingTrues bs).1 + 2) + 1) + 1 by omega]
        exact runMultiClocked_step cmpGuard1Mach ((2 * (splitLeadingTrues bs).1 + 2) + 1) hs1
          (runMultiClocked_step cmpGuard1Mach (2 * (splitLeadingTrues bs).1 + 2) hs2 hrun)

private theorem cmpGuard1_copyInY (rs revPrev : List Bool) (kPrev : Nat) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) (w0 : WorkTape) :
    ∃ (il' : List TmCell), (∀ c ∈ il', c = none) ∧
      runMultiClocked cmpGuard1Mach (2 * rs.length + 1)
        { q := 10, io := ioReading il rs [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] }
            (unaryWorkTape kPrev [] []) } =
      ({ q := 12, io := ioBefore il' [] [],
         work := work3 w0 (w0Active (rs.reverse ++ revPrev) [none])
           (unaryWorkTape (kPrev + rs.length) [] []) },
       2 * rs.length + 1) := by
  induction rs generalizing revPrev kPrev il with
  | nil =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti cmpGuard1Mach
        { q := 10, io := ioReading il [] [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] }
            (unaryWorkTape kPrev [] []) } =
        some { q := 12, io := ioBefore il [] [],
               work := work3 w0 (w0Active revPrev [none]) (unaryWorkTape kPrev [] []) } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, ioBefore]
      rw [applyTapeOp_work3, moveLeft_map_some]
      rfl
    exact runMultiClocked_step cmpGuard1Mach 0 hstep rfl
  | cons b bs ih =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    obtain ⟨il', hil', hih⟩ := ih (b :: revPrev) (kPrev + 1) (none :: il) hil1
    refine ⟨il', hil', ?_⟩
    have hs1 : stepMulti cmpGuard1Mach
        { q := 10, io := ioReading il (b :: bs) [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] }
            (unaryWorkTape kPrev [] []) } =
        some { q := 11, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
               work := work3 w0 { q := (), head := some b, left := revPrev.map some, right := [] }
                 { q := (), head := some true, left := List.replicate kPrev (some true), right := [] } } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading]
      rw [applyTapeOp_work3, unaryWorkTape_empty]
      rfl
    have hs2 : stepMulti cmpGuard1Mach
        { q := 11, io := { q := (), head := none, left := il, right := encodeRight bs ++ [] },
          work := work3 w0 { q := (), head := some b, left := revPrev.map some, right := [] }
            { q := (), head := some true, left := List.replicate kPrev (some true), right := [] } } =
        some { q := 10, io := ioReading (none :: il) bs [],
               work := work3 w0 { q := (), head := none, left := (b :: revPrev).map some, right := [] }
                 (unaryWorkTape (kPrev + 1) [] []) } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_unary, unaryWorkTape_empty]
      rfl
    have h2 := runMultiClocked_step cmpGuard1Mach (2 * bs.length + 1) hs2 hih
    have h1 := runMultiClocked_step cmpGuard1Mach ((2 * bs.length + 1) + 1) hs1 h2
    have hsteps : 2 * (b :: bs).length + 1 = ((2 * bs.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    rw [show kPrev + 1 + bs.length = kPrev + (bs.length + 1) by omega]

private theorem cmpGuard1_stepPairEq (a : Bool) (rest revPrev : List Bool) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) (w0 : WorkTape) :
    runMultiClocked cmpGuard1Mach 4
      { q := 3, io := ioReading il (a :: a :: rest) [],
        work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
    ({ q := 3, io := ioReading (none :: none :: il) rest [],
       work := work3 w0 { q := (), head := none, left := (a :: a :: revPrev).map some, right := [] }
         emptyWorkTape },
     4) := by
  have _ := hil
  cases a with
  | false =>
    have hs1 : stepMulti cmpGuard1Mach
        { q := 3, io := ioReading il (false :: false :: rest) [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 4, io := { q := (), head := none, left := il, right := encodeRight (false :: rest) ++ [] },
               work := work3 w0 { q := (), head := some false, left := revPrev.map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs2 : stepMulti cmpGuard1Mach
        { q := 4, io := { q := (), head := none, left := il, right := encodeRight (false :: rest) ++ [] },
          work := work3 w0 { q := (), head := some false, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 6, io := ioReading (none :: il) (false :: rest) [],
               work := work3 w0 { q := (), head := none, left := (false :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]; rfl
    have hs3 : stepMulti cmpGuard1Mach
        { q := 6, io := ioReading (none :: il) (false :: rest) [],
          work := work3 w0 { q := (), head := none, left := (false :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 8, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
               work := work3 w0 { q := (), head := some false, left := (false :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs4 : stepMulti cmpGuard1Mach
        { q := 8, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
          work := work3 w0 { q := (), head := some false, left := (false :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 3, io := ioReading (none :: none :: il) rest [],
               work := work3 w0 { q := (), head := none, left := (false :: false :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]; rfl
    exact runMultiClocked_step cmpGuard1Mach 3 hs1
      (runMultiClocked_step cmpGuard1Mach 2 hs2
        (runMultiClocked_step cmpGuard1Mach 1 hs3
          (runMultiClocked_step cmpGuard1Mach 0 hs4 rfl)))
  | true =>
    have hs1 : stepMulti cmpGuard1Mach
        { q := 3, io := ioReading il (true :: true :: rest) [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 5, io := { q := (), head := none, left := il, right := encodeRight (true :: rest) ++ [] },
               work := work3 w0 { q := (), head := some true, left := revPrev.map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs2 : stepMulti cmpGuard1Mach
        { q := 5, io := { q := (), head := none, left := il, right := encodeRight (true :: rest) ++ [] },
          work := work3 w0 { q := (), head := some true, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 7, io := ioReading (none :: il) (true :: rest) [],
               work := work3 w0 { q := (), head := none, left := (true :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]; rfl
    have hs3 : stepMulti cmpGuard1Mach
        { q := 7, io := ioReading (none :: il) (true :: rest) [],
          work := work3 w0 { q := (), head := none, left := (true :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 8, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
               work := work3 w0 { q := (), head := some true, left := (true :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs4 : stepMulti cmpGuard1Mach
        { q := 8, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
          work := work3 w0 { q := (), head := some true, left := (true :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 3, io := ioReading (none :: none :: il) rest [],
               work := work3 w0 { q := (), head := none, left := (true :: true :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]; rfl
    exact runMultiClocked_step cmpGuard1Mach 3 hs1
      (runMultiClocked_step cmpGuard1Mach 2 hs2
        (runMultiClocked_step cmpGuard1Mach 1 hs3
          (runMultiClocked_step cmpGuard1Mach 0 hs4 rfl)))

private theorem cmpGuard1_stepPairNeq (a b : Bool) (hne : a ≠ b) (rest revPrev : List Bool)
    (il : List TmCell) (w0 : WorkTape) :
    runMultiClocked cmpGuard1Mach 4
      { q := 3, io := ioReading il (a :: b :: rest) [],
        work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
    ({ q := 10, io := ioReading (none :: none :: il) rest [],
       work := work3 w0 { q := (), head := none, left := (b :: a :: revPrev).map some, right := [] }
         (unaryWorkTape 0 [] []) },
     4) := by
  cases a <;> cases b
  · exact absurd rfl hne
  · have hs1 : stepMulti cmpGuard1Mach
        { q := 3, io := ioReading il (false :: true :: rest) [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 4, io := { q := (), head := none, left := il, right := encodeRight (true :: rest) ++ [] },
               work := work3 w0 { q := (), head := some false, left := revPrev.map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs2 : stepMulti cmpGuard1Mach
        { q := 4, io := { q := (), head := none, left := il, right := encodeRight (true :: rest) ++ [] },
          work := work3 w0 { q := (), head := some false, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 6, io := ioReading (none :: il) (true :: rest) [],
               work := work3 w0 { q := (), head := none, left := (false :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]; rfl
    have hs3 : stepMulti cmpGuard1Mach
        { q := 6, io := ioReading (none :: il) (true :: rest) [],
          work := work3 w0 { q := (), head := none, left := (false :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 9, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
               work := work3 w0 { q := (), head := some true, left := (false :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs4 : stepMulti cmpGuard1Mach
        { q := 9, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
          work := work3 w0 { q := (), head := some true, left := (false :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 10, io := ioReading (none :: none :: il) rest [],
               work := work3 w0 { q := (), head := none, left := (true :: false :: revPrev).map some, right := [] }
                 (unaryWorkTape 0 [] []) } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end, unaryWorkTape_empty]; rfl
    exact runMultiClocked_step cmpGuard1Mach 3 hs1
      (runMultiClocked_step cmpGuard1Mach 2 hs2
        (runMultiClocked_step cmpGuard1Mach 1 hs3
          (runMultiClocked_step cmpGuard1Mach 0 hs4 rfl)))
  · have hs1 : stepMulti cmpGuard1Mach
        { q := 3, io := ioReading il (true :: false :: rest) [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 5, io := { q := (), head := none, left := il, right := encodeRight (false :: rest) ++ [] },
               work := work3 w0 { q := (), head := some true, left := revPrev.map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs2 : stepMulti cmpGuard1Mach
        { q := 5, io := { q := (), head := none, left := il, right := encodeRight (false :: rest) ++ [] },
          work := work3 w0 { q := (), head := some true, left := revPrev.map some, right := [] } emptyWorkTape } =
        some { q := 7, io := ioReading (none :: il) (false :: rest) [],
               work := work3 w0 { q := (), head := none, left := (true :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end]; rfl
    have hs3 : stepMulti cmpGuard1Mach
        { q := 7, io := ioReading (none :: il) (false :: rest) [],
          work := work3 w0 { q := (), head := none, left := (true :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 9, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
               work := work3 w0 { q := (), head := some false, left := (true :: revPrev).map some, right := [] } emptyWorkTape } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, encodeRight_cons, List.cons_append]
      rw [applyTapeOp_work3]; rfl
    have hs4 : stepMulti cmpGuard1Mach
        { q := 9, io := { q := (), head := none, left := none :: il, right := encodeRight rest ++ [] },
          work := work3 w0 { q := (), head := some false, left := (true :: revPrev).map some, right := [] } emptyWorkTape } =
        some { q := 10, io := ioReading (none :: none :: il) rest [],
               work := work3 w0 { q := (), head := none, left := (false :: true :: revPrev).map some, right := [] }
                 (unaryWorkTape 0 [] []) } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveRight_ioBlank, applyTapeOp_work3, moveRight_map_some_end, unaryWorkTape_empty]; rfl
    exact runMultiClocked_step cmpGuard1Mach 3 hs1
      (runMultiClocked_step cmpGuard1Mach 2 hs2
        (runMultiClocked_step cmpGuard1Mach 1 hs3
          (runMultiClocked_step cmpGuard1Mach 0 hs4 rfl)))
  · exact absurd rfl hne

private theorem cmpGuard1_readRest_bound (bound : Nat) :
    ∀ (rs revPrev : List Bool) (il : List TmCell) (_hr : rs.length ≤ bound)
      (_hil : ∀ c ∈ il, c = none) (w0 : WorkTape),
      ∃ (il' : List TmCell), (∀ c ∈ il', c = none) ∧
        runMultiClocked cmpGuard1Mach (2 * rs.length + 1)
          { q := 3, io := ioReading il rs [],
            work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] }
              emptyWorkTape } =
        ({ q := 12, io := ioBefore il' [] [],
           work := work3 w0 (w0Active (rs.reverse ++ revPrev) [none])
             (unaryWorkTape (dec rs).2.length [] []) },
         2 * rs.length + 1) := by
  induction bound with
  | zero =>
    intro rs revPrev il hr hil w0
    have hrs : rs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hr)
    subst hrs
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti cmpGuard1Mach
        { q := 3, io := ioReading il [] [],
          work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] }
            emptyWorkTape } =
        some { q := 12, io := ioBefore il [] [],
               work := work3 w0 (w0Active revPrev [none]) (unaryWorkTape 0 [] []) } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioReading, ioBefore]
      rw [applyTapeOp_work3, moveLeft_map_some, unaryWorkTape_empty]
      rfl
    exact runMultiClocked_step cmpGuard1Mach 0 hstep rfl
  | succ n ih =>
    intro rs revPrev il hr hil w0
    cases rs with
    | nil =>
      refine ⟨il, hil, ?_⟩
      have hstep : stepMulti cmpGuard1Mach
          { q := 3, io := ioReading il [] [],
            work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] }
              emptyWorkTape } =
          some { q := 12, io := ioBefore il [] [],
                 work := work3 w0 (w0Active revPrev [none]) (unaryWorkTape 0 [] []) } := by
        dsimp only [stepMulti, cmpGuard1Mach, ioReading, ioBefore]
        rw [applyTapeOp_work3, moveLeft_map_some, unaryWorkTape_empty]
        rfl
      exact runMultiClocked_step cmpGuard1Mach 0 hstep rfl
    | cons a tail =>
      cases tail with
      | nil =>
        have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
        refine ⟨none :: il, hil1, ?_⟩
        cases a with
        | false =>
          have hs1 : stepMulti cmpGuard1Mach
              { q := 3, io := ioReading il [false] [],
                work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
              some { q := 4, io := { q := (), head := none, left := il, right := [] },
                     work := work3 w0 { q := (), head := some false, left := revPrev.map some, right := [] } emptyWorkTape } := by
            dsimp only [stepMulti, cmpGuard1Mach, ioReading]
            rw [applyTapeOp_work3]
            rfl
          have hs2 : stepMulti cmpGuard1Mach
              { q := 4, io := { q := (), head := none, left := il, right := [] },
                work := work3 w0 { q := (), head := some false, left := revPrev.map some, right := [] } emptyWorkTape } =
              some { q := 6, io := ioReading (none :: il) [] [],
                     work := work3 w0 { q := (), head := none, left := (false :: revPrev).map some, right := [] } emptyWorkTape } := by
            dsimp only [stepMulti, cmpGuard1Mach]
            rw [applyTapeOp_work3, moveRight_map_some_end]
            rfl
          have hs3 : stepMulti cmpGuard1Mach
              { q := 6, io := ioReading (none :: il) [] [],
                work := work3 w0 { q := (), head := none, left := (false :: revPrev).map some, right := [] } emptyWorkTape } =
              some { q := 12, io := ioBefore (none :: il) [] [],
                     work := work3 w0 (w0Active (false :: revPrev) [none]) (unaryWorkTape 0 [] []) } := by
            dsimp only [stepMulti, cmpGuard1Mach, ioReading, ioBefore]
            rw [applyTapeOp_work3, moveLeft_map_some, unaryWorkTape_empty]
            rfl
          exact runMultiClocked_step cmpGuard1Mach 2 hs1
            (runMultiClocked_step cmpGuard1Mach 1 hs2
              (runMultiClocked_step cmpGuard1Mach 0 hs3 rfl))
        | true =>
          have hs1 : stepMulti cmpGuard1Mach
              { q := 3, io := ioReading il [true] [],
                work := work3 w0 { q := (), head := none, left := revPrev.map some, right := [] } emptyWorkTape } =
              some { q := 5, io := { q := (), head := none, left := il, right := [] },
                     work := work3 w0 { q := (), head := some true, left := revPrev.map some, right := [] } emptyWorkTape } := by
            dsimp only [stepMulti, cmpGuard1Mach, ioReading]
            rw [applyTapeOp_work3]
            rfl
          have hs2 : stepMulti cmpGuard1Mach
              { q := 5, io := { q := (), head := none, left := il, right := [] },
                work := work3 w0 { q := (), head := some true, left := revPrev.map some, right := [] } emptyWorkTape } =
              some { q := 7, io := ioReading (none :: il) [] [],
                     work := work3 w0 { q := (), head := none, left := (true :: revPrev).map some, right := [] } emptyWorkTape } := by
            dsimp only [stepMulti, cmpGuard1Mach]
            rw [applyTapeOp_work3, moveRight_map_some_end]
            rfl
          have hs3 : stepMulti cmpGuard1Mach
              { q := 7, io := ioReading (none :: il) [] [],
                work := work3 w0 { q := (), head := none, left := (true :: revPrev).map some, right := [] } emptyWorkTape } =
              some { q := 12, io := ioBefore (none :: il) [] [],
                     work := work3 w0 (w0Active (true :: revPrev) [none]) (unaryWorkTape 0 [] []) } := by
            dsimp only [stepMulti, cmpGuard1Mach, ioReading, ioBefore]
            rw [applyTapeOp_work3, moveLeft_map_some, unaryWorkTape_empty]
            rfl
          exact runMultiClocked_step cmpGuard1Mach 2 hs1
            (runMultiClocked_step cmpGuard1Mach 1 hs2
              (runMultiClocked_step cmpGuard1Mach 0 hs3 rfl))
      | cons b rest =>
        have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
        have hil2 : ∀ c ∈ (none :: none :: il), c = none := allNone_cons_none rfl hil1
        have hlen : rest.length ≤ n := by
          simp only [List.length_cons] at hr; omega
        by_cases heq : a = b
        · subst heq
          have hp := cmpGuard1_stepPairEq a rest revPrev il hil w0
          obtain ⟨il', hil', hrun⟩ := ih rest (a :: a :: revPrev) (none :: none :: il) hlen hil2 w0
          refine ⟨il', hil', ?_⟩
          have hc := runMultiClocked_chain cmpGuard1Mach 4 (2 * rest.length + 1) _ _ hp
          rw [hrun] at hc
          dsimp only at hc
          have hsteps : 2 * (a :: a :: rest).length + 1 = 4 + (2 * rest.length + 1) := by
            simp only [List.length_cons]; omega
          rw [hsteps, hc]
          have hdec : (dec (a :: a :: rest)).2 = (dec rest).2 := by
            dsimp [dec]; rw [if_pos rfl]
          rw [hdec]
          simp only [List.reverse_cons, List.append_assoc]
          rfl
        · have hp := cmpGuard1_stepPairNeq a b heq rest revPrev il w0
          obtain ⟨il', hil', hcopy⟩ := cmpGuard1_copyInY rest (b :: a :: revPrev) 0 (none :: none :: il) hil2 w0
          refine ⟨il', hil', ?_⟩
          have hc := runMultiClocked_chain cmpGuard1Mach 4 (2 * rest.length + 1) _ _ hp
          rw [hcopy] at hc
          dsimp only at hc
          have hsteps : 2 * (a :: b :: rest).length + 1 = 4 + (2 * rest.length + 1) := by
            simp only [List.length_cons]; omega
          rw [hsteps, hc, Nat.zero_add]
          have hdec : (dec (a :: b :: rest)).2 = rest := by
            dsimp [dec]; rw [if_neg heq]
          rw [hdec]
          simp only [List.reverse_cons, List.append_assoc]
          rfl

private theorem cmpGuard1_emitRest (us acc : List Bool) (il r1 : List TmCell)
    (hil : ∀ c ∈ il, c = none) (w0 w2 : WorkTape) :
    ∃ (il' : List TmCell) (w1' : WorkTape), (∀ c ∈ il', c = none) ∧
      runMultiClocked cmpGuard1Mach (2 * us.length + 1)
        { q := 12, io := ioBefore il acc [],
          work := work3 w0 (w0Active us r1) w2 } =
      ({ q := 14, io := ioBefore il' (us.reverse ++ acc) [],
         work := work3 (applyTapeOp (some Stmt.moveLeft) w0) w1'
           (applyTapeOp (some Stmt.moveLeft) w2) },
       2 * us.length + 1) := by
  induction us generalizing acc il r1 with
  | nil =>
    refine ⟨il, w0Active [] r1, hil, ?_⟩
    have hstep : stepMulti cmpGuard1Mach
        { q := 12, io := ioBefore il acc [], work := work3 w0 (w0Active [] r1) w2 } =
        some { q := 14, io := ioBefore il acc [],
               work := work3 (applyTapeOp (some Stmt.moveLeft) w0) (w0Active [] r1)
                 (applyTapeOp (some Stmt.moveLeft) w2) } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [work3_one_head]
      dsimp only [w0Active]
      rw [applyTapeOp_work3]
      rfl
    rw [show 2 * ([] : List Bool).length + 1 = 0 + 1 from rfl, List.reverse_nil, List.nil_append]
    exact runMultiClocked_step cmpGuard1Mach 0 hstep rfl
  | cons a rest ih =>
    have hil1 : ∀ c ∈ il.tail, c = none := allNone_tail il hil
    obtain ⟨il', w1', hil', hih⟩ := ih (a :: acc) il.tail (some a :: r1) hil1
    refine ⟨il', w1', hil', ?_⟩
    have hs1 : stepMulti cmpGuard1Mach
        { q := 12, io := ioBefore il acc [], work := work3 w0 (w0Active (a :: rest) r1) w2 } =
        some { q := 13, io := { q := (), head := some a, left := il, right := encodeRight acc ++ [] },
               work := work3 w0 (w0Active (a :: rest) r1) w2 } := by
      dsimp only [stepMulti, cmpGuard1Mach, ioBefore]
      rw [work3_one_head]
      dsimp only [w0Active]
      rw [applyTapeOp_work3]
      rfl
    have hs2 : stepMulti cmpGuard1Mach
        { q := 13, io := { q := (), head := some a, left := il, right := encodeRight acc ++ [] },
          work := work3 w0 (w0Active (a :: rest) r1) w2 } =
        some { q := 12, io := ioBefore il.tail (a :: acc) [],
               work := work3 w0 (w0Active rest (some a :: r1)) w2 } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [moveLeft_ioWritten il hil a acc [], applyTapeOp_work3, moveLeft_w0Active_cons a rest r1]
      rfl
    have h2 := runMultiClocked_step cmpGuard1Mach (2 * rest.length + 1) hs2 hih
    have h1 := runMultiClocked_step cmpGuard1Mach ((2 * rest.length + 1) + 1) hs1 h2
    have hsteps : 2 * (a :: rest).length + 1 = ((2 * rest.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem cmpGuard1_cmpLoop (yLen : Nat) :
    ∀ (m : Nat) (il r0 r2 : List TmCell) (acc : List Bool) (w1 : WorkTape),
      ∃ (w0' w2' : WorkTape),
        runMultiClocked cmpGuard1Mach (min yLen m + 1)
          { q := 14, io := ioBefore il acc [],
            work := work3 (unaryCmpTape m r0) w1 (unaryCmpTape yLen r2) } =
        ({ q := 15, io := { q := (), head := some (decide (yLen ≤ m)), left := il, right := encodeRight acc ++ [] },
           work := work3 w0' w1 w2' },
         min yLen m + 1) := by
  induction yLen with
  | zero =>
    intro m il r0 r2 acc w1
    refine ⟨unaryCmpTape m r0, unaryCmpTape 0 r2, ?_⟩
    have hstep : stepMulti cmpGuard1Mach
        { q := 14, io := ioBefore il acc [],
          work := work3 (unaryCmpTape m r0) w1 (unaryCmpTape 0 r2) } =
        some { q := 15, io := { q := (), head := some true, left := il, right := encodeRight acc ++ [] },
               work := work3 (unaryCmpTape m r0) w1 (unaryCmpTape 0 r2) } := by
      dsimp only [stepMulti, cmpGuard1Mach]
      rw [work3_two_head]
      dsimp only [unaryCmpTape, ioBefore]
      rw [applyTapeOp_work3]
      rfl
    have hmin : min 0 m + 1 = 0 + 1 := by omega
    rw [hmin, show decide (0 ≤ m) = true by simp]
    exact runMultiClocked_step cmpGuard1Mach 0 hstep rfl
  | succ y' ih =>
    intro m il r0 r2 acc w1
    cases m with
    | zero =>
      refine ⟨unaryCmpTape 0 r0, unaryCmpTape (y' + 1) r2, ?_⟩
      have hstep : stepMulti cmpGuard1Mach
          { q := 14, io := ioBefore il acc [],
            work := work3 (unaryCmpTape 0 r0) w1 (unaryCmpTape (y' + 1) r2) } =
          some { q := 15, io := { q := (), head := some false, left := il, right := encodeRight acc ++ [] },
                 work := work3 (unaryCmpTape 0 r0) w1 (unaryCmpTape (y' + 1) r2) } := by
        dsimp only [stepMulti, cmpGuard1Mach]
        rw [work3_two_head]
        dsimp only [unaryCmpTape]
        rw [work3_zero_head]
        dsimp only [unaryCmpTape, ioBefore]
        rw [applyTapeOp_work3]
        rfl
      have hmin : min (y' + 1) 0 + 1 = 0 + 1 := by omega
      have hdec : decide (y' + 1 ≤ 0) = false := by simp
      rw [hmin, hdec]
      exact runMultiClocked_step cmpGuard1Mach 0 hstep rfl
    | succ m' =>
      obtain ⟨w0', w2', hih⟩ := ih m' il (some true :: r0) (some true :: r2) acc w1
      refine ⟨w0', w2', ?_⟩
      have hstep : stepMulti cmpGuard1Mach
          { q := 14, io := ioBefore il acc [],
            work := work3 (unaryCmpTape (m' + 1) r0) w1 (unaryCmpTape (y' + 1) r2) } =
          some { q := 14, io := ioBefore il acc [],
                 work := work3 (unaryCmpTape m' (some true :: r0)) w1 (unaryCmpTape y' (some true :: r2)) } := by
        dsimp only [stepMulti, cmpGuard1Mach]
        rw [work3_two_head, unaryCmpTape_head_succ, work3_zero_head, unaryCmpTape_head_succ]
        dsimp only
        rw [applyTapeOp_work3, moveLeft_unaryCmpTape, moveLeft_unaryCmpTape]
        rfl
      have hmin : min (y' + 1) (m' + 1) + 1 = (min y' m' + 1) + 1 := by omega
      have hdec : decide (y' + 1 ≤ m' + 1) = decide (y' ≤ m') := by
        by_cases h : y' ≤ m'
        · have h1 : y' + 1 ≤ m' + 1 := by omega
          simp [h, h1]
        · have h1 : ¬ (y' + 1 ≤ m' + 1) := by omega
          simp [h, h1]
      rw [hmin, hdec]
      exact runMultiClocked_step cmpGuard1Mach (min y' m' + 1) hstep hih

private def cmpGuard1Steps (v : List Bool) : Nat :=
  match (splitLeadingTrues v).2 with
  | none => 2 * v.length
  | some rest =>
    (2 * (splitLeadingTrues v).1 + 2) + (2 * rest.length + 1) + (2 * rest.length + 1) +
      (min (dec rest).2.length (splitLeadingTrues v).1 + 1)

private theorem cmpGuard1Steps_le (v : List Bool) :
    cmpGuard1Steps v ≤ 8 * v.length + 5 := by
  dsimp only [cmpGuard1Steps]
  cases h2 : (splitLeadingTrues v).2 with
  | none =>
    dsimp only
    omega
  | some rest =>
    dsimp only
    have hlen := splitLeadingTrues_some_length v rest h2
    have hdec := (dec_length rest).2
    have hmin : min (dec rest).2.length (splitLeadingTrues v).1 ≤ rest.length :=
      Nat.le_trans (Nat.min_le_left _ _) hdec
    omega

private theorem cmpGuard1_trace (v : List Bool) :
    ∃ cFinal,
      stepMulti cmpGuard1Mach cFinal = none ∧
      runMultiClocked cmpGuard1Mach (8 * v.length + 5) (initMultiCfg 3 0 v) =
        (cFinal, cmpGuard1Steps v) ∧
      CfgEq cFinal.io
        (initWorkTape
          (match (splitLeadingTrues v).2 with
          | none => []
          | some rest => decide ((dec rest).2.length ≤ (splitLeadingTrues v).1) :: rest)) := by
  have hinit : initMultiCfg 3 0 v =
      { q := 0, io := ioReading [] v [],
        work := work3 (unaryWorkTape 0 [] []) emptyWorkTape emptyWorkTape } := by
    dsimp only [initMultiCfg]
    rw [initWorkTape_eq_ioReading v, unaryWorkTape_empty, ← work3_all_empty]
    rfl
  have hrm := cmpGuard1_readM v [] 0 allNone_nil_list
  cases h2 : (splitLeadingTrues v).2 with
  | none =>
    rw [h2] at hrm
    obtain ⟨il', hil', hrun⟩ := hrm
    rw [← hinit, Nat.zero_add] at hrun
    have hhalt : stepMulti cmpGuard1Mach
        { q := 0, io := ioReading il' [] [],
          work := work3 (unaryWorkTape v.length [] []) emptyWorkTape emptyWorkTape } = none := rfl
    have hstepsEq : cmpGuard1Steps v = 2 * v.length := by
      dsimp only [cmpGuard1Steps]; rw [h2]
    have hle := cmpGuard1Steps_le v
    rw [← hstepsEq] at hrun
    have hfin := runMultiClocked_finish cmpGuard1Mach (cmpGuard1Steps v)
      (8 * v.length + 5 - cmpGuard1Steps v) _ _ hrun hhalt
    rw [Nat.add_sub_cancel' hle] at hfin
    refine ⟨_, hhalt, hfin, ?_⟩
    exact ⟨rfl, rfl, allNone_blankEq hil', ⟨0, 0, rfl⟩⟩
  | some rest =>
    rw [h2] at hrm
    obtain ⟨il1, hil1, hrun1⟩ := hrm
    rw [← hinit, Nat.zero_add] at hrun1
    obtain ⟨il2, hil2, hrun2⟩ :=
      cmpGuard1_readRest_bound rest.length rest [] il1 (Nat.le_refl _) hil1
        (unaryWorkTape (splitLeadingTrues v).1 [] [])
    rw [List.append_nil] at hrun2
    dsimp only [List.map] at hrun2
    change runMultiClocked cmpGuard1Mach (2 * rest.length + 1)
      { q := 3, io := ioReading il1 rest [],
        work := work3 (unaryWorkTape (splitLeadingTrues v).1 [] []) emptyWorkTape emptyWorkTape } = _ at hrun2
    obtain ⟨il3, w1', hil3, hrun3⟩ :=
      cmpGuard1_emitRest rest.reverse [] il2 [none] hil2
        (unaryWorkTape (splitLeadingTrues v).1 [] [])
        (unaryWorkTape (dec rest).2.length [] [])
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hrun3
    rw [moveLeft_unaryWorkTape_to_cmp (splitLeadingTrues v).1,
      moveLeft_unaryWorkTape_to_cmp (dec rest).2.length] at hrun3
    obtain ⟨w0', w2', hrun4⟩ :=
      cmpGuard1_cmpLoop (dec rest).2.length (splitLeadingTrues v).1 il3 [none] [none] rest w1'
    have hc34 := runMultiClocked_chain cmpGuard1Mach (2 * rest.length + 1)
      (min (dec rest).2.length (splitLeadingTrues v).1 + 1) _ _ hrun3
    rw [hrun4] at hc34
    dsimp only at hc34
    have hc234 := runMultiClocked_chain cmpGuard1Mach (2 * rest.length + 1)
      ((2 * rest.length + 1) + (min (dec rest).2.length (splitLeadingTrues v).1 + 1)) _ _ hrun2
    rw [hc34] at hc234
    dsimp only at hc234
    have hc1234 := runMultiClocked_chain cmpGuard1Mach (2 * (splitLeadingTrues v).1 + 2)
      ((2 * rest.length + 1) + ((2 * rest.length + 1) + (min (dec rest).2.length (splitLeadingTrues v).1 + 1)))
      _ _ hrun1
    rw [hc234] at hc1234
    dsimp only at hc1234
    have hhalt : stepMulti cmpGuard1Mach
        { q := 15,
          io := { q := (), head := some (decide ((dec rest).2.length ≤ (splitLeadingTrues v).1)),
                  left := il3, right := encodeRight rest ++ [] },
          work := work3 w0' w1' w2' } = none := rfl
    have hstepsEq : cmpGuard1Steps v =
        (2 * (splitLeadingTrues v).1 + 2) +
          ((2 * rest.length + 1) + ((2 * rest.length + 1) +
            (min (dec rest).2.length (splitLeadingTrues v).1 + 1))) := by
      dsimp only [cmpGuard1Steps]
      rw [h2]
      dsimp only
      omega
    rw [← hstepsEq] at hc1234
    have hle := cmpGuard1Steps_le v
    have hfin := runMultiClocked_finish cmpGuard1Mach (cmpGuard1Steps v)
      (8 * v.length + 5 - cmpGuard1Steps v) _ _ hc1234 hhalt
    rw [Nat.add_sub_cancel' hle] at hfin
    refine ⟨_, hhalt, hfin, ?_⟩
    dsimp only
    exact ⟨rfl, rfl, allNone_blankEq hil3, ⟨0, 0, List.append_nil _⟩⟩

/-- Guard comparator on `encGuard1 m w`: outputs `decide ((dec w).2.length ≤ m) :: w`. -/
def cmpGuard1MultiTapeTM0 : MultiTapeTM0 where
  numWork := 3
  start := 0
  mach := cmpGuard1Mach
  fuel v := 8 * v.length + 5
  halted v := by
    obtain ⟨cFinal, hhalt, hrun, _⟩ := cmpGuard1_trace v
    change stepMulti cmpGuard1Mach
      (runMultiClocked cmpGuard1Mach (8 * v.length + 5) (initMultiCfg 3 0 v)).1 = none
    rw [hrun]
    exact hhalt
  clean v := by
    obtain ⟨cFinal, _, hrun, hcfg⟩ := cmpGuard1_trace v
    change CfgEq
      (runMultiClocked cmpGuard1Mach (8 * v.length + 5) (initMultiCfg 3 0 v)).1.io
      (initWorkTape (decodeCfg
        (runMultiClocked cmpGuard1Mach (8 * v.length + 5) (initMultiCfg 3 0 v)).1.io))
    rw [hrun]
    dsimp only
    cases h2 : (splitLeadingTrues v).2 with
    | none =>
      rw [h2] at hcfg
      rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
      exact hcfg
    | some rest =>
      rw [h2] at hcfg
      rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
      exact hcfg

theorem cmpGuard1MultiTapeTM0_out (m : Nat) (w : List Bool) :
    multiTapeTm0CostModel.out cmpGuard1MultiTapeTM0 (encGuard1 m w) =
      decide ((dec w).2.length ≤ m) :: w := by
  obtain ⟨cFinal, _, hrun, hcfg⟩ := cmpGuard1_trace (encGuard1 m w)
  change decodeCfg
    (runMultiClocked cmpGuard1Mach (8 * (encGuard1 m w).length + 5)
      (initMultiCfg 3 0 (encGuard1 m w))).1.io = _
  rw [hrun]
  dsimp only
  rw [splitLeadingTrues_encGuard1 m w] at hcfg
  dsimp only at hcfg
  rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]

theorem cmpGuard1MultiTapeTM0_poly :
    PolyProg multiTapeTm0CostModel cmpGuard1MultiTapeTM0 :=
  ⟨8, 1, fun v => by
    have hle : (runMultiClocked cmpGuard1Mach (8 * v.length + 5) (initMultiCfg 3 0 v)).2 ≤
        8 * v.length + 5 := runMultiClocked_steps_le _ _ _
    change (runMultiClocked cmpGuard1Mach (8 * v.length + 5) (initMultiCfg 3 0 v)).2 ≤
      8 * (v.length + 1) ^ 1
    rw [Nat.pow_one]
    omega⟩

private def runIfTrueMach (e : MultiTapeTM0) : MultiMachine e.numWork :=
  fun q ioHd wh =>
    match q with
    | 0 =>
      match ioHd with
      | some true => some (1, some (Stmt.write none), fun _ => none)
      | some false => some (2, some (Stmt.write none), fun _ => none)
      | none => none
    | 1 => some (e.start + 4, some Stmt.moveRight, fun _ => none)
    | 2 => some (3, some Stmt.moveRight, fun _ => none)
    | 3 =>
      match ioHd with
      | some _ => some (2, some (Stmt.write none), fun _ => none)
      | none => none
    | n + 4 =>
      match e.mach n ioHd wh with
      | none => none
      | some (q', ioOp, whOps) => some (q' + 4, ioOp, whOps)

private theorem runIfTrue_eraseFalse (e : MultiTapeTM0) (bs : List Bool) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) (wh : Fin e.numWork → WorkTape) :
    ∃ (il' : List TmCell), (∀ c ∈ il', c = none) ∧
      runMultiClocked (runIfTrueMach e) (2 * bs.length)
        { q := 3, io := ioReading il bs [], work := wh } =
      ({ q := 3, io := ioReading il' [] [], work := wh }, 2 * bs.length) := by
  induction bs generalizing il with
  | nil => exact ⟨il, hil, rfl⟩
  | cons b rest ih =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    obtain ⟨il', hil', hih⟩ := ih (none :: il) hil1
    refine ⟨il', hil', ?_⟩
    have hwId : (fun i : Fin e.numWork => applyTapeOp (none : Option (Stmt TmCell)) (wh i)) = wh :=
      rfl
    have hs1 : stepMulti (runIfTrueMach e)
        { q := 3, io := ioReading il (b :: rest) [], work := wh } =
        some { q := 2, io := { q := (), head := none, left := il, right := encodeRight rest ++ [] }, work := wh } := by
      dsimp only [stepMulti, runIfTrueMach, ioReading, encodeRight_cons, List.cons_append]
      rw [hwId]
      rfl
    have hs2 : stepMulti (runIfTrueMach e)
        { q := 2, io := { q := (), head := none, left := il, right := encodeRight rest ++ [] }, work := wh } =
        some { q := 3, io := ioReading (none :: il) rest [], work := wh } := by
      dsimp only [stepMulti, runIfTrueMach]
      rw [moveRight_ioBlank, hwId]
    have h2 := runMultiClocked_step (runIfTrueMach e) (2 * rest.length) hs2 hih
    have h1 := runMultiClocked_step (runIfTrueMach e) (2 * rest.length + 1) hs1 h2
    have hsteps : 2 * (b :: rest).length = (2 * rest.length + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1]

private theorem runIfTrue_lift_e (e : MultiTapeTM0) (f : Nat) (c : MultiCfg e.numWork) :
    runMultiClocked (runIfTrueMach e) f { q := c.q + 4, io := c.io, work := c.work } =
      (let r := runMultiClocked e.mach f c
       ({ q := r.1.q + 4, io := r.1.io, work := r.1.work }, r.2)) := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    dsimp only [runMultiClocked]
    cases hs : stepMulti e.mach c with
    | none =>
      have hm : e.mach c.q c.io.head (fun i => (c.work i).head) = none :=
        (stepMulti_eq_none_iff e.mach c).mp hs
      have hsl : stepMulti (runIfTrueMach e) { q := c.q + 4, io := c.io, work := c.work } = none := by
        dsimp only [stepMulti, runIfTrueMach]
        rw [hm]
      rw [hsl]
    | some c' =>
      have hm_some : ∃ q' ioOp whOps,
          e.mach c.q c.io.head (fun i => (c.work i).head) = some (q', ioOp, whOps) ∧
          c' = { q := q', io := applyTapeOp ioOp c.io, work := fun i => applyTapeOp (whOps i) (c.work i) } := by
        dsimp only [stepMulti] at hs
        cases hm : e.mach c.q c.io.head (fun i => (c.work i).head) with
        | none => rw [hm] at hs; cases hs
        | some val =>
          rcases val with ⟨q', ioOp, whOps⟩
          rw [hm] at hs
          dsimp only at hs
          injection hs with hc'
          exact ⟨q', ioOp, whOps, rfl, hc'.symm⟩
      rcases hm_some with ⟨q', ioOp, whOps, hm, rfl⟩
      have hsl : stepMulti (runIfTrueMach e) { q := c.q + 4, io := c.io, work := c.work } =
          some { q := q' + 4, io := applyTapeOp ioOp c.io,
                 work := fun i => applyTapeOp (whOps i) (c.work i) } := by
        dsimp only [stepMulti, runIfTrueMach]
        rw [hm]
      rw [hsl]
      dsimp only
      rw [ih { q := q', io := applyTapeOp ioOp c.io, work := fun i => applyTapeOp (whOps i) (c.work i) }]

private theorem runIfTrue_trace_true (e : MultiTapeTM0) (w : List Bool) :
    let fin := (runMultiClocked e.mach (e.fuel w) (initMultiCfg e.numWork e.start w)).1
    let steps := (runMultiClocked e.mach (e.fuel w) (initMultiCfg e.numWork e.start w)).2
    ∃ cFinal,
      MultiCfgEq cFinal { q := fin.q + 4, io := fin.io, work := fin.work } ∧
      stepMulti (runIfTrueMach e) cFinal = none ∧
      runMultiClocked (runIfTrueMach e) (2 * (true :: w).length + 2 + e.fuel w)
        (initMultiCfg e.numWork 0 (true :: w)) = (cFinal, 2 + steps) := by
  have hs1 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 (true :: w)) =
      some { q := 1, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
             work := fun _ => emptyWorkTape } := by
    dsimp only [stepMulti, runIfTrueMach, initMultiCfg, initWorkTape, initCfg, encodeRight_cons]
    rw [List.append_nil]
    rfl
  have hs2 : stepMulti (runIfTrueMach e)
      { q := 1, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
        work := fun _ => emptyWorkTape } =
      some { q := e.start + 4, io := ioReading [none] w [], work := fun _ => emptyWorkTape } := by
    dsimp only [stepMulti, runIfTrueMach]
    rw [moveRight_ioBlank]
    rfl
  have hioEq : CfgEq (ioReading [none] w []) (initWorkTape w) := by
    cases w with
    | nil => exact ⟨rfl, rfl, allNone_blankEq (allNone_cons_none rfl allNone_nil_list), ⟨0, 0, rfl⟩⟩
    | cons b bs =>
      exact ⟨rfl, rfl, allNone_blankEq (allNone_cons_none rfl allNone_nil_list), ⟨0, 0, List.append_nil _⟩⟩
  let c0 : MultiCfg e.numWork := { q := e.start, io := ioReading [none] w [], work := fun _ => emptyWorkTape }
  have hc0Eq : MultiCfgEq c0 (initMultiCfg e.numWork e.start w) :=
    ⟨rfl, hioEq, fun _ => CfgEq.rfl_of _⟩
  have hcongr := runMultiClocked_congr e.mach (e.fuel w) hc0Eq
  have hlift := runIfTrue_lift_e e (e.fuel w) c0
  have hsteps_le : (runMultiClocked e.mach (e.fuel w) c0).2 ≤ e.fuel w :=
    runMultiClocked_steps_le e.mach (e.fuel w) c0
  have hhalt_c0 : stepMulti e.mach (runMultiClocked e.mach (e.fuel w) c0).1 = none :=
    stepMulti_congr_none (MultiCfgEq.symm_of hcongr.1) (e.halted w)
  have hhalt_lift : stepMulti (runIfTrueMach e)
      { q := (runMultiClocked e.mach (e.fuel w) c0).1.q + 4,
        io := (runMultiClocked e.mach (e.fuel w) c0).1.io,
        work := (runMultiClocked e.mach (e.fuel w) c0).1.work } = none := by
    have hm : e.mach (runMultiClocked e.mach (e.fuel w) c0).1.q
        (runMultiClocked e.mach (e.fuel w) c0).1.io.head
        (fun i => ((runMultiClocked e.mach (e.fuel w) c0).1.work i).head) = none :=
      (stepMulti_eq_none_iff e.mach _).mp hhalt_c0
    dsimp only [stepMulti, runIfTrueMach]
    rw [hm]
  have hmid := runMultiClocked_step (runIfTrueMach e) _ hs1
    (runMultiClocked_step (runIfTrueMach e) _ hs2 hlift)
  have hhalt_mid : stepMulti (runIfTrueMach e)
      (runMultiClocked (runIfTrueMach e) ((e.fuel w + 1) + 1) (initMultiCfg e.numWork 0 (true :: w))).1 = none := by
    rw [hmid]
    exact hhalt_lift
  have hbound : (runMultiClocked (runIfTrueMach e) ((e.fuel w + 1) + 1)
      (initMultiCfg e.numWork 0 (true :: w))).2 ≤ 2 * (true :: w).length + 2 + e.fuel w := by
    rw [hmid]
    dsimp only
    omega
  have hfin := runMultiClocked_halt_mono (runIfTrueMach e) ((e.fuel w + 1) + 1)
    (initMultiCfg e.numWork 0 (true :: w)) hhalt_mid (2 * (true :: w).length + 2 + e.fuel w) hbound
  rw [hmid] at hfin
  refine ⟨{ q := (runMultiClocked e.mach (e.fuel w) c0).1.q + 4,
            io := (runMultiClocked e.mach (e.fuel w) c0).1.io,
            work := (runMultiClocked e.mach (e.fuel w) c0).1.work },
    ⟨congrArg (· + 4) hcongr.1.1, hcongr.1.2.1, hcongr.1.2.2⟩, hhalt_lift, ?_⟩
  rw [hfin, hcongr.2]
  exact Prod.ext rfl (by omega)

/-- Conditional wrapper `MultiTapeTM0`: on `true :: w`, runs `e` on `w`; on `false :: _` or `[]`,
erases IO cleanly and outputs `[]`. -/
def runIfTrueMultiTapeTM0 (e : MultiTapeTM0) : MultiTapeTM0 where
  numWork := e.numWork
  start := 0
  mach := runIfTrueMach e
  fuel v := 2 * v.length + 2 + e.fuel v.tail
  halted v := by
    cases v with
    | nil =>
      have h0 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 []) = none := rfl
      rw [runMultiClocked_halted_const (runIfTrueMach e) _ _ h0]
      exact h0
    | cons b w =>
      cases b with
      | false =>
        have hs1 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 (false :: w)) =
            some { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
                   work := fun _ => emptyWorkTape } := by
          dsimp only [stepMulti, runIfTrueMach, initMultiCfg, initWorkTape, initCfg, encodeRight_cons]
          rw [List.append_nil]; rfl
        have hs2 : stepMulti (runIfTrueMach e)
            { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
              work := fun _ => emptyWorkTape } =
            some { q := 3, io := ioReading [none] w [], work := fun _ => emptyWorkTape } := by
          dsimp only [stepMulti, runIfTrueMach]; rw [moveRight_ioBlank]; rfl
        obtain ⟨il', hil', herase⟩ := runIfTrue_eraseFalse e w [none]
          (allNone_cons_none rfl allNone_nil_list) (fun _ => emptyWorkTape)
        have hhalt : stepMulti (runIfTrueMach e)
            { q := 3, io := ioReading il' [] [], work := fun _ => emptyWorkTape } = none := rfl
        have h2 := runMultiClocked_step (runIfTrueMach e) _ hs1
          (runMultiClocked_step (runIfTrueMach e) _ hs2 herase)
        have hfin := runMultiClocked_finish (runIfTrueMach e) (2 * w.length + 1 + 1)
          (2 + e.fuel w) _ _ h2 hhalt
        have hlen : (2 * w.length + 1 + 1) + (2 + e.fuel w) =
            2 * (false :: w).length + 2 + e.fuel (false :: w).tail := by
          simp only [List.length_cons, List.tail_cons]; omega
        change stepMulti (runIfTrueMach e)
          (runMultiClocked (runIfTrueMach e) (2 * (false :: w).length + 2 + e.fuel (false :: w).tail)
            (initMultiCfg e.numWork 0 (false :: w))).1 = none
        rw [← hlen, hfin]
        exact hhalt
      | true =>
        obtain ⟨cFinal, _, hhalt, hrun⟩ := runIfTrue_trace_true e w
        change stepMulti (runIfTrueMach e)
          (runMultiClocked (runIfTrueMach e) (2 * (true :: w).length + 2 + e.fuel (true :: w).tail)
            (initMultiCfg e.numWork 0 (true :: w))).1 = none
        dsimp only [List.tail_cons]
        rw [hrun]
        exact hhalt
  clean v := by
    cases v with
    | nil =>
      have h0 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 []) = none := rfl
      change CfgEq
        (runMultiClocked (runIfTrueMach e) (2 * ([] : List Bool).length + 2 + e.fuel [])
          (initMultiCfg e.numWork 0 [])).1.io
        (initWorkTape (decodeCfg
          (runMultiClocked (runIfTrueMach e) (2 * ([] : List Bool).length + 2 + e.fuel [])
            (initMultiCfg e.numWork 0 [])).1.io))
      rw [runMultiClocked_halted_const (runIfTrueMach e) _ _ h0]
      exact CfgEq.rfl_of _
    | cons b w =>
      cases b with
      | false =>
        have hs1 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 (false :: w)) =
            some { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
                   work := fun _ => emptyWorkTape } := by
          dsimp only [stepMulti, runIfTrueMach, initMultiCfg, initWorkTape, initCfg, encodeRight_cons]
          rw [List.append_nil]; rfl
        have hs2 : stepMulti (runIfTrueMach e)
            { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
              work := fun _ => emptyWorkTape } =
            some { q := 3, io := ioReading [none] w [], work := fun _ => emptyWorkTape } := by
          dsimp only [stepMulti, runIfTrueMach]; rw [moveRight_ioBlank]; rfl
        obtain ⟨il', hil', herase⟩ := runIfTrue_eraseFalse e w [none]
          (allNone_cons_none rfl allNone_nil_list) (fun _ => emptyWorkTape)
        have hhalt : stepMulti (runIfTrueMach e)
            { q := 3, io := ioReading il' [] [], work := fun _ => emptyWorkTape } = none := rfl
        have h2 := runMultiClocked_step (runIfTrueMach e) _ hs1
          (runMultiClocked_step (runIfTrueMach e) _ hs2 herase)
        have hfin := runMultiClocked_finish (runIfTrueMach e) (2 * w.length + 1 + 1)
          (2 + e.fuel w) _ _ h2 hhalt
        have hlen : (2 * w.length + 1 + 1) + (2 + e.fuel w) =
            2 * (false :: w).length + 2 + e.fuel (false :: w).tail := by
          simp only [List.length_cons, List.tail_cons]; omega
        change CfgEq
          (runMultiClocked (runIfTrueMach e) (2 * (false :: w).length + 2 + e.fuel (false :: w).tail)
            (initMultiCfg e.numWork 0 (false :: w))).1.io
          (initWorkTape (decodeCfg
            (runMultiClocked (runIfTrueMach e) (2 * (false :: w).length + 2 + e.fuel (false :: w).tail)
              (initMultiCfg e.numWork 0 (false :: w))).1.io))
        rw [← hlen, hfin]
        have hcfg : CfgEq (ioReading il' [] []) (initWorkTape []) :=
          ⟨rfl, rfl, allNone_blankEq hil', ⟨0, 0, rfl⟩⟩
        rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
        exact hcfg
      | true =>
        obtain ⟨cFinal, hceq, _, hrun⟩ := runIfTrue_trace_true e w
        change CfgEq
          (runMultiClocked (runIfTrueMach e) (2 * (true :: w).length + 2 + e.fuel (true :: w).tail)
            (initMultiCfg e.numWork 0 (true :: w))).1.io
          (initWorkTape (decodeCfg
            (runMultiClocked (runIfTrueMach e) (2 * (true :: w).length + 2 + e.fuel (true :: w).tail)
              (initMultiCfg e.numWork 0 (true :: w))).1.io))
        dsimp only [List.tail_cons]
        rw [hrun]
        have hdec : decodeCfg cFinal.io = multiTapeTm0CostModel.out e w := by
          rw [decodeCfg_congr hceq.2.1]
          rfl
        rw [hdec]
        exact CfgEq.trans_of hceq.2.1 (e.clean w)

theorem runIfTrueMultiTapeTM0_out_true (e : MultiTapeTM0) (w : List Bool) :
    multiTapeTm0CostModel.out (runIfTrueMultiTapeTM0 e) (true :: w) =
      multiTapeTm0CostModel.out e w := by
  obtain ⟨cFinal, hceq, _, hrun⟩ := runIfTrue_trace_true e w
  change decodeCfg
    (runMultiClocked (runIfTrueMach e) (2 * (true :: w).length + 2 + e.fuel (true :: w).tail)
      (initMultiCfg e.numWork 0 (true :: w))).1.io =
    multiTapeTm0CostModel.out e w
  dsimp only [List.tail_cons]
  rw [hrun]
  exact decodeCfg_congr hceq.2.1

theorem runIfTrueMultiTapeTM0_out_false (e : MultiTapeTM0) (w : List Bool) :
    multiTapeTm0CostModel.out (runIfTrueMultiTapeTM0 e) (false :: w) = [] := by
  have hs1 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 (false :: w)) =
      some { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
             work := fun _ => emptyWorkTape } := by
    dsimp only [stepMulti, runIfTrueMach, initMultiCfg, initWorkTape, initCfg, encodeRight_cons]
    rw [List.append_nil]; rfl
  have hs2 : stepMulti (runIfTrueMach e)
      { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
        work := fun _ => emptyWorkTape } =
      some { q := 3, io := ioReading [none] w [], work := fun _ => emptyWorkTape } := by
    dsimp only [stepMulti, runIfTrueMach]; rw [moveRight_ioBlank]; rfl
  obtain ⟨il', _, herase⟩ := runIfTrue_eraseFalse e w [none]
    (allNone_cons_none rfl allNone_nil_list) (fun _ => emptyWorkTape)
  have hhalt : stepMulti (runIfTrueMach e)
      { q := 3, io := ioReading il' [] [], work := fun _ => emptyWorkTape } = none := rfl
  have h2 := runMultiClocked_step (runIfTrueMach e) _ hs1
    (runMultiClocked_step (runIfTrueMach e) _ hs2 herase)
  have hfin := runMultiClocked_finish (runIfTrueMach e) (2 * w.length + 1 + 1)
    (2 + e.fuel w) _ _ h2 hhalt
  have hlen : (2 * w.length + 1 + 1) + (2 + e.fuel w) =
      2 * (false :: w).length + 2 + e.fuel (false :: w).tail := by
    simp only [List.length_cons, List.tail_cons]; omega
  change decodeCfg
    (runMultiClocked (runIfTrueMach e) (2 * (false :: w).length + 2 + e.fuel (false :: w).tail)
      (initMultiCfg e.numWork 0 (false :: w))).1.io = []
  rw [← hlen, hfin]
  rfl

theorem runIfTrueMultiTapeTM0_poly (e : MultiTapeTM0)
    (he : PolyProg multiTapeTm0CostModel e) :
    PolyProg multiTapeTm0CostModel (runIfTrueMultiTapeTM0 e) := by
  rcases he with ⟨c, k, hc⟩
  refine ⟨c + 4, max k 1, fun v => ?_⟩
  cases v with
  | nil =>
    have h0 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 []) = none := rfl
    dsimp only [CostModel.steps, multiTapeTm0CostModel, multiTapeRun, runIfTrueMultiTapeTM0]
    rw [runMultiClocked_halted_const (runIfTrueMach e) _ _ h0]
    exact Nat.zero_le _
  | cons b w =>
    cases b with
    | false =>
      have hs1 : stepMulti (runIfTrueMach e) (initMultiCfg e.numWork 0 (false :: w)) =
          some { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
                 work := fun _ => emptyWorkTape } := by
        dsimp only [stepMulti, runIfTrueMach, initMultiCfg, initWorkTape, initCfg, encodeRight_cons]
        rw [List.append_nil]; rfl
      have hs2 : stepMulti (runIfTrueMach e)
          { q := 2, io := { q := (), head := none, left := [], right := encodeRight w ++ [] },
            work := fun _ => emptyWorkTape } =
          some { q := 3, io := ioReading [none] w [], work := fun _ => emptyWorkTape } := by
        dsimp only [stepMulti, runIfTrueMach]; rw [moveRight_ioBlank]; rfl
      obtain ⟨il', _, herase⟩ := runIfTrue_eraseFalse e w [none]
        (allNone_cons_none rfl allNone_nil_list) (fun _ => emptyWorkTape)
      have hhalt : stepMulti (runIfTrueMach e)
          { q := 3, io := ioReading il' [] [], work := fun _ => emptyWorkTape } = none := rfl
      have h2 := runMultiClocked_step (runIfTrueMach e) _ hs1
        (runMultiClocked_step (runIfTrueMach e) _ hs2 herase)
      have hfin := runMultiClocked_finish (runIfTrueMach e) (2 * w.length + 1 + 1)
        (2 + e.fuel w) _ _ h2 hhalt
      have hlen : (2 * w.length + 1 + 1) + (2 + e.fuel w) =
          2 * (false :: w).length + 2 + e.fuel (false :: w).tail := by
        simp only [List.length_cons, List.tail_cons]; omega
      change (runMultiClocked (runIfTrueMach e) _ (initMultiCfg e.numWork 0 (false :: w))).2 ≤ _
      dsimp only [runIfTrueMultiTapeTM0]
      rw [← hlen, hfin]
      dsimp only
      have hpow1 : (false :: w).length + 1 ≤ ((false :: w).length + 1) ^ max k 1 := by
        have h1 := Nat.pow_le_pow_right (Nat.succ_pos ((false :: w).length)) (Nat.le_max_right k 1)
        rwa [Nat.pow_one] at h1
      have hlenW : (false :: w).length = w.length + 1 := rfl
      have h4p : 4 * ((false :: w).length + 1) ≤ (c + 4) * ((false :: w).length + 1) ^ max k 1 :=
        Nat.mul_le_mul (by omega) hpow1
      omega
    | true =>
      obtain ⟨cFinal, _, _, hrun⟩ := runIfTrue_trace_true e w
      change (runMultiClocked (runIfTrueMach e) (2 * (true :: w).length + 2 + e.fuel (true :: w).tail)
        (initMultiCfg e.numWork 0 (true :: w))).2 ≤ (c + 4) * ((true :: w).length + 1) ^ max k 1
      dsimp only [List.tail_cons]
      rw [hrun]
      dsimp only
      have hew : (runMultiClocked e.mach (e.fuel w) (initMultiCfg e.numWork e.start w)).2 ≤
          c * (w.length + 1) ^ k := hc w
      have hdx : w.length + 1 ≤ (true :: w).length + 1 := by
        simp only [List.length_cons]; omega
      have hpowx : (w.length + 1) ^ k ≤ ((true :: w).length + 1) ^ k :=
        Nat.pow_le_pow_left hdx k
      have hpowk : ((true :: w).length + 1) ^ k ≤ ((true :: w).length + 1) ^ max k 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left k 1)
      have hpow1 : (true :: w).length + 1 ≤ ((true :: w).length + 1) ^ max k 1 := by
        have h1 := Nat.pow_le_pow_right (Nat.succ_pos ((true :: w).length)) (Nat.le_max_right k 1)
        rwa [Nat.pow_one] at h1
      have h1 : c * (w.length + 1) ^ k ≤ c * ((true :: w).length + 1) ^ max k 1 :=
        Nat.mul_le_mul_left c (Nat.le_trans hpowx hpowk)
      have h2 : 2 ≤ 4 * ((true :: w).length + 1) ^ max k 1 := by
        have hppos : 1 ≤ ((true :: w).length + 1) ^ max k 1 := Nat.pow_pos (Nat.succ_pos _)
        omega
      have hrhs : c * ((true :: w).length + 1) ^ max k 1 + 4 * ((true :: w).length + 1) ^ max k 1 =
          (c + 4) * ((true :: w).length + 1) ^ max k 1 := (Nat.add_mul c 4 _).symm
      omega

/-- Witness-length guard compiler over `MultiTapeTM0`: on `tpair x y`, runs `e` if
`y.length ≤ c * (x.length + 1) ^ k` and returns `[]` otherwise. -/
def guardMultiTapeTM0 (c k : Nat) (e : MultiTapeTM0) : MultiTapeTM0 :=
  seqMultiTapeTM0 (runIfTrueMultiTapeTM0 e) (seqMultiTapeTM0 cmpGuard1MultiTapeTM0 (guardPowXSucc c k))

theorem guardMultiTapeTM0_out (c k : Nat) (e : MultiTapeTM0) (x y : List Bool) :
    multiTapeTm0CostModel.out (guardMultiTapeTM0 c k e) (tpair x y) =
      if y.length ≤ c * (x.length + 1) ^ k then multiTapeTm0CostModel.out e (tpair x y) else [] := by
  dsimp only [guardMultiTapeTM0]
  change (multiTapeRun (seqMultiTapeTM0 (runIfTrueMultiTapeTM0 e)
    (seqMultiTapeTM0 cmpGuard1MultiTapeTM0 (guardPowXSucc c k))) (tpair x y)).1 = _
  rw [seqMultiTapeTM0_out, seqMultiTapeTM0_out]
  change multiTapeTm0CostModel.out (runIfTrueMultiTapeTM0 e)
    (multiTapeTm0CostModel.out cmpGuard1MultiTapeTM0
      (multiTapeTm0CostModel.out (guardPowXSucc c k) (tpair x y))) = _
  rw [guardPowXSucc_out, dec_tpair, cmpGuard1MultiTapeTM0_out, dec_tpair]
  dsimp only
  by_cases hle : y.length ≤ c * (x.length + 1) ^ k
  · simp only [hle, decide_true]
    exact runIfTrueMultiTapeTM0_out_true e (tpair x y)
  · simp only [hle, decide_false]
    exact runIfTrueMultiTapeTM0_out_false e (tpair x y)

theorem guardMultiTapeTM0_poly (c k : Nat) (e : MultiTapeTM0)
    (he : PolyProg multiTapeTm0CostModel e) :
    PolyProg multiTapeTm0CostModel (guardMultiTapeTM0 c k e) :=
  comp_poly (comp_poly (guardPowXSucc_poly c k) cmpGuard1MultiTapeTM0_poly)
    (runIfTrueMultiTapeTM0_poly e he)

/-- Complete `PairTransport` instance for `multiTapeTm0CostModel` with `tpair`. -/
def multiTapePairTransport : PairTransport multiTapeTm0CostModel tpair where
  pmap := pmapMultiTapeTM0
  pmap_out := pmapMultiTapeTM0_out
  pmap_poly := pmapMultiTapeTM0_poly
  guard := guardMultiTapeTM0
  guard_out := guardMultiTapeTM0_out
  guard_poly := guardMultiTapeTM0_poly

theorem multiTape_p_transport {f g : multiTapeTm0CostModel.Prog}
    (hf : PolyProg multiTapeTm0CostModel f) (hg : PolyProg multiTapeTm0CostModel g)
    (hgf : ∀ x, multiTapeTm0CostModel.out g (multiTapeTm0CostModel.out f x) = x)
    {L L' : List Bool → Prop} (hL' : ∀ w, L' w ↔ L (multiTapeTm0CostModel.out g w)) :
    InP multiTapeTm0CostModel L ↔ InP multiTapeTm0CostModel L' :=
  p_transport hf hg hgf hL'

theorem multiTape_np_preimage {L : List Bool → Prop}
    (hL : NP multiTapeTm0CostModel tpair L) {h : multiTapeTm0CostModel.Prog}
    (hh : PolyProg multiTapeTm0CostModel h) :
    NP multiTapeTm0CostModel tpair (fun w => L (multiTapeTm0CostModel.out h w)) :=
  np_preimage multiTapePairTransport hL hh

theorem multiTape_np_transport {f g : multiTapeTm0CostModel.Prog}
    (hf : PolyProg multiTapeTm0CostModel f) (hg : PolyProg multiTapeTm0CostModel g)
    (hgf : ∀ x, multiTapeTm0CostModel.out g (multiTapeTm0CostModel.out f x) = x)
    {L L' : List Bool → Prop} (hL' : ∀ w, L' w ↔ L (multiTapeTm0CostModel.out g w)) :
    NP multiTapeTm0CostModel tpair L ↔ NP multiTapeTm0CostModel tpair L' :=
  np_transport multiTapePairTransport hf hg hgf hL'

end MultiTapePairTransport

section MultiTapeExpClock

open Computation.TuringRewriting
open Computation.PolyTimeClasses

private def expClockMach : MultiMachine 1 :=
  fun q ioHd wh =>
    match q with
    | 0 =>
      match ioHd with
      | some _ => some (1, some (Stmt.write none), fun _ => some (Stmt.write (some false)))
      | none => some (2, none, fun _ => some Stmt.moveLeft)
    | 1 => some (0, some Stmt.moveRight, fun _ => some Stmt.moveRight)
    | 2 =>
      match wh ⟨0, Nat.zero_lt_one⟩ with
      | some false => some (4, none, fun _ => some (Stmt.write (some true)))
      | some true => some (3, none, fun _ => some (Stmt.write (some false)))
      | none => none
    | 3 => some (2, none, fun _ => some Stmt.moveLeft)
    | 4 =>
      match wh ⟨0, Nat.zero_lt_one⟩ with
      | some _ => some (4, none, fun _ => some Stmt.moveRight)
      | none => some (2, none, fun _ => some Stmt.moveLeft)
    | _ + 5 => none

private theorem replicate_false_append_cons (k : Nat) (xs : List Bool) :
    List.replicate k false ++ false :: xs = List.replicate (k + 1) false ++ xs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append]
    exact congrArg (false :: ·) ih

private theorem replicate_reverse_false (k : Nat) :
    (List.replicate k false).reverse = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.reverse_cons, ih, replicate_false_append_cons, List.append_nil]
    exact List.replicate_succ

private theorem expClock_phase1 (x : List Bool) (k : Nat) (il : List TmCell)
    (hil : ∀ c ∈ il, c = none) :
    ∃ il', (∀ c ∈ il', c = none) ∧
      runMultiClocked expClockMach (2 * x.length + 1)
        { q := 0, io := ioReading il x [],
          work := fun _ => { q := (), head := none, left := (List.replicate k false).map some, right := [] } } =
      ({ q := 2, io := ioBefore il' [] [],
         work := fun _ => w0Active (List.replicate (k + x.length) false) [none] },
       2 * x.length + 1) := by
  induction x generalizing k il with
  | nil =>
    refine ⟨il, hil, ?_⟩
    have hstep : stepMulti expClockMach
        { q := 0, io := ioReading il [] [],
          work := fun _ => { q := (), head := none, left := (List.replicate k false).map some, right := [] } } =
        some { q := 2, io := ioBefore il [] [],
               work := fun _ => w0Active (List.replicate k false) [none] } := by
      dsimp only [stepMulti, expClockMach, ioReading, ioBefore]
      rw [applyTapeOp_work1, moveLeft_map_some]
      rfl
    exact runMultiClocked_step expClockMach 0 hstep rfl
  | cons b xs ih =>
    have hil1 : ∀ c ∈ (none :: il), c = none := allNone_cons_none rfl hil
    obtain ⟨il', hil', hih⟩ := ih (k + 1) (none :: il) hil1
    refine ⟨il', hil', ?_⟩
    have hs1 : stepMulti expClockMach
        { q := 0, io := ioReading il (b :: xs) [],
          work := fun _ => { q := (), head := none, left := (List.replicate k false).map some, right := [] } } =
        some { q := 1, io := { q := (), head := none, left := il, right := encodeRight xs ++ [] },
               work := fun _ =>
                 { q := (), head := some false, left := (List.replicate k false).map some, right := [] } } := by
      dsimp only [stepMulti, expClockMach, ioReading]
      rw [applyTapeOp_work1]
      rfl
    have hs2 : stepMulti expClockMach
        { q := 1, io := { q := (), head := none, left := il, right := encodeRight xs ++ [] },
          work := fun _ =>
            { q := (), head := some false, left := (List.replicate k false).map some, right := [] } } =
        some { q := 0, io := ioReading (none :: il) xs [],
               work := fun _ =>
                 { q := (), head := none, left := (List.replicate (k + 1) false).map some, right := [] } } := by
      dsimp only [stepMulti, expClockMach]
      rw [moveRight_ioBlank, applyTapeOp_work1, moveRight_map_some_end]
      rfl
    have h2 := runMultiClocked_step expClockMach (2 * xs.length + 1) hs2 hih
    have h1 := runMultiClocked_step expClockMach ((2 * xs.length + 1) + 1) hs1 h2
    have hsteps : 2 * (b :: xs).length + 1 = ((2 * xs.length + 1) + 1) + 1 := by
      simp only [List.length_cons]; omega
    rw [hsteps, h1, show k + 1 + xs.length = k + (b :: xs).length by simp only [List.length_cons]; omega]

private theorem moveLeft_someFalse_w0 (ys lo : List Bool) :
    applyTapeOp (some Stmt.moveLeft)
      { q := (), head := some false, left := ys.map some, right := lo.map some ++ [none] } =
    w0Active ys ((false :: lo).map some ++ [none]) := by
  cases ys <;> rfl

private theorem expClock_carry_trues (k : Nat) (rest lo : List Bool) (ioC : WorkTape) :
    runMultiClocked expClockMach (2 * k)
      { q := 2, io := ioC,
        work := fun _ => w0Active (List.replicate k true ++ rest) (lo.map some ++ [none]) } =
    ({ q := 2, io := ioC,
       work := fun _ => w0Active rest ((List.replicate k false ++ lo).map some ++ [none]) },
     2 * k) := by
  induction k generalizing lo with
  | zero => rfl
  | succ k' ih =>
    have hs1 : stepMulti expClockMach
        { q := 2, io := ioC,
          work := fun _ => w0Active (List.replicate (k' + 1) true ++ rest) (lo.map some ++ [none]) } =
        some { q := 3, io := ioC,
               work := fun _ =>
                 { q := (), head := some false, left := (List.replicate k' true ++ rest).map some,
                   right := lo.map some ++ [none] } } := by
      dsimp only [stepMulti, expClockMach, List.replicate_succ, List.cons_append, w0Active]
      rw [applyTapeOp_work1]
      rfl
    have hs2 : stepMulti expClockMach
        { q := 3, io := ioC,
          work := fun _ =>
            { q := (), head := some false, left := (List.replicate k' true ++ rest).map some,
              right := lo.map some ++ [none] } } =
        some { q := 2, io := ioC,
               work := fun _ => w0Active (List.replicate k' true ++ rest) ((false :: lo).map some ++ [none]) } := by
      dsimp only [stepMulti, expClockMach]
      rw [applyTapeOp_work1, moveLeft_someFalse_w0]
      rfl
    have h2 := runMultiClocked_step expClockMach (2 * k') hs2 (ih (false :: lo))
    have h1 := runMultiClocked_step expClockMach (2 * k' + 1) hs1 h2
    rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, h1, replicate_false_append_cons]

private theorem expClock_rewind (lo : List Bool) (cur : Bool) (hi : List Bool) (ioC : WorkTape) :
    runMultiClocked expClockMach (lo.length + 2)
      { q := 4, io := ioC,
        work := fun _ => w0Active (cur :: hi) (lo.map some ++ [none]) } =
    ({ q := 2, io := ioC,
       work := fun _ => w0Active (lo.reverse ++ cur :: hi) [none] },
     lo.length + 2) := by
  induction lo generalizing cur hi with
  | nil =>
    have hs1 : stepMulti expClockMach
        { q := 4, io := ioC,
          work := fun _ => w0Active (cur :: hi) (([] : List Bool).map some ++ [none]) } =
        some { q := 4, io := ioC,
               work := fun _ => { q := (), head := none, left := (cur :: hi).map some, right := [] } } := by
      dsimp only [stepMulti, expClockMach, List.map, List.nil_append, w0Active]
      rw [applyTapeOp_work1]
      rfl
    have hs2 : stepMulti expClockMach
        { q := 4, io := ioC,
          work := fun _ => { q := (), head := none, left := (cur :: hi).map some, right := [] } } =
        some { q := 2, io := ioC,
               work := fun _ => w0Active (cur :: hi) [none] } := by
      dsimp only [stepMulti, expClockMach]
      rw [applyTapeOp_work1, moveLeft_map_some]
      rfl
    exact runMultiClocked_step expClockMach 1 hs1
      (runMultiClocked_step expClockMach 0 hs2 rfl)
  | cons d ds ih =>
    have hs1 : stepMulti expClockMach
        { q := 4, io := ioC,
          work := fun _ => w0Active (cur :: hi) ((d :: ds).map some ++ [none]) } =
        some { q := 4, io := ioC,
               work := fun _ => w0Active (d :: cur :: hi) (ds.map some ++ [none]) } := by
      dsimp only [stepMulti, expClockMach, List.map_cons, List.cons_append, w0Active]
      rw [applyTapeOp_work1]
      rfl
    have hrec := ih d (cur :: hi)
    rw [show (d :: ds).length + 2 = (ds.length + 2) + 1 by simp only [List.length_cons]]
    rw [runMultiClocked_step expClockMach (ds.length + 2) hs1 hrec]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private def odomOnesSteps : Nat → Nat
  | 0 => 0
  | k + 1 => odomOnesSteps k + (3 * k + 3) + odomOnesSteps k

private theorem odomOnesSteps_pow_le (k : Nat) : 2 ^ k ≤ odomOnesSteps k + 1 := by
  induction k with
  | zero => simp [odomOnesSteps]
  | succ k ih =>
    dsimp only [odomOnesSteps]
    rw [Nat.pow_succ, Nat.mul_two]
    omega

private theorem expClock_sweep (k : Nat) (hi : List Bool) (ioC : WorkTape) :
    runMultiClocked expClockMach (odomOnesSteps k)
      { q := 2, io := ioC,
        work := fun _ => w0Active (List.replicate k false ++ hi) [none] } =
    ({ q := 2, io := ioC,
       work := fun _ => w0Active (List.replicate k true ++ hi) [none] },
     odomOnesSteps k) := by
  induction k generalizing hi with
  | zero => rfl
  | succ k' ih =>
    have h1 := ih (false :: hi)
    rw [replicate_false_append_cons] at h1
    have hcarry := expClock_carry_trues k' (false :: hi) [] ioC
    rw [List.append_nil] at hcarry
    dsimp only [List.map, List.nil_append] at hcarry
    have hflip : stepMulti expClockMach
        { q := 2, io := ioC,
          work := fun _ => w0Active (false :: hi) ((List.replicate k' false).map some ++ [none]) } =
        some { q := 4, io := ioC,
               work := fun _ => w0Active (true :: hi) ((List.replicate k' false).map some ++ [none]) } := by
      dsimp only [stepMulti, expClockMach, w0Active]
      rw [applyTapeOp_work1]
      rfl
    have hrew := expClock_rewind (List.replicate k' false) true hi ioC
    rw [replicate_reverse_false, List.length_replicate] at hrew
    have hflip_rew : runMultiClocked expClockMach (1 + (k' + 2))
        { q := 2, io := ioC,
          work := fun _ => w0Active (false :: hi) ((List.replicate k' false).map some ++ [none]) } =
        ({ q := 2, io := ioC,
           work := fun _ => w0Active (List.replicate k' false ++ true :: hi) [none] },
         1 + (k' + 2)) := by
      rw [Nat.add_comm 1 (k' + 2)]
      exact runMultiClocked_step expClockMach (k' + 2) hflip hrew
    have hmid := runMultiClocked_chain expClockMach (2 * k') (1 + (k' + 2)) _ _ hcarry
    rw [hflip_rew] at hmid
    dsimp only at hmid
    have h2 := ih (true :: hi)
    rw [replicate_true_append_cons] at h2
    have hc1 := runMultiClocked_chain expClockMach (odomOnesSteps k') (2 * k' + (1 + (k' + 2))) _ _ h1
    rw [hmid] at hc1
    dsimp only at hc1
    have hc2 := runMultiClocked_chain expClockMach (odomOnesSteps k' + (2 * k' + (1 + (k' + 2))))
      (odomOnesSteps k') _ _ hc1
    rw [h2] at hc2
    dsimp only at hc2
    have hs : odomOnesSteps (k' + 1) =
        odomOnesSteps k' + (2 * k' + (1 + (k' + 2))) + odomOnesSteps k' := by
      dsimp only [odomOnesSteps]; omega
    rw [hs, hc2]

private def expClockSteps (n : Nat) : Nat :=
  (2 * n + 1) + odomOnesSteps n + 2 * n

private theorem expClock_trace (x : List Bool) :
    ∃ cFinal,
      stepMulti expClockMach cFinal = none ∧
      runMultiClocked expClockMach (expClockSteps x.length) (initMultiCfg 1 0 x) =
        (cFinal, expClockSteps x.length) ∧
      CfgEq cFinal.io (initWorkTape []) := by
  have hinit : initMultiCfg 1 0 x =
      { q := 0, io := ioReading [] x [],
        work := fun _ => { q := (), head := none, left := ([] : List Bool).map some, right := [] } } := by
    dsimp only [initMultiCfg]
    rw [initWorkTape_eq_ioReading x]
    rfl
  obtain ⟨il', hil', hph1⟩ := expClock_phase1 x 0 [] allNone_nil_list
  dsimp only [List.replicate] at hph1
  rw [Nat.zero_add, ← hinit] at hph1
  have hsw := expClock_sweep x.length [] (ioBefore il' [] [])
  rw [List.append_nil, List.append_nil] at hsw
  have hcar := expClock_carry_trues x.length [] [] (ioBefore il' [] [])
  rw [List.append_nil, List.append_nil] at hcar
  dsimp only [List.map, List.nil_append] at hcar
  have hc1 := runMultiClocked_chain expClockMach (2 * x.length + 1) (odomOnesSteps x.length) _ _ hph1
  rw [hsw] at hc1
  dsimp only at hc1
  have hc2 := runMultiClocked_chain expClockMach ((2 * x.length + 1) + odomOnesSteps x.length) (2 * x.length) _ _ hc1
  rw [hcar] at hc2
  dsimp only at hc2
  have hhalt : stepMulti expClockMach
      { q := 2, io := ioBefore il' [] [],
        work := fun _ => w0Active [] ((List.replicate x.length false).map some ++ [none]) } = none := rfl
  refine ⟨_, hhalt, ?_, ⟨rfl, rfl, allNone_blankEq hil', ⟨0, 0, rfl⟩⟩⟩
  exact hc2

/-- Explicit non-polynomial-time `MultiTapeTM0` via a 1-work-tape binary odometer clock:
runs at least `2 ^ x.length` steps on every input `x` and outputs `[]`. -/
def expClockMultiTapeTM0 : MultiTapeTM0 where
  numWork := 1
  start := 0
  mach := expClockMach
  fuel x := expClockSteps x.length
  halted x := by
    obtain ⟨cFinal, hhalt, hrun, _⟩ := expClock_trace x
    rw [hrun]
    exact hhalt
  clean x := by
    obtain ⟨cFinal, _, hrun, hcfg⟩ := expClock_trace x
    dsimp only
    rw [hrun]
    dsimp only
    rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]
    exact hcfg

theorem expClockMultiTapeTM0_out (x : List Bool) :
    multiTapeTm0CostModel.out expClockMultiTapeTM0 x = [] := by
  obtain ⟨cFinal, _, hrun, hcfg⟩ := expClock_trace x
  change decodeCfg (runMultiClocked expClockMach (expClockSteps x.length) (initMultiCfg 1 0 x)).1.io = []
  rw [hrun]
  dsimp only
  rw [decodeCfg_congr hcfg, decodeCfg_initWorkTape]

theorem expClockMultiTapeTM0_steps_ge (x : List Bool) :
    2 ^ x.length ≤ multiTapeTm0CostModel.steps expClockMultiTapeTM0 x := by
  obtain ⟨cFinal, _, hrun, _⟩ := expClock_trace x
  change (runMultiClocked expClockMach (expClockSteps x.length) (initMultiCfg 1 0 x)).2 ≥ 2 ^ x.length
  rw [hrun]
  dsimp only [expClockSteps]
  have hpow := odomOnesSteps_pow_le x.length
  omega

theorem expClockMultiTapeTM0_not_polyProg :
    ¬ PolyProg multiTapeTm0CostModel expClockMultiTapeTM0 := by
  intro ⟨c, k, hc⟩
  apply two_pow_not_polyBounded
  refine ⟨c, k, fun n => ?_⟩
  have hlb := expClockMultiTapeTM0_steps_ge (List.replicate n false)
  have hub := hc (List.replicate n false)
  simp only [List.length_replicate] at hlb hub
  exact Nat.le_trans hlb hub

theorem multiTape_exists_not_polyProg :
    ∃ e : MultiTapeTM0, ¬ PolyProg multiTapeTm0CostModel e :=
  ⟨expClockMultiTapeTM0, expClockMultiTapeTM0_not_polyProg⟩

end MultiTapeExpClock

/-! ### Part 15: Dynamic State-Carrier Compaction (`HYP-B1`) -/

section ClosedSubcarrierCompaction

open WitnessedDifference.BehavioralQuotient

/-- A closed subcarrier preserves multi-context execution along the inclusion `incl`. -/
theorem closedSubcarrier_run_eq {Context State SubState : Type}
    (action : Context → State → State) (subAction : Context → SubState → SubState)
    (incl : SubState → State)
    (h_closed : ∀ c u, action c (incl u) = incl (subAction c u))
    (w : List Context) (u : SubState) :
    run action w (incl u) = incl (run subAction w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [WitnessedDifference.BehavioralQuotient.run]
    rw [h_closed c u, ih (subAction c u)]

/-- Exact behavioral-equivalence invariance under closed subcarrier compaction. -/
theorem closedSubcarrier_shrink_behavioralEq_iff {Context State SubState Obs : Type}
    (action : Context → State → State) (observe : State → Obs)
    (subAction : Context → SubState → SubState) (subObs : SubState → Obs)
    (incl : SubState → State)
    (h_closed : ∀ c u, action c (incl u) = incl (subAction c u))
    (h_obs : ∀ u, observe (incl u) = subObs u)
    (u v : SubState) :
    BehavioralEq action observe (incl u) (incl v) ↔ BehavioralEq subAction subObs u v := by
  constructor
  · intro h w
    have hw := h w
    rw [closedSubcarrier_run_eq action subAction incl h_closed w u,
      closedSubcarrier_run_eq action subAction incl h_closed w v, h_obs, h_obs] at hw
    exact hw
  · intro h w
    rw [closedSubcarrier_run_eq action subAction incl h_closed w u,
      closedSubcarrier_run_eq action subAction incl h_closed w v, h_obs, h_obs]
    exact h w

/-- Restricted transition action on a closed finite prefix `Fin n ⊆ Fin (n + m)`. -/
def shrinkFinPrefixAction {Context : Type} {n m : Nat}
    (action : Context → Fin (n + m) → Fin (n + m))
    (h_closed : ∀ c (i : Fin n),
      (action c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩).val < n)
    (c : Context) (i : Fin n) : Fin n :=
  ⟨(action c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩).val, h_closed c i⟩

/-- Restricted immediate observation on a finite prefix `Fin n ⊆ Fin (n + m)`. -/
def shrinkFinPrefixObserve {Obs : Type} {n m : Nat}
    (observe : Fin (n + m) → Obs) (i : Fin n) : Obs :=
  observe ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩

/-- Exact preservation of behavioral equivalence when compacting a closed `Fin n ⊆ Fin (n + m)` carrier. -/
theorem finPrefixShrink_behavioralEq_iff {Context Obs : Type} {n m : Nat}
    (action : Context → Fin (n + m) → Fin (n + m)) (observe : Fin (n + m) → Obs)
    (h_closed : ∀ c (i : Fin n),
      (action c ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩).val < n)
    (i j : Fin n) :
    BehavioralEq action observe
      ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n m)⟩
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n m)⟩ ↔
      BehavioralEq (shrinkFinPrefixAction action h_closed) (shrinkFinPrefixObserve observe) i j :=
  closedSubcarrier_shrink_behavioralEq_iff action observe
    (shrinkFinPrefixAction action h_closed) (shrinkFinPrefixObserve observe)
    (fun k : Fin n => ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right n m)⟩)
    (fun _ _ => Fin.ext rfl) (fun _ => rfl) i j

private def nonClosedAct : Unit → Fin 3 → Fin 3
  | _, ⟨0, _⟩ => ⟨2, by decide⟩
  | _, ⟨1, _⟩ => ⟨1, by decide⟩
  | _, ⟨_, _⟩ => ⟨2, by decide⟩

private def nonClosedObs : Fin 3 → Bool
  | ⟨2, _⟩ => true
  | _ => false

private def clampedSubAct : Unit → Fin 2 → Fin 2
  | _, ⟨0, _⟩ => ⟨1, by decide⟩
  | _, ⟨_, _⟩ => ⟨1, by decide⟩

private def clampedSubObs : Fin 2 → Bool
  | _ => false

/-- Concrete counterexample showing non-closed prefix compaction fails behavioral invariance:
state `0` steps into the dropped tail `2` (observation `true`), so states `0` and `1` are
inequivalent on `Fin 3` yet indistinguishable once truncated to `Fin 2`. -/
theorem nonClosedShrink_breaks_behavioralEq :
    ¬ BehavioralEq nonClosedAct nonClosedObs ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      BehavioralEq clampedSubAct clampedSubObs ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  constructor
  · intro h
    have h1 := h [()]
    dsimp only [WitnessedDifference.BehavioralQuotient.run] at h1
    exact Bool.noConfusion h1
  · intro w
    induction w with
    | nil => rfl
    | cons _ ws _ =>
      cases ws <;> rfl

end ClosedSubcarrierCompaction



/-!
## Part 16. Transcript-Computed Closure Evaluator (OWE-18) and Promised Probe Bounds (OWE-19)

1. `OWE-18` (`PROBE-ACQUISITION-TRANSCRIPT-EVALUATOR-CONVERSE`):
   Constructs `freeActor : Tr → (Nat → Nat)` and `closureEval : Tr → Eval` solely from the
   transcript `T` (zero choice axioms) and establishes `fixes_implies_closureEval_acquires`
   (`Fixes n T → ∀ p, Consistent T p → Sharp n (closureEval T) p`), the exact characterization
   `fixes_iff_closureEval_acquires`, and the transitive-chain fixture
   `sameT_not_sharp_on_transitive_chain`.

2. `OWE-19` (`PROBE-ACQUISITION-AT-MOST-N-CLASSES-COUNT` constructive upper bound & `N = 2` cost):
   Constructs an adaptive protocol `promisedProto n N : Proto` and transcript-only evaluator
   `promisedEval n N : Tr → Eval`, establishing `promisedProto_acquires_atMostN` for every
   `1 ≤ N ≤ n` within budget `promisedCount n N = N*(N-1)/2 + (n-N)*(N-1)` via pigeonhole on
   class representatives. Also establishes exact worst-case cost `atMostTwo_acquisition_cost_exact`
   (`promisedCount n 2 = n - 1`) for all `2 ≤ n` (task: sharp equivalence verdict on `0..n-1`;
   comparison class: all adaptive protocols paired with all transcript-only evaluators against
   actors with `AtMostClasses n 2 p`; cost measure: step budget `k` in `runP pol p k`).
-/

section ProbeAcquisitionConverseAndPromisedBounds

open WitnessedDifference
open WitnessedDifference.ProbeAcquisition

/-- Collapse the equivalence class of `u` under `f` onto `f v`. -/
def mergeClasses (f : Nat → Nat) (u v : Nat) : Nat → Nat :=
  fun z => if f z = f u then f v else f z

theorem mergeClasses_congr (f : Nat → Nat) (u v a b : Nat) (h : f a = f b) :
    mergeClasses f u v a = mergeClasses f u v b := by
  unfold mergeClasses
  rw [h]

theorem mergeClasses_eq (f : Nat → Nat) (u v : Nat) :
    mergeClasses f u v u = mergeClasses f u v v := by
  unfold mergeClasses
  rw [if_pos rfl]
  cases Decidable.em (f v = f u) with
  | inl hv => rw [if_pos hv]
  | inr hv => rw [if_neg hv]

/-- Canonical partition representative induced by the positive (`true`) entries of `T`. -/
def freeActor : Tr → (Nat → Nat)
  | [] => fun z => z
  | e :: T =>
    match e.2.2 with
    | true => mergeClasses (freeActor T) e.1 e.2.1
    | false => freeActor T

/-- Transcript-computed equivalence-closure evaluator rule (`R : Tr → Eval`). -/
def closureEval (T : Tr) : Eval :=
  fun x y => decide (freeActor T x = freeActor T y)

theorem freeActor_sound (T : Tr) (p : Nat → Nat) (hp : Consistent T p) :
    ∀ x y, freeActor T x = freeActor T y → p x = p y := by
  induction T with
  | nil =>
    intro x y h
    exact congrArg p h
  | cons e T ih =>
    have hpT : Consistent T p := fun e' hm => hp e' (List.mem_cons_of_mem e hm)
    intro x y h
    unfold freeActor at h
    cases hb : e.2.2 with
    | false =>
      rw [hb] at h
      exact ih hpT x y h
    | true =>
      rw [hb] at h
      have he : p e.1 = p e.2.1 :=
        of_decide_eq_true ((hp e List.mem_cons_self).trans hb)
      dsimp only [mergeClasses] at h
      cases Decidable.em (freeActor T x = freeActor T e.1) with
      | inl hx =>
        cases Decidable.em (freeActor T y = freeActor T e.1) with
        | inl hy =>
          exact (ih hpT x e.1 hx).trans (ih hpT y e.1 hy).symm
        | inr hy =>
          rw [if_pos hx, if_neg hy] at h
          exact (ih hpT x e.1 hx).trans (he.trans (ih hpT e.2.1 y h))
      | inr hx =>
        cases Decidable.em (freeActor T y = freeActor T e.1) with
        | inl hy =>
          rw [if_neg hx, if_pos hy] at h
          exact (ih hpT x e.2.1 h).trans (he.symm.trans (ih hpT y e.1 hy).symm)
        | inr hy =>
          rw [if_neg hx, if_neg hy] at h
          exact ih hpT x y h

theorem freeActor_true_entry (T : Tr) (e : Nat × Nat × Bool)
    (hm : e ∈ T) (ht : e.2.2 = true) :
    freeActor T e.1 = freeActor T e.2.1 := by
  induction T with
  | nil => cases hm
  | cons a T ih =>
    rcases List.mem_cons.mp hm with rfl | hm'
    · unfold freeActor
      rw [ht]
      exact mergeClasses_eq (freeActor T) e.1 e.2.1
    · have ih' := ih hm'
      unfold freeActor
      cases ha : a.2.2 with
      | false => exact ih'
      | true => exact mergeClasses_congr (freeActor T) a.1 a.2.1 e.1 e.2.1 ih'

theorem freeActor_consistent_of_consistent {T : Tr} {p0 : Nat → Nat}
    (hp0 : Consistent T p0) : Consistent T (freeActor T) := by
  intro e hm
  cases he : e.2.2 with
  | true =>
    exact decide_eq_true (freeActor_true_entry T e hm he)
  | false =>
    apply decide_eq_false
    intro hfa
    have hpe : p0 e.1 = p0 e.2.1 := freeActor_sound T p0 hp0 e.1 e.2.1 hfa
    have hfalse : decide (p0 e.1 = p0 e.2.1) = false := (hp0 e hm).trans he
    rw [decide_eq_true hpe] at hfalse
    cases hfalse

/-- **OWE-18 (`PROBE-ACQUISITION-TRANSCRIPT-EVALUATOR-CONVERSE`) discharge.**
`closureEval` is computed solely from `T` without choosing an actor, and whenever
`Fixes n T` holds it is sharp for every consistent actor `p`. -/
theorem fixes_implies_closureEval_acquires (n : Nat) (T : Tr) (hFix : Fixes n T) :
    ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p := by
  intro p hp x hxn y hyn
  have hFree : Consistent T (freeActor T) := freeActor_consistent_of_consistent hp
  have hEq : p x = p y ↔ freeActor T x = freeActor T y :=
    hFix p (freeActor T) hp hFree x hxn y hyn
  exact ⟨fun h => hEq.mpr (of_decide_eq_true h), fun h => decide_eq_true (hEq.mp h)⟩

/-- Exact characterization combining `ProbeAcquisition.acquires_implies_fixes` with
`fixes_implies_closureEval_acquires`. -/
theorem fixes_iff_closureEval_acquires (n : Nat) (T : Tr) :
    Fixes n T ↔ ∀ p : Nat → Nat, Consistent T p → Sharp n (closureEval T) p :=
  ⟨fixes_implies_closureEval_acquires n T,
   fun h => acquires_implies_fixes n T (closureEval T) h⟩

/-- Concrete transitive chain `[(0, 1, true), (1, 2, true)]`. -/
def chainTr012 : Tr := [(0, 1, true), (1, 2, true)]

theorem chainTr012_fixes : Fixes 3 chainTr012 := by
  intro p p' hp hp' x hxn y hyn
  have hp01 : p 0 = p 1 :=
    of_decide_eq_true (hp (0, 1, true) (by simp [chainTr012]))
  have hp12 : p 1 = p 2 :=
    of_decide_eq_true (hp (1, 2, true) (by simp [chainTr012]))
  have hp'01 : p' 0 = p' 1 :=
    of_decide_eq_true (hp' (0, 1, true) (by simp [chainTr012]))
  have hp'12 : p' 1 = p' 2 :=
    of_decide_eq_true (hp' (1, 2, true) (by simp [chainTr012]))
  have hpAll : ∀ z, z < 3 → p z = p 0 := by
    intro z hz
    match z with
    | 0 => rfl
    | 1 => exact hp01.symm
    | 2 => exact hp12.symm.trans hp01.symm
    | _ + 3 => omega
  have hp'All : ∀ z, z < 3 → p' z = p' 0 := by
    intro z hz
    match z with
    | 0 => rfl
    | 1 => exact hp'01.symm
    | 2 => exact hp'12.symm.trans hp'01.symm
    | _ + 3 => omega
  exact ⟨fun _ => (hp'All x hxn).trans (hp'All y hyn).symm,
         fun _ => (hpAll x hxn).trans (hpAll y hyn).symm⟩

/-- Separation fixture: `chainTr012` fixes the 3-point partition, `closureEval` is sharp,
and non-transitive `sameT` fails on `(0, 2)`. -/
theorem sameT_not_sharp_on_transitive_chain :
    Fixes 3 chainTr012 ∧
    Sharp 3 (closureEval chainTr012) (fun _ => 0) ∧
    ¬ Sharp 3 (sameT chainTr012) (fun _ => 0) :=
  ⟨chainTr012_fixes, by decide, by decide⟩

/-! ### Part 16B. Promised Class Count Upper Bound (`1 ≤ N ≤ n`) and Exact `N = 2` Cost -/

/-- The promise that `p` induces at most `N` equivalence classes on `0..n-1`. -/
def AtMostClasses (n N : Nat) (p : Nat → Nat) : Prop :=
  FamilyKnowledge.information (List.range n) [p] ≤ N

/-- Look up the first recorded answer for unordered pair `{x, y}` in `T`. -/
def findAns (T : Tr) (x y : Nat) : Option Bool :=
  (T.find? (fun e => isPair e x y)).map (fun e => e.2.2)

private theorem decide_eq_comm_bool (a b : Nat) :
    decide (a = b) = decide (b = a) := by
  cases Nat.decEq a b with
  | isTrue h => subst h; simp
  | isFalse h =>
    have h' : b ≠ a := fun e => h e.symm
    simp [h, h']

theorem findAns_consistent {T : Tr} {p : Nat → Nat} (hp : Consistent T p)
    {x y : Nat} {b : Bool} (hf : findAns T x y = some b) :
    decide (p x = p y) = b := by
  unfold findAns at hf
  cases hfind : T.find? (fun e => isPair e x y) with
  | none => rw [hfind] at hf; simp at hf
  | some e =>
    rw [hfind] at hf
    simp only [Option.map_some, Option.some.injEq] at hf
    have hmem : e ∈ T := List.mem_of_find?_eq_some hfind
    have hp' := (isPair_iff e x y).mp (List.find?_some (p := fun e => isPair e x y) hfind)
    have hc := hp e hmem
    rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hc, hf]
    · rw [decide_eq_comm_bool (p x) (p y), ← h1, ← h2, hc, hf]

theorem findAns_append_left (T : Tr) (e0 : Nat × Nat × Bool) (x y : Nat) {b : Bool}
    (hf : findAns T x y = some b) : findAns (T ++ [e0]) x y = some b := by
  unfold findAns at hf ⊢
  cases hfind : T.find? (fun e => isPair e x y) with
  | none => rw [hfind] at hf; simp at hf
  | some e =>
    rw [hfind] at hf
    rw [List.find?_append, hfind]
    exact hf

theorem findAns_append_self (T : Tr) (x y : Nat) (b : Bool) :
    findAns T x y = none → findAns (T ++ [(x, y, b)]) x y = some b := by
  intro hnone
  unfold findAns at hnone ⊢
  cases hfind : T.find? (fun e => isPair e x y) with
  | some e => rw [hfind] at hnone; simp at hnone
  | none =>
    have hp : isPair (x, y, b) x y = true := (isPair_iff (x, y, b) x y).mpr (Or.inl ⟨rfl, rfl⟩)
    rw [List.find?_append, hfind]
    simp [hp]

/-- Scan candidate representatives `rs` against `T` for a match with datum `x`. -/
def scanReps (T : Tr) (x : Nat) : List Nat → Option (Nat × Nat) × Option Nat
  | [] => (none, none)
  | r :: rs =>
    match findAns T x r with
    | none => (some (x, r), none)
    | some true => (none, some r)
    | some false => scanReps T x rs

theorem scanReps_append_resolved (T : Tr) (e0 : Nat × Nat × Bool) (x : Nat) (rs : List Nat)
    (h : (scanReps T x rs).1 = none) :
    scanReps (T ++ [e0]) x rs = scanReps T x rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    unfold scanReps at h ⊢
    cases hf : findAns T x r with
    | none => rw [hf] at h; cases h
    | some b =>
      rw [hf] at h
      rw [findAns_append_left T e0 x r hf]
      cases b with
      | true => rfl
      | false => exact ih h

theorem scanReps_some_spec (T : Tr) (x : Nat) (rs : List Nat) {pr : Nat × Nat}
    (h : (scanReps T x rs).1 = some pr) :
    pr.1 = x ∧ pr.2 ∈ rs ∧ findAns T x pr.2 = none := by
  induction rs with
  | nil => unfold scanReps at h; cases h
  | cons r rs ih =>
    unfold scanReps at h
    cases hf : findAns T x r with
    | none =>
      rw [hf] at h
      have hpr := Option.some.inj h
      subst hpr
      exact ⟨rfl, List.mem_cons_self, hf⟩
    | some b =>
      rw [hf] at h
      cases b with
      | true => cases h
      | false =>
        obtain ⟨h1, h2, h3⟩ := ih h
        exact ⟨h1, List.mem_cons_of_mem r h2, h3⟩

theorem scanReps_none_some_spec (T : Tr) (x : Nat) (rs : List Nat) {r : Nat}
    (h : scanReps T x rs = (none, some r)) :
    r ∈ rs ∧ findAns T x r = some true := by
  induction rs with
  | nil => unfold scanReps at h; cases h
  | cons a rs ih =>
    unfold scanReps at h
    cases hf : findAns T x a with
    | none => rw [hf] at h; cases h
    | some b =>
      rw [hf] at h
      cases b with
      | true =>
        have hr : a = r := Option.some.inj (Prod.mk.inj h).2
        subst hr
        exact ⟨List.mem_cons_self, hf⟩
      | false =>
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨List.mem_cons_of_mem a h1, h2⟩

theorem scanReps_none_none_spec (T : Tr) (x : Nat) (rs : List Nat)
    (h : scanReps T x rs = (none, none)) :
    ∀ r, r ∈ rs → findAns T x r = some false := by
  induction rs with
  | nil => intro r hr; cases hr
  | cons a rs ih =>
    intro r hr
    unfold scanReps at h
    cases hf : findAns T x a with
    | none => rw [hf] at h; cases h
    | some b =>
      rw [hf] at h
      cases b with
      | true => cases h
      | false =>
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hf
        · exact ih h r hr'

/-- Number of candidate representatives `r ∈ rs` for which `{x, r}` is unasked in `T`. -/
def unaskedCount (T : Tr) (x : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => (if (findAns T x r).isNone then 1 else 0) + unaskedCount T x rs

theorem unaskedCount_le_length (T : Tr) (x : Nat) (rs : List Nat) :
    unaskedCount T x rs ≤ rs.length := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    unfold unaskedCount
    rw [List.length_cons]
    cases (findAns T x r).isNone <;> simp <;> omega

private theorem unaskedCount_append_mono (T : Tr) (e0 : Nat × Nat × Bool) (x : Nat) (rs : List Nat) :
    unaskedCount (T ++ [e0]) x rs ≤ unaskedCount T x rs := by
  induction rs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    unfold unaskedCount
    cases hf : findAns T x r with
    | none =>
      simp only [Option.isNone_none, ↓reduceIte]
      cases (findAns (T ++ [e0]) x r).isNone <;> simp <;> omega
    | some b =>
      rw [findAns_append_left T e0 x r hf]
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih

theorem unaskedCount_append_step (T : Tr) (x r0 : Nat) (b : Bool) (rs : List Nat)
    (hmem : r0 ∈ rs) (hnone : findAns T x r0 = none) :
    unaskedCount (T ++ [(x, r0, b)]) x rs + 1 ≤ unaskedCount T x rs := by
  induction rs with
  | nil => cases hmem
  | cons r rs ih =>
    unfold unaskedCount
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hnone, findAns_append_self T x r0 b hnone]
      have htail := unaskedCount_append_mono T (x, r0, b) x rs
      simp only [Option.isNone_some, Option.isNone_none, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ih' := ih hmem'
      cases hf : findAns T x r with
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        cases (findAns (T ++ [(x, r0, b)]) x r).isNone <;> simp <;> omega
      | some c =>
        rw [findAns_append_left T (x, r0, b) x r hf]
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        omega

/-- Advance the transcript-driven classifier state from datum `0..m-1` to `0..m`. -/
def stepStage (N : Nat) (T : Tr) (m : Nat)
    (st : Option (Nat × Nat) × List Nat × (Nat → Nat)) :
    Option (Nat × Nat) × List Nat × (Nat → Nat) :=
  match st.1 with
  | some pr => (some pr, st.2.1, st.2.2)
  | none =>
    let reps := st.2.1
    let cls := st.2.2
    let cands := if reps.length < N then reps else reps.take (N - 1)
    match scanReps T m cands with
    | (some pr, _) => (some pr, reps, cls)
    | (none, some r) => (none, reps, fun z => if z = m then r else cls z)
    | (none, none) =>
      if reps.length < N then
        (none, reps ++ [m], fun z => if z = m then m else cls z)
      else
        let lastRep := (reps.drop (N - 1)).headD 0
        (none, reps, fun z => if z = m then lastRep else cls z)

/-- Classifier state after processing data `0..m-1` against transcript `T`. -/
def trState (N : Nat) (T : Tr) : Nat → Option (Nat × Nat) × List Nat × (Nat → Nat)
  | 0 => (none, [], fun z => z)
  | m + 1 => stepStage N T m (trState N T m)

/-- Adaptive protocol under the promise of at most `N` classes on `0..n-1`. -/
def promisedProto (n N : Nat) : Proto :=
  fun T => (trState N T n).1

/-- Transcript-only evaluator rule paired with `promisedProto`. -/
def promisedEval (n N : Nat) (T : Tr) : Eval :=
  let cls := (trState N T n).2.2
  fun x y => decide (cls x = cls y)

/-- Per-stage upper bound on probes: `∑_{i<m} min i (N - 1)`. -/
def stageBudget (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => stageBudget N m + min m (N - 1)

theorem trState_some_mono (N : Nat) (T : Tr) {pr : Nat × Nat} :
    ∀ {m k : Nat}, m ≤ k → (trState N T m).1 = some pr → (trState N T k).1 = some pr := by
  intro m k hmk hm
  induction k with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    exact hm
  | succ k ih =>
    cases Nat.eq_or_lt_of_le hmk with
    | inl heq => rw [← heq]; exact hm
    | inr hlt =>
      have hk : (trState N T k).1 = some pr := ih (Nat.lt_succ_iff.mp hlt)
      unfold trState stepStage
      rw [hk]

theorem trState_append_resolved (N : Nat) (T : Tr) (e0 : Nat × Nat × Bool) :
    ∀ m : Nat, (trState N T m).1 = none → trState N (T ++ [e0]) m = trState N T m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm1
    have hprev : (trState N T m).1 = none := by
      cases hp : (trState N T m).1 with
      | none => rfl
      | some pr =>
        have hstep : (trState N T (m + 1)).1 = some pr := by
          unfold trState stepStage
          rw [hp]
        rw [hm1] at hstep
        cases hstep
    rw [trState, trState, ih hprev]
    unfold trState at hm1
    unfold stepStage at hm1 ⊢
    rw [hprev] at hm1 ⊢
    dsimp only at hm1 ⊢
    let reps := (trState N T m).2.1
    let cands := if reps.length < N then reps else reps.take (N - 1)
    have hscanNone : (scanReps T m cands).1 = none := by
      cases hs1 : (scanReps T m cands).1 with
      | none => rfl
      | some pr =>
        have heq : scanReps T m cands = (some pr, (scanReps T m cands).2) := by
          cases hs : scanReps T m cands
          rw [hs] at hs1
          dsimp only at hs1
          subst hs1
          rfl
        change (match scanReps T m cands with
          | (some pr, _) => (some pr, reps, (trState N T m).2.2)
          | (none, some r) => (none, reps, fun z => if z = m then r else (trState N T m).2.2 z)
          | (none, none) => _).1 = none at hm1
        rw [heq] at hm1
        cases hm1
    rw [scanReps_append_resolved T e0 m cands hscanNone]

theorem trState_reps_length_le (N : Nat) (T : Tr) :
    ∀ m : Nat, (trState N T m).2.1.length ≤ m ∧ (trState N T m).2.1.length ≤ N := by
  intro m
  induction m with
  | zero => exact ⟨Nat.le_refl 0, Nat.zero_le N⟩
  | succ m ih =>
    unfold trState stepStage
    cases hp : (trState N T m).1 with
    | some pr =>
      dsimp only
      exact ⟨Nat.le_trans ih.1 (Nat.le_succ m), ih.2⟩
    | none =>
      dsimp only
      let reps := (trState N T m).2.1
      let cands := if reps.length < N then reps else reps.take (N - 1)
      cases hsc : scanReps T m cands with
      | mk o1 o2 =>
        cases o1 with
        | some pr =>
          dsimp only
          exact ⟨Nat.le_trans ih.1 (Nat.le_succ m), ih.2⟩
        | none =>
          cases o2 with
          | some r =>
            dsimp only
            exact ⟨Nat.le_trans ih.1 (Nat.le_succ m), ih.2⟩
          | none =>
            dsimp only
            cases Decidable.em (reps.length < N) with
            | inl hlt =>
              rw [if_pos hlt]
              dsimp only
              rw [List.length_append, List.length_singleton]
              exact ⟨Nat.succ_le_succ ih.1, hlt⟩
            | inr hge =>
              rw [if_neg hge]
              dsimp only
              exact ⟨Nat.le_trans ih.1 (Nat.le_succ m), ih.2⟩

private theorem trState_cands_length_le (N : Nat) (hN1 : 1 ≤ N) (T : Tr) (m : Nat) :
    (let reps := (trState N T m).2.1
     if reps.length < N then reps else reps.take (N - 1)).length ≤ min m (N - 1) := by
  have ⟨hlm, hlN⟩ := trState_reps_length_le N T m
  cases Decidable.em ((trState N T m).2.1.length < N) with
  | inl hlt =>
    rw [if_pos hlt]
    omega
  | inr hge =>
    rw [if_neg hge, List.length_take]
    omega

private theorem trState_runP_none_preserved (n N : Nat) (p : Nat → Nat) (j : Nat) :
    ∀ k t : Nat, (trState N (runP (promisedProto n N) p k) j).1 = none →
      (trState N (runP (promisedProto n N) p (k + t)) j).1 = none := by
  intro k t hk
  induction t with
  | zero => exact hk
  | succ t ih =>
    rw [← Nat.add_assoc]
    cases hpol : promisedProto n N (runP (promisedProto n N) p (k + t)) with
    | none =>
      rw [run_succ_none hpol]
      exact ih
    | some pr =>
      rw [run_succ_some hpol, trState_append_resolved N _ _ j ih]
      exact ih

private theorem resolve_stage_within (n N : Nat) {m : Nat} (hNn : m < n) (p : Nat → Nat) :
    ∀ d k : Nat,
      (trState N (runP (promisedProto n N) p k) m).1 = none →
      unaskedCount (runP (promisedProto n N) p k) m
        (let reps := (trState N (runP (promisedProto n N) p k) m).2.1
         if reps.length < N then reps else reps.take (N - 1)) ≤ d →
      (trState N (runP (promisedProto n N) p (k + d)) (m + 1)).1 = none := by
  intro d
  induction d with
  | zero =>
    intro k hm hun
    rw [Nat.add_zero]
    unfold trState stepStage
    rw [hm]
    dsimp only
    let reps := (trState N (runP (promisedProto n N) p k) m).2.1
    let cands := if reps.length < N then reps else reps.take (N - 1)
    cases hsc1 : (scanReps (runP (promisedProto n N) p k) m cands).1 with
    | some pr =>
      obtain ⟨_, hmem, hnone⟩ := scanReps_some_spec (runP (promisedProto n N) p k) m cands hsc1
      change unaskedCount (runP (promisedProto n N) p k) m cands ≤ 0 at hun
      have hc := unaskedCount_append_step (runP (promisedProto n N) p k) m pr.2 true cands hmem hnone
      omega
    | none =>
      cases hsc : scanReps (runP (promisedProto n N) p k) m cands with
      | mk o1 o2 =>
        rw [hsc] at hsc1
        dsimp only at hsc1
        subst hsc1
        cases o2 with
        | some r => rfl
        | none =>
          dsimp only
          cases Decidable.em (reps.length < N) with
          | inl hlt => rw [if_pos hlt]
          | inr hge => rw [if_neg hge]
  | succ d ih =>
    intro k hm hun
    cases hm1 : (trState N (runP (promisedProto n N) p k) (m + 1)).1 with
    | none =>
      exact trState_runP_none_preserved n N p (m + 1) k (d + 1) hm1
    | some pr =>
      have hsc1 : (scanReps (runP (promisedProto n N) p k) m
          (let reps := (trState N (runP (promisedProto n N) p k) m).2.1
           if reps.length < N then reps else reps.take (N - 1))).1 = some pr := by
        unfold trState stepStage at hm1
        rw [hm] at hm1
        dsimp only at hm1
        let reps := (trState N (runP (promisedProto n N) p k) m).2.1
        let cands := if reps.length < N then reps else reps.take (N - 1)
        cases hsc : scanReps (runP (promisedProto n N) p k) m cands with
        | mk o1 o2 =>
          rw [hsc] at hm1
          cases o1 with
          | some q =>
            dsimp only at hm1
            have hq : q = pr := Option.some.inj hm1
            subst hq
            rfl
          | none =>
            cases o2 <;> simp at hm1
            split at hm1 <;> cases hm1
      obtain ⟨hpr1, hmem, hnone⟩ := scanReps_some_spec _ m _ hsc1
      have hproto : promisedProto n N (runP (promisedProto n N) p k) = some pr :=
        trState_some_mono N _ hNn hm1
      have hnext : runP (promisedProto n N) p (k + 1) =
          runP (promisedProto n N) p k ++ [answer p pr] :=
        run_succ_some hproto
      have hmNext : trState N (runP (promisedProto n N) p (k + 1)) m =
          trState N (runP (promisedProto n N) p k) m := by
        rw [hnext]
        exact trState_append_resolved N _ _ m hm
      have hmNextNone : (trState N (runP (promisedProto n N) p (k + 1)) m).1 = none := by
        rw [hmNext]; exact hm
      have hunNext : unaskedCount (runP (promisedProto n N) p (k + 1)) m
          (let reps := (trState N (runP (promisedProto n N) p (k + 1)) m).2.1
           if reps.length < N then reps else reps.take (N - 1)) ≤ d := by
        rw [hmNext, hnext]
        have hstep := unaskedCount_append_step (runP (promisedProto n N) p k) m pr.2
          (decide (p pr.1 = p pr.2))
          (let reps := (trState N (runP (promisedProto n N) p k) m).2.1
           if reps.length < N then reps else reps.take (N - 1))
          hmem hnone
        have heq : answer p pr = (m, pr.2, decide (p pr.1 = p pr.2)) := by
          unfold answer
          rw [hpr1]
        rw [← heq] at hstep
        omega
      have hfin := ih (k + 1) hmNextNone hunNext
      rw [Nat.add_right_comm] at hfin
      exact hfin

theorem runP_promisedProto_resolved (n N : Nat) (hN1 : 1 ≤ N) (p : Nat → Nat) :
    ∀ m : Nat, m ≤ n →
      (trState N (runP (promisedProto n N) p (stageBudget N m)) m).1 = none := by
  intro m hmn
  induction m with
  | zero => rfl
  | succ m ih =>
    have hm1 : (trState N (runP (promisedProto n N) p (stageBudget N m)) m).1 = none :=
      ih (Nat.le_of_lt hmn)
    have hun : unaskedCount (runP (promisedProto n N) p (stageBudget N m)) m
        (let reps := (trState N (runP (promisedProto n N) p (stageBudget N m)) m).2.1
         if reps.length < N then reps else reps.take (N - 1)) ≤ min m (N - 1) :=
      Nat.le_trans (unaskedCount_le_length _ m _) (trState_cands_length_le N hN1 _ m)
    exact resolve_stage_within n N hmn p (min m (N - 1)) (stageBudget N m) hm1 hun

private theorem two_mul_stageBudget_le (N : Nat) (hN1 : 1 ≤ N) :
    ∀ k : Nat, k ≤ N → 2 * stageBudget N k = k * (k - 1) := by
  intro k hkN
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih (Nat.le_of_lt hkN)
    have hmin : min k (N - 1) = k := by omega
    unfold stageBudget
    rw [hmin]
    cases k with
    | zero => simp at ih' ⊢; omega
    | succ j =>
      have hsq : (j + 1 + 1) * (j + 1 + 1 - 1) = (j + 1) * (j + 1 - 1) + 2 * (j + 1) := by
        simp only [Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_succ]
        omega
      omega

theorem stageBudget_eq_promisedCount (N : Nat) (hN1 : 1 ≤ N) :
    ∀ n : Nat, N ≤ n → stageBudget N n = promisedCount n N := by
  intro n hNn
  induction n with
  | zero => omega
  | succ n ih =>
    cases Nat.eq_or_lt_of_le hNn with
    | inl hEq =>
      rw [← hEq]
      have h2 := two_mul_stageBudget_le N hN1 N (Nat.le_refl N)
      unfold promisedCount
      rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      omega
    | inr hlt =>
      have hNn' : N ≤ n := Nat.lt_succ_iff.mp hlt
      have ih' := ih hNn'
      have hmin : min n (N - 1) = N - 1 := by omega
      unfold stageBudget
      rw [hmin, ih']
      unfold promisedCount
      have hsub : n + 1 - N = (n - N) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

private theorem nodup_map_inj_mem {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b := by
  intro l
  induction l with
  | nil => intro _ _ _ ha; cases ha
  | cons x xs ih =>
    intro hnd a b ha hb hfab
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', hfab.symm⟩ hnd.1
    · exact absurd ⟨a, ha', hfab⟩ hnd.1
    · exact ih hnd.2 ha' hb' hfab

private theorem drop_headD_mem_of_length_eq {α : Type} [Inhabited α] :
    ∀ (l : List α) (k : Nat), k < l.length → l.length = k + 1 →
      (l.drop k).headD default ∈ l ∧ l = l.take k ++ [(l.drop k).headD default] := by
  intro l k hlt hlen
  have hlenDrop : (l.drop k).length = 1 := by rw [List.length_drop, hlen]; omega
  cases hd : l.drop k with
  | nil => rw [hd] at hlenDrop; cases hlenDrop
  | cons a t =>
    rw [hd, List.length_cons] at hlenDrop
    have ht : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht
    have hsplit : l = l.take k ++ [a] := by
      have := List.take_append_drop k l
      rw [hd] at this
      exact this.symm
    have hmem : a ∈ l := by
      rw [hsplit]
      exact List.mem_append_right _ List.mem_cons_self
    exact ⟨hmem, hsplit⟩

/-- Inductive invariant for `trState N T m` when resolved through `m` under `AtMostClasses n N p`. -/
def ValidStage (N : Nat) (p : Nat → Nat) (m : Nat)
    (st : Option (Nat × Nat) × List Nat × (Nat → Nat)) : Prop :=
  st.1 = none ∧
  st.2.1.Nodup ∧
  st.2.1.length ≤ N ∧
  (∀ r ∈ st.2.1, r < m) ∧
  (st.2.1.map (fun r => [p r])).Nodup ∧
  (∀ x, x < m → st.2.2 x ∈ st.2.1 ∧ p (st.2.2 x) = p x)

private theorem validStage_step (n N m : Nat) (hN1 : 1 ≤ N) (hmn : m < n)
    (p : Nat → Nat) (hp : AtMostClasses n N p)
    (T : Tr) (hpT : Consistent T p)
    (hvalid : ValidStage N p m (trState N T m))
    (hres : (trState N T (m + 1)).1 = none) :
    ValidStage N p (m + 1) (trState N T (m + 1)) := by
  obtain ⟨hst1, hnd, hlen, hltm, hndp, hcls⟩ := hvalid
  unfold trState stepStage at hres ⊢
  rw [hst1] at hres ⊢
  dsimp only at hres ⊢
  let reps := (trState N T m).2.1
  let cls := (trState N T m).2.2
  let cands := if reps.length < N then reps else reps.take (N - 1)
  have hlenR : reps.length ≤ N := hlen
  cases hsc : scanReps T m cands with
  | mk o1 o2 =>
    try rw [hsc] at hres
    cases o1 with
    | some pr => dsimp only at hres; cases hres
    | none =>
      cases o2 with
      | some r =>
        obtain ⟨hrc, hfa⟩ := scanReps_none_some_spec T m cands hsc
        have hrReps : r ∈ reps := by
          dsimp only [cands] at hrc
          split at hrc
          · exact hrc
          · exact List.mem_of_mem_take hrc
        have hpmr : p m = p r := of_decide_eq_true (findAns_consistent hpT hfa)
        refine ⟨rfl, hnd, hlen, fun x hx => Nat.lt_succ_of_lt (hltm x hx), hndp, ?_⟩
        intro x hx
        dsimp only
        cases Decidable.em (x = m) with
        | inl hxm =>
          rw [if_pos hxm]
          subst hxm
          exact ⟨hrReps, hpmr.symm⟩
        | inr hxm =>
          rw [if_neg hxm]
          exact hcls x (by omega)
      | none =>
        have hfalseAll := scanReps_none_none_spec T m cands hsc
        cases Decidable.em (reps.length < N) with
        | inl hltN =>
          rw [if_pos hltN]
          dsimp only [cands] at hfalseAll
          rw [if_pos hltN] at hfalseAll
          have hsep : ∀ r, r ∈ reps → p m ≠ p r := fun r hr => by
            have hfa := hfalseAll r hr
            have hne := findAns_consistent hpT hfa
            intro heq
            rw [decide_eq_true heq] at hne
            cases hne
          have hnd' : (reps ++ [m]).Nodup := by
            rw [List.nodup_append]
            refine ⟨hnd, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton.mp hb]
            exact Nat.ne_of_lt (hltm a ha)
          have hndp' : ((reps ++ [m]).map (fun r => [p r])).Nodup := by
            rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
            refine ⟨hndp, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
            intro a ha b hb
            rw [List.mem_singleton.mp hb]
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
            intro heq
            exact hsep r hr (List.singleton_inj.mp heq).symm
          refine ⟨rfl, hnd', ?_, ?_, hndp', ?_⟩
          · change (reps ++ [m]).length ≤ N
            rw [List.length_append, List.length_singleton]
            omega
          · intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact Nat.lt_succ_of_lt (hltm x hx)
            · rw [List.mem_singleton.mp hx]; omega
          · intro x hx
            dsimp only
            cases Decidable.em (x = m) with
            | inl hxm =>
              rw [if_pos hxm]
              subst hxm
              exact ⟨List.mem_append_right _ List.mem_cons_self, rfl⟩
            | inr hxm =>
              rw [if_neg hxm]
              obtain ⟨hc1, hc2⟩ := hcls x (by omega)
              exact ⟨List.mem_append_left _ hc1, hc2⟩
        | inr hgeN =>
          rw [if_neg hgeN]
          dsimp only [cands] at hfalseAll
          rw [if_neg hgeN] at hfalseAll
          have hlenEq : reps.length = N := by omega
          have hltLen : N - 1 < reps.length := by omega
          have hlenSucc : reps.length = (N - 1) + 1 := by omega
          obtain ⟨hlastMem, hsplit⟩ := drop_headD_mem_of_length_eq reps (N - 1) hltLen hlenSucc
          let lastRep := (reps.drop (N - 1)).headD 0
          have hsepTake : ∀ r, r ∈ reps.take (N - 1) → p m ≠ p r := fun r hr => by
            have hfa := hfalseAll r hr
            have hne := findAns_consistent hpT hfa
            intro heq
            rw [decide_eq_true heq] at hne
            cases hne
          have hpmLast : p lastRep = p m := by
            apply Decidable.byContradiction
            intro hneLast
            have hsepAll : ∀ r, r ∈ reps → p m ≠ p r := fun r hr => by
              rw [hsplit] at hr
              rcases List.mem_append.mp hr with hr1 | hr2
              · exact hsepTake r hr1
              · rw [List.mem_singleton.mp hr2]
                exact fun heq => hneLast heq.symm
            have hndpAll : ((reps ++ [m]).map (fun r => [p r])).Nodup := by
              rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
              refine ⟨hndp, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
              intro a ha b hb
              rw [List.mem_singleton.mp hb]
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
              intro heq
              exact hsepAll r hr (List.singleton_inj.mp heq).symm
            have hsubDD : (reps ++ [m]).map (fun r => [p r]) ⊆
                FamilyKnowledge.dd ((List.range n).map (FamilyKnowledge.sig [p])) := by
              intro s hs
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
              have hrn : r < n := by
                rcases List.mem_append.mp hr with hr1 | hr2
                · exact Nat.lt_trans (hltm r hr1) hmn
                · rw [List.mem_singleton.mp hr2]; exact hmn
              exact (FamilyKnowledge.mem_dd _ _).mpr
                (List.mem_map.mpr ⟨r, List.mem_range.mpr hrn, rfl⟩)
            have hbound := FamilyKnowledge.nodup_length_le hndpAll hsubDD
            rw [List.length_map, List.length_append, List.length_singleton, hlenEq] at hbound
            unfold AtMostClasses FamilyKnowledge.information FamilyKnowledge.valueCount at hp
            omega
          refine ⟨rfl, hnd, hlen, fun x hx => Nat.lt_succ_of_lt (hltm x hx), hndp, ?_⟩
          intro x hx
          dsimp only
          cases Decidable.em (x = m) with
          | inl hxm =>
            rw [if_pos hxm]
            subst hxm
            exact ⟨hlastMem, hpmLast⟩
          | inr hxm =>
            rw [if_neg hxm]
            exact hcls x (by omega)

/-- **OWE-19 constructive upper bound (`1 ≤ N ≤ n`).**
For every `1 ≤ N ≤ n` and every actor `p` inducing at most `N` classes on `0..n-1`,
`promisedProto n N` followed by `promisedEval n N` is sharp in `promisedCount n N` probes. -/
theorem promisedProto_acquires_atMostN (n N : Nat) (hN1 : 1 ≤ N) (hNn : N ≤ n)
    (p : Nat → Nat) (hp : AtMostClasses n N p) :
    Sharp n (promisedEval n N (runP (promisedProto n N) p (promisedCount n N))) p := by
  let T := runP (promisedProto n N) p (promisedCount n N)
  have hpT : Consistent T p := run_consistent (promisedProto n N) p (promisedCount n N)
  have hRes : (trState N T n).1 = none := by
    change (trState N (runP (promisedProto n N) p (promisedCount n N)) n).1 = none
    rw [← stageBudget_eq_promisedCount N hN1 n hNn]
    exact runP_promisedProto_resolved n N hN1 p n (Nat.le_refl n)
  have hValid : ∀ m : Nat, m ≤ n → ValidStage N p m (trState N T m) := by
    intro m hmn
    induction m with
    | zero =>
      exact ⟨rfl, List.nodup_nil, Nat.zero_le N, (fun _ h => by cases h), List.nodup_nil,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      have hmRes : (trState N T (m + 1)).1 = none := by
        cases hsp : (trState N T (m + 1)).1 with
        | none => rfl
        | some pr =>
          have hnSome := trState_some_mono N T hmn hsp
          rw [hRes] at hnSome
          cases hnSome
      exact validStage_step n N m hN1 hmn p hp T hpT (ih (Nat.le_of_lt hmn)) hmRes
  obtain ⟨_, _, _, _, hndp, hcls⟩ := hValid n (Nat.le_refl n)
  intro x hxn y hyn
  obtain ⟨hcxMem, hcxVal⟩ := hcls x hxn
  obtain ⟨hcyMem, hcyVal⟩ := hcls y hyn
  unfold promisedEval
  rw [decide_eq_true_eq]
  constructor
  · intro heq
    rw [← hcxVal, ← hcyVal, heq]
  · intro hpxy
    have hpc : [p ((trState N T n).2.2 x)] = [p ((trState N T n).2.2 y)] := by
      rw [hcxVal, hcyVal, hpxy]
    exact nodup_map_inj_mem (fun r => [p r]) _ hndp hcxMem hcyMem hpc

private theorem nodup_del_self {l : List (List Nat)} {a : List Nat} (hl : l.Nodup) :
    (FamilyKnowledge.del a l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp hl
    unfold FamilyKnowledge.del
    cases Decidable.em (b = a) with
    | inl hba => rw [if_pos hba]; exact ht
    | inr hba =>
      rw [if_neg hba]
      exact List.nodup_cons.mpr ⟨fun hm => hb (by
        have : ∀ (x : List Nat) (l0 : List (List Nat)),
            x ∈ FamilyKnowledge.del a l0 → x ∈ l0 := by
          intro x l0 h
          induction l0 with
          | nil => cases h
          | cons c cs ih0 =>
            unfold FamilyKnowledge.del at h
            split at h
            · exact List.mem_cons_of_mem c h
            · rcases List.mem_cons.mp h with rfl | h'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem c (ih0 h')
        exact this b t hm), ih ht⟩

private theorem del_not_mem_of_nodup {l : List (List Nat)} {a : List Nat} (hl : l.Nodup) :
    a ∉ FamilyKnowledge.del a l := by
  induction l with
  | nil => intro h; cases h
  | cons b t ih =>
    obtain ⟨hb, ht⟩ := List.nodup_cons.mp hl
    unfold FamilyKnowledge.del
    cases Decidable.em (b = a) with
    | inl hba =>
      rw [if_pos hba]
      subst hba
      exact hb
    | inr hba =>
      rw [if_neg hba]
      intro hm
      rcases List.mem_cons.mp hm with h1 | h2
      · exact hba h1.symm
      · exact ih ht h2

theorem information_mergeClasses_ge (D : List Nat) (f : Nat → Nat) (u v : Nat) :
    FamilyKnowledge.information D [f] ≤
      FamilyKnowledge.information D [mergeClasses f u v] + 1 := by
  let L1 := FamilyKnowledge.dd (D.map (FamilyKnowledge.sig [f]))
  let L2 := FamilyKnowledge.dd (D.map (FamilyKnowledge.sig [mergeClasses f u v]))
  have hnd1 : L1.Nodup := FamilyKnowledge.nodup_dd _
  let L1' := FamilyKnowledge.del [f u] L1
  have hlen : L1.length ≤ L1'.length + 1 := by
    cases Decidable.em ([f u] ∈ L1) with
    | inl hmem =>
      have hld := FamilyKnowledge.length_del_of_mem hmem
      change L1'.length + 1 = L1.length at hld
      omega
    | inr hmem =>
      have hsub : L1 ⊆ L1' := fun x hx =>
        FamilyKnowledge.mem_del_of_ne (fun e => by subst e; exact hmem hx) hx
      have hle0 := FamilyKnowledge.nodup_length_le hnd1 hsub
      change L1.length ≤ L1'.length at hle0
      omega
  have hnd1' : L1'.Nodup := nodup_del_self hnd1
  have hsub2 : L1' ⊆ L2 := by
    intro s hs
    have hne : s ≠ [f u] := fun e => by subst e; exact del_not_mem_of_nodup hnd1 hs
    have hs1 : s ∈ L1 := by
      have : ∀ l0 : List (List Nat), s ∈ FamilyKnowledge.del [f u] l0 → s ∈ l0 := by
        intro l0 h
        induction l0 with
        | nil => cases h
        | cons c cs ih0 =>
          unfold FamilyKnowledge.del at h
          split at h
          · exact List.mem_cons_of_mem c h
          · rcases List.mem_cons.mp h with rfl | h'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem c (ih0 h')
      exact this L1 hs
    obtain ⟨x, hxD, hfx⟩ := List.mem_map.mp ((FamilyKnowledge.mem_dd _ s).mp hs1)
    have hfxNe : f x ≠ f u := fun e => hne (by simpa [FamilyKnowledge.sig, e] using hfx.symm)
    have hgx : FamilyKnowledge.sig [mergeClasses f u v] x = s := by
      unfold FamilyKnowledge.sig at hfx ⊢
      simp only [List.map_cons, List.map_nil] at hfx ⊢
      have hm : mergeClasses f u v x = f x := by
        unfold mergeClasses
        rw [if_neg hfxNe]
      rw [hm]
      exact hfx
    exact (FamilyKnowledge.mem_dd _ s).mpr (List.mem_map.mpr ⟨x, hxD, hgx⟩)
  have hle := FamilyKnowledge.nodup_length_le hnd1' hsub2
  change L1.length ≤ L2.length + 1
  omega

private theorem dd_of_nodup : ∀ {l : List (List Nat)}, l.Nodup → FamilyKnowledge.dd l = l
  | [], _ => rfl
  | a :: l, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    unfold FamilyKnowledge.dd
    rw [if_neg ha, dd_of_nodup hl]

private theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) : ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj f hf hl⟩
    intro hm
    obtain ⟨b, hb, hfab⟩ := List.mem_map.mp hm
    have hba : b = a := hf b a hfab
    rw [hba] at hb
    exact ha hb

theorem information_range_id (n : Nat) :
    FamilyKnowledge.information (List.range n) [fun z => z] = n := by
  unfold FamilyKnowledge.information FamilyKnowledge.valueCount
  have hnd : ((List.range n).map (FamilyKnowledge.sig [fun z => z])).Nodup := by
    refine nodup_map_of_inj (FamilyKnowledge.sig [fun z => z]) ?_ (nodup_range_n n)
    intro a b hab
    exact List.singleton_inj.mp hab
  rw [dd_of_nodup hnd, List.length_map, List.length_range]

theorem information_freeActor_ge (n : Nat) (T : Tr) :
    n ≤ FamilyKnowledge.information (List.range n) [freeActor T] + T.length := by
  induction T with
  | nil =>
    rw [List.length_nil, Nat.add_zero]
    have heq : freeActor ([] : Tr) = fun z => z := rfl
    rw [heq, information_range_id n]
    exact Nat.le_refl n
  | cons e T ih =>
    rw [List.length_cons]
    unfold freeActor
    cases he : e.2.2 with
    | false =>
      dsimp only
      omega
    | true =>
      dsimp only
      have hmg := information_mergeClasses_ge (List.range n) (freeActor T) e.1 e.2.1
      omega

private theorem atMostTwo_const_or_split (n : Nat) (g : Nat → Bool) :
    AtMostClasses n 2 (fun z => if g z then 0 else 1) := by
  unfold AtMostClasses FamilyKnowledge.information FamilyKnowledge.valueCount
  have hsub : FamilyKnowledge.dd ((List.range n).map (FamilyKnowledge.sig [fun z => if g z then 0 else 1])) ⊆
      [[0], [1]] := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ((FamilyKnowledge.mem_dd _ s).mp hs)
    unfold FamilyKnowledge.sig
    simp only [List.map_cons, List.map_nil]
    cases g x <;> simp
  have hlen := FamilyKnowledge.nodup_length_le (FamilyKnowledge.nodup_dd _) hsub
  exact Nat.le_trans hlen (by decide)

private theorem atMostTwo_const (n c : Nat) :
    AtMostClasses n 2 (fun _ => c) := by
  unfold AtMostClasses FamilyKnowledge.information FamilyKnowledge.valueCount
  have hsub : FamilyKnowledge.dd ((List.range n).map (FamilyKnowledge.sig [fun _ : Nat => c])) ⊆ [[c]] := by
    intro s hs
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ((FamilyKnowledge.mem_dd _ s).mp hs)
    simp [FamilyKnowledge.sig]
  exact Nat.le_trans (FamilyKnowledge.nodup_length_le (FamilyKnowledge.nodup_dd _) hsub) (by simp)

/-- **Exact worst-case cost for `N = 2` (`2 ≤ n`).**
Task: produce a sharp equivalence verdict on `0..n-1`.
Comparison class: all adaptive protocols `pol : Proto` paired with all transcript-only
evaluators `rl : Tr → Eval` against actors satisfying `AtMostClasses n 2 p`.
Cost measure: step budget `k` in `runP pol p k`.
Achieves exact cost `promisedCount n 2 = n - 1`: any `< n - 1` steps fail on `{p₀, p₁}`
for some `p₁` with at most 2 classes, while `promisedProto n 2` / `promisedEval n 2` succeed
in `promisedCount n 2 = n - 1` steps. -/
theorem atMostTwo_acquisition_cost_exact (n : Nat) (hn : 2 ≤ n) :
    (∀ (pol : Proto) (rl : Tr → Eval) (k : Nat), k < promisedCount n 2 →
      ∃ p : Nat → Nat, AtMostClasses n 2 p ∧ ¬ Sharp n (rl (runP pol p k)) p) ∧
    (∃ (pol : Proto) (rl : Tr → Eval),
      ∀ p : Nat → Nat, AtMostClasses n 2 p →
        Sharp n (rl (runP pol p (promisedCount n 2))) p) ∧
    promisedCount n 2 = n - 1 := by
  have hpc : promisedCount n 2 = n - 1 := by
    unfold promisedCount
    omega
  refine ⟨?_, ⟨promisedProto n 2, promisedEval n 2,
    fun p hp => promisedProto_acquires_atMostN n 2 (by decide) hn p hp⟩, hpc⟩
  intro pol rl k hk
  let p0 : Nat → Nat := fun _ => 0
  let T := runP pol p0 k
  have hlen : T.length < n - 1 := Nat.lt_of_le_of_lt (run_length_le pol p0 k) (hpc ▸ hk)
  have hinfo : 2 ≤ FamilyKnowledge.information (List.range n) [freeActor T] := by
    have := information_freeActor_ge n T
    omega
  have hex : ∃ w, w < n ∧ freeActor T w ≠ freeActor T 0 := by
    apply Decidable.byContradiction
    intro hnone
    have hall : ∀ x, x ∈ List.range n → freeActor T x = freeActor T 0 := by
      intro x hx
      apply Decidable.byContradiction
      intro hne
      exact hnone ⟨x, List.mem_range.mp hx, hne⟩
    have hsub : FamilyKnowledge.dd ((List.range n).map (FamilyKnowledge.sig [freeActor T])) ⊆
        [[freeActor T 0]] := by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((FamilyKnowledge.mem_dd _ s).mp hs)
      simp [FamilyKnowledge.sig, hall x hx]
    have hle := FamilyKnowledge.nodup_length_le (FamilyKnowledge.nodup_dd _) hsub
    unfold FamilyKnowledge.information FamilyKnowledge.valueCount at hinfo
    simp only [List.length_singleton] at hle
    omega
  obtain ⟨w, hwn, hwne⟩ := hex
  let g : Nat → Bool := fun z => decide (freeActor T z = freeActor T 0)
  let p1 : Nat → Nat := fun z => if g z then 0 else 1
  have hp1_cls : AtMostClasses n 2 p1 := atMostTwo_const_or_split n g
  have hT_eq : runP pol p1 k = T := by
    apply run_congr pol p0 p1 k
    intro e hm
    have hcons0 : decide (p0 e.1 = p0 e.2.1) = e.2.2 := run_consistent pol p0 k e hm
    have htrue : e.2.2 = true := by simpa [p0] using hcons0.symm
    have hfa : freeActor T e.1 = freeActor T e.2.1 := freeActor_true_entry T e hm htrue
    have hp1e : p1 e.1 = p1 e.2.1 := by
      simp only [p1, g, hfa]
    simp [p0, hp1e]
  cases hvv : rl T 0 w with
  | true =>
    refine ⟨p1, hp1_cls, fun hsh => ?_⟩
    have hsh' : Sharp n (rl T) p1 := by simpa [hT_eq] using hsh
    have heq := (hsh' 0 (by omega) w hwn).mp hvv
    have h0 : p1 0 = 0 := if_pos (by simp [g])
    have hw : p1 w = 1 := if_neg (by simp [g, hwne])
    omega
  | false =>
    refine ⟨p0, atMostTwo_const n 0, fun hsh => ?_⟩
    have heq := (hsh 0 (by omega) w hwn).mpr rfl
    rw [hvv] at heq
    cases heq

end ProbeAcquisitionConverseAndPromisedBounds

end OmegaCodex.WitnessedPackageComposition

#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.same
#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.compose_preserves_same
#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.compose_admissions_iff
#print axioms OmegaCodex.WitnessedPackageComposition.WitnessedPackage.admission_cannot_vanish
#print axioms OmegaCodex.WitnessedPackageComposition.PkgChain.collapse_same
#print axioms OmegaCodex.WitnessedPackageComposition.PkgChain.collapse_workCost
#print axioms OmegaCodex.WitnessedPackageComposition.ReachCertPkg.seq_cert_length
#print axioms OmegaCodex.WitnessedPackageComposition.swapComposed_reach
#print axioms OmegaCodex.WitnessedPackageComposition.workCost_mono_left
#print axioms OmegaCodex.WitnessedPackageComposition.workCost_mono_right
#print axioms OmegaCodex.WitnessedPackageComposition.total_certSteps_le_workCost
#print axioms OmegaCodex.WitnessedPackageComposition.pkgChain_bounds_collapse_workCost
#print axioms OmegaCodex.WitnessedPackageComposition.transport_via_packages
#print axioms OmegaCodex.WitnessedPackageComposition.obstruction_of_decideSame_false
#print axioms OmegaCodex.WitnessedPackageComposition.fin_package_transport_obstruction
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronCocycle_box
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronCocycle_is_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_certificate_optimal
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronShifted_residual_eq
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_shifted_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_shifted_certificate_optimal
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_zero_gauge_suboptimal
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_bottleneck_breaks_naive_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronReroutedCocycle_box
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoronReroutedCocycle_is_cocycle
#print axioms OmegaCodex.WitnessedPackageComposition.pentachoron_rerouted_certificate_optimal
#print axioms OmegaCodex.WitnessedPackageComposition.count_5_4_and_5_6
#print axioms OmegaCodex.WitnessedPackageComposition.five_input_fn_needs_six
#print axioms OmegaCodex.WitnessedPackageComposition.boolFnPointed_emission_singleton
#print axioms OmegaCodex.WitnessedPackageComposition.five_input_package_obstruction
#print axioms OmegaCodex.WitnessedPackageComposition.behavioralEq_iff_obs_and_succ
#print axioms OmegaCodex.WitnessedPackageComposition.withinClassUpdate_run_observe_eq
#print axioms OmegaCodex.WitnessedPackageComposition.withinClassUpdate_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.outsideCone_run_eq
#print axioms OmegaCodex.WitnessedPackageComposition.outsideCone_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.crossClassUpdate_splits_and_merges
#print axioms OmegaCodex.WitnessedPackageComposition.decodeCfg_initCfg
#print axioms OmegaCodex.WitnessedPackageComposition.readBits_length_le_countSome
#print axioms OmegaCodex.WitnessedPackageComposition.step_countSome_le
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_steps_le
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_size_law
#print axioms OmegaCodex.WitnessedPackageComposition.seqCleanTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.seqCleanTM0_steps
#print axioms OmegaCodex.WitnessedPackageComposition.fnModel_allTrue_const_budget
#print axioms OmegaCodex.WitnessedPackageComposition.tm0_no_const_budget_decides_allTrue
#print axioms OmegaCodex.WitnessedPackageComposition.step_tapeCells_mono
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_tapeCells_mono
#print axioms OmegaCodex.WitnessedPackageComposition.cleanTM0_cannot_decide_allTrue
#print axioms OmegaCodex.WitnessedPackageComposition.decodeCfg_congr
#print axioms OmegaCodex.WitnessedPackageComposition.runClocked_congr
#print axioms OmegaCodex.WitnessedPackageComposition.seqBlankCleanTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.seqBlankCleanTM0_steps
#print axioms OmegaCodex.WitnessedPackageComposition.blankCleanTm0_no_const_budget_decides_allTrue
#print axioms OmegaCodex.WitnessedPackageComposition.allTrueBlankCleanTM0_steps_nil
#print axioms OmegaCodex.WitnessedPackageComposition.allTrueBlankCleanTM0_steps
#print axioms OmegaCodex.WitnessedPackageComposition.allTrue_inP_blankCleanTm0
#print axioms OmegaCodex.WitnessedPackageComposition.polyProg_of_polySimulation
#print axioms OmegaCodex.WitnessedPackageComposition.inP_of_polySimulation
#print axioms OmegaCodex.WitnessedPackageComposition.np_of_polySimulation
#print axioms OmegaCodex.WitnessedPackageComposition.no_polySimulation_blankClean_to_clean
#print axioms OmegaCodex.WitnessedPackageComposition.no_stepOnlySimulation_fnModel_to_blankCleanTm0
#print axioms OmegaCodex.WitnessedPackageComposition.batchedWithinClass_run_observe_eq
#print axioms OmegaCodex.WitnessedPackageComposition.batchedWithinClass_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.batchedOutsideCone_run_eq
#print axioms OmegaCodex.WitnessedPackageComposition.batchedOutsideCone_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.MultiCfgEq.rfl_of
#print axioms OmegaCodex.WitnessedPackageComposition.MultiCfgEq.symm_of
#print axioms OmegaCodex.WitnessedPackageComposition.MultiCfgEq.trans_of
#print axioms OmegaCodex.WitnessedPackageComposition.stepMulti_congr_none
#print axioms OmegaCodex.WitnessedPackageComposition.stepMulti_congr
#print axioms OmegaCodex.WitnessedPackageComposition.runMultiClocked_congr
#print axioms OmegaCodex.WitnessedPackageComposition.runMultiClocked_steps_le
#print axioms OmegaCodex.WitnessedPackageComposition.runMultiClocked_size_law
#print axioms OmegaCodex.WitnessedPackageComposition.seqMultiTapeTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.seqMultiTapeTM0_steps
#print axioms OmegaCodex.WitnessedPackageComposition.multiTape_no_const_budget_decides_allTrue
#print axioms OmegaCodex.WitnessedPackageComposition.no_stepOnlySimulation_fnModel_to_multiTape
#print axioms OmegaCodex.WitnessedPackageComposition.allTrue_inP_multiTape
#print axioms OmegaCodex.WitnessedPackageComposition.fstMultiTapeTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.fstMultiTapeTM0_steps_le
#print axioms OmegaCodex.WitnessedPackageComposition.fstMultiTapeTM0_poly
#print axioms OmegaCodex.WitnessedPackageComposition.multiTape_p_sub_np
#print axioms OmegaCodex.WitnessedPackageComposition.multiTape_verifier_poly_in_x
#print axioms OmegaCodex.WitnessedPackageComposition.closedCarrier_run_active
#print axioms OmegaCodex.WitnessedPackageComposition.closedCarrier_run_eq
#print axioms OmegaCodex.WitnessedPackageComposition.closedCarrier_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.sumLeftClosed_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.freshState_merges_into_existing_class
#print axioms OmegaCodex.WitnessedPackageComposition.pmapMultiTapeTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.pmapMultiTapeTM0_poly
#print axioms OmegaCodex.WitnessedPackageComposition.guardPowXSucc_out
#print axioms OmegaCodex.WitnessedPackageComposition.guardPowXSucc_poly
#print axioms OmegaCodex.WitnessedPackageComposition.cmpGuard1MultiTapeTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.cmpGuard1MultiTapeTM0_poly
#print axioms OmegaCodex.WitnessedPackageComposition.runIfTrueMultiTapeTM0_poly
#print axioms OmegaCodex.WitnessedPackageComposition.guardMultiTapeTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.guardMultiTapeTM0_poly
#print axioms OmegaCodex.WitnessedPackageComposition.multiTape_p_transport
#print axioms OmegaCodex.WitnessedPackageComposition.multiTape_np_preimage
#print axioms OmegaCodex.WitnessedPackageComposition.multiTape_np_transport
#print axioms OmegaCodex.WitnessedPackageComposition.expClockMultiTapeTM0_out
#print axioms OmegaCodex.WitnessedPackageComposition.expClockMultiTapeTM0_steps_ge
#print axioms OmegaCodex.WitnessedPackageComposition.expClockMultiTapeTM0_not_polyProg
#print axioms OmegaCodex.WitnessedPackageComposition.multiTape_exists_not_polyProg
#print axioms OmegaCodex.WitnessedPackageComposition.closedSubcarrier_run_eq
#print axioms OmegaCodex.WitnessedPackageComposition.closedSubcarrier_shrink_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.finPrefixShrink_behavioralEq_iff
#print axioms OmegaCodex.WitnessedPackageComposition.nonClosedShrink_breaks_behavioralEq
#print axioms OmegaCodex.WitnessedPackageComposition.closureEval
#print axioms OmegaCodex.WitnessedPackageComposition.fixes_implies_closureEval_acquires
#print axioms OmegaCodex.WitnessedPackageComposition.fixes_iff_closureEval_acquires
#print axioms OmegaCodex.WitnessedPackageComposition.sameT_not_sharp_on_transitive_chain
#print axioms OmegaCodex.WitnessedPackageComposition.promisedProto_acquires_atMostN
#print axioms OmegaCodex.WitnessedPackageComposition.atMostTwo_acquisition_cost_exact
