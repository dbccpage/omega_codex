import Init
import Aleph.«0.0.0.0.0.MinusOne»
import Aleph.«0.4.1.13.12.CoupledEdgeKernels»

/-!
# Historical MinusOne Extraction (Viable Non-Duplicate Core)

Provenance: extracted from lines 1–2233 of
`atlas/ANA-000-ALEPH/lean4/Historical/MinusOneToToe.lean` (historical staging path, retired 2026-12-27)
(source revision `dbccpage/omega_codex 62ffb7738c6aba56a12df6ef33000fb9eb080625`).

Scope & non-duplication boundary:
- `Historical.MissingPrimitive` (lines 27–96) is ported completely.
- `Historical.MinusOne` retains only the declarations not already housed in
  canonical `Aleph.«0.0.0.0.0.MinusOne»` (`Factors`, `O_blocks_factors`,
  contextual-congruence falsifier `pointwise_eq_not_congruence`, `Z3` equal-support
  cohomology falsifier `equal_support_separates_exact_and_nonexact`, and
  3-patch `Vec3.sub` LGGR witness `lggr_three_patch_all_green_global_red`).
- Lines 1132–2233 (`Historical.MinusOneToTOE.{SubMinusOne, MinusOne, AlephCore}`)
  are already canonically represented in `Aleph.Core.«4.0.ConstructiveSynthesis»`
  and are not duplicated here.
- Lines 2234–5544 of `MinusOneToToe.lean` (`_root_.Historical.MinusOneToTOE.One` /
  `FiberConstant`) fail to elaborate on Lean `v4.35.0` and are intentionally
  excluded (`HISTORICAL_UNCOMPILABLE`).

AuthorityEffect: None (`certified_implies_authorized = false`).
Zero `sorry`, zero `admit`, zero custom axioms, zero Mathlib.
-/

set_option autoImplicit false

namespace Historical

/-! Early sketch. `Inc` is vacuous and `GluePath` follows directed edges. -/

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
    of a declared gluing relation. -/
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

/-- The explicit Boolean witness has only `ff → tt`. -/
def R : Two → Two → Prop
  | Two.ff, Two.tt => True
  | _, _ => False

theorem r_oriented : R Two.ff Two.tt ∧ ¬ R Two.tt Two.ff := by
  exact ⟨True.intro, fun h => h⟩

/-- `g3` nontransitivity: `D 0 1 = false`, `D 1 2 = false`, `D 0 2 = true`. -/
def D3 : Fin 3 → Fin 3 → Prop
  | i, j => i = 0 ∧ j = 2

theorem d3_not_transitive :
    ¬ D3 0 1 ∧ ¬ D3 1 2 ∧ D3 0 2 := by
  unfold D3
  decide

/-- Scope obstruction: two states agree on `contentOnly` and differ on `scopeOf`. -/
structure ScopeState where
  scopeOf : Nat
  contentOnly : Bool

def scopeObstruction : Prop :=
  ∃ s t : ScopeState,
    s.contentOnly = t.contentOnly ∧
    s.scopeOf ≠ t.scopeOf

theorem scopeObstruction_witness : scopeObstruction := by
  refine ⟨⟨0, false⟩, ⟨1, false⟩, ?_, ?_⟩
  · decide
  · decide

end MissingPrimitive

/-! Non-duplicate `Historical.MinusOne` controls built atop `Aleph.MinusOne`. -/

namespace MinusOne

open Aleph.MinusOne

def Factors {X R Q : Type} (report : X → R) (demand : X → Q) : Prop :=
  ∃ decode : R → Q, ∀ x : X, decode (report x) = demand x

theorem O_blocks_factors {X R Q : Type} {report : X → R} {demand : X → Q} {a b : X}
    (h : KernelO report demand a b) : ¬ Factors report demand := by
  intro hf
  cases hf with
  | intro decode hdec =>
    exact h.2 (Eq.trans (hdec a).symm (Eq.trans (congrArg decode h.1) (hdec b)))

/-! ### Contextual Congruence Falsifier (`ctxStep`, `ctxDemand`) -/

def ctxStep : Idx3 → Idx3
  | .i0 => .i2
  | .i1 => .i1
  | .i2 => .i2

def ctxDemand : Idx3 → Bool
  | .i0 => false
  | .i1 => false
  | .i2 => true

/-- Falsifier 4 (Pointwise demand equality != contextual congruence):
    `0` and `1` agree on pointwise `ctxDemand` yet diverge under `ctxStep`. -/
theorem pointwise_eq_not_congruence :
    ctxDemand .i0 = ctxDemand .i1 ∧
    ctxDemand (ctxStep .i0) ≠ ctxDemand (ctxStep .i1) ∧
    ¬ Factors ctxDemand (fun s => ctxDemand (ctxStep s)) := by
  refine ⟨rfl, (fun h => by cases h), ?_⟩
  exact O_blocks_factors (a := .i0) (b := .i1) ⟨rfl, (fun h => by cases h)⟩

/-! ### `Z3` Equal-Support Cohomology Falsifier -/

/-- Exact finite coefficient group `Z3`. -/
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

/-- Falsifier 2: identical cut-support incidence `{i0, i1}` hosts both an
    exact coboundary (`omegaExact`) and a non-exact 1-cochain (`omegaNonExact`). -/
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

/-! ### 3-Patch Local Green / Global Red (`Vec3.sub` presentation) -/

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
    Full edge coverage and every local observer tally equals 0,
    while the global compatibility defect norm equals 6. -/
theorem lggr_three_patch_all_green_global_red :
    (∀ e : Edge6, ∃ α : Patch3, patchUpper e = α) ∧
    (∀ α : Patch3, patchLocalTally α = 0) ∧
    patchGlobalI = 6 := by
  refine ⟨fun e => ⟨patchUpper e, rfl⟩, ?_, rfl⟩
  intro α
  cases α <;> rfl

theorem historical_minusOne_audit :
    (MissingPrimitive.R .ff .tt ∧ ¬ MissingPrimitive.R .tt .ff) ∧
    (¬ MissingPrimitive.D3 0 1 ∧ ¬ MissingPrimitive.D3 1 2 ∧ MissingPrimitive.D3 0 2) ∧
    MissingPrimitive.scopeObstruction ∧
    (ctxDemand .i0 = ctxDemand .i1 ∧
      ctxDemand (ctxStep .i0) ≠ ctxDemand (ctxStep .i1) ∧
      ¬ Factors ctxDemand (fun s => ctxDemand (ctxStep s))) ∧
    ((∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
      (omegaExact .i0 ≠ .z0) ∧ IsExactZ3 omegaExact ∧ ¬ IsExactZ3 omegaNonExact) ∧
    ((∀ α : Patch3, patchLocalTally α = 0) ∧ patchGlobalI = 6) ∧
    (∀ s : CoupledSection, s.atU1 = (0, 0) → s.atU2 = (0, 0) →
      coupledJ1 s = 0 → coupledJ2 s = 0 →
      coupledI s = 0 ∧ s.atX = (0, 0)) := by
  exact ⟨MissingPrimitive.r_oriented,
         MissingPrimitive.d3_not_transitive,
         MissingPrimitive.scopeObstruction_witness,
         pointwise_eq_not_congruence,
         equal_support_separates_exact_and_nonexact,
         ⟨lggr_three_patch_all_green_global_red.2.1,
          lggr_three_patch_all_green_global_red.2.2⟩,
         coupled_two_edge_nontrivial_kernels_sound.2.2⟩

end MinusOne

end Historical
