import PrimitiveDifference

/-!
# Primitive-difference EPK/LGGR kernel

The EPK lesson used by Paper 993 is a quotient statement: a family of local
diagnostics may be invariant on the primitive zero-difference relation while a
global diagnostic is not.  In that case local dashboards factor through the
quotient, but the joint local-plus-global dashboard cannot.
-/

namespace CODAFOC

open OmegaCore

universe u v w x y

variable {α : Type u} {β : Type v} {ι : Type w} {γ : Type x} {η : Type y}

/-- A bundle of local diagnostics is invariant exactly when every coordinate is
invariant. -/
theorem invariant_family_iff
    (P : PrimitiveDifference α β) (localObs : α → ι → γ) :
    P.InvariantCongruent localObs ↔
      ∀ i : ι, P.InvariantCongruent (fun a : α => localObs a i) := by
  constructor
  · intro h i a b hab
    exact congrFun (h a b hab) i
  · intro h a b hab
    funext i
    exact h i a b hab

/-- A local diagnostic family factors through the primitive quotient exactly
when each local coordinate is invariant on zero-difference classes. -/
theorem local_family_factor_exists_iff
    (P : PrimitiveDifference α β) (localObs : α → ι → γ) :
    (∃ F : P.ResidualQuotient → (ι → γ),
        ∀ a : α, F (P.classOf a) = localObs a)
      ↔ ∀ i : ι, P.InvariantCongruent (fun a : α => localObs a i) :=
  (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
    P localObs).trans (invariant_family_iff P localObs)

/-- The exact positive gluing criterion: a joint local/global dashboard
descends through the primitive quotient exactly when every local coordinate and
the global diagnostic are invariant on zero-difference classes. -/
theorem joint_local_global_factor_exists_iff
    (P : PrimitiveDifference α β) (localObs : α → ι → γ) (global : α → η) :
    (∃ F : P.ResidualQuotient → ((ι → γ) × η),
        ∀ a : α, F (P.classOf a) = (localObs a, global a))
      ↔
        (∀ i : ι, P.InvariantCongruent (fun a : α => localObs a i)) ∧
          P.InvariantCongruent global := by
  constructor
  · intro hfactor
    have hpairInv :
        P.InvariantCongruent (fun a : α => (localObs a, global a)) :=
      (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
        P (fun a : α => (localObs a, global a))).mp hfactor
    constructor
    · intro i a b hab
      exact congrFun (congrArg Prod.fst (hpairInv a b hab)) i
    · intro a b hab
      exact congrArg Prod.snd (hpairInv a b hab)
  · intro h
    have hlocalBundle : P.InvariantCongruent localObs :=
      (invariant_family_iff P localObs).mpr h.1
    have hpairInv :
        P.InvariantCongruent (fun a : α => (localObs a, global a)) := by
      intro a b hab
      exact Prod.ext (hlocalBundle a b hab) (h.2 a b hab)
    exact
      (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
        P (fun a : α => (localObs a, global a))).mpr hpairInv

/-- Local Green != Global Red, abstract form: local coordinates can descend to
the quotient while a global diagnostic cannot be glued to them if two
zero-related states disagree globally. -/
theorem local_family_global_obstruction_of_witness
    (P : PrimitiveDifference α β) (localObs : α → ι → γ) (global : α → η)
    (hlocal : ∀ i : ι, P.InvariantCongruent (fun a : α => localObs a i))
    {a b : α} (hab : P.ZeroRel a b) (hglobal : global a ≠ global b) :
    (∃ F : P.ResidualQuotient → (ι → γ),
        ∀ a : α, F (P.classOf a) = localObs a) ∧
      ¬ (∃ F : P.ResidualQuotient → ((ι → γ) × η),
        ∀ a : α, F (P.classOf a) = (localObs a, global a)) := by
  have hbundle : P.InvariantCongruent localObs :=
    (invariant_family_iff P localObs).mpr hlocal
  constructor
  · exact
      (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
        P localObs).mpr hbundle
  · intro hfactor
    have hpairInv :
        P.InvariantCongruent (fun a : α => (localObs a, global a)) :=
      (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
        P (fun a : α => (localObs a, global a))).mp hfactor
    have hpair := hpairInv a b hab
    exact hglobal (congrArg Prod.snd hpair)

/-- If a zero-related pair disagrees globally, even an already descended local
family cannot be upgraded to a joint local/global factorization. -/
theorem local_factor_does_not_force_global_factor
    (P : PrimitiveDifference α β) (localObs : α → ι → γ) (global : α → η)
    (_hlocalFactor :
      ∃ F : P.ResidualQuotient → (ι → γ),
        ∀ a : α, F (P.classOf a) = localObs a)
    {a b : α} (hab : P.ZeroRel a b) (hglobal : global a ≠ global b) :
    ¬ (∃ F : P.ResidualQuotient → ((ι → γ) × η),
        ∀ a : α, F (P.classOf a) = (localObs a, global a)) := by
  intro hfactor
  have hpairInv :
      P.InvariantCongruent (fun a : α => (localObs a, global a)) :=
    (PrimitiveDifference.invariantFactor_exists_iff_invariantCongruent
      P (fun a : α => (localObs a, global a))).mp hfactor
  have hpair := hpairInv a b hab
  exact hglobal (congrArg Prod.snd hpair)

/-! ## Minimal finite LGGR witness -/

inductive MinimalTrace where
  | allGreen
  | localGreenGlobalRed
  deriving DecidableEq

inductive LocalProbe where
  | left
  | right
  deriving DecidableEq

def localVerdict (_t : MinimalTrace) (_p : LocalProbe) : Bool :=
  true

def globalVerdict : MinimalTrace → Bool
  | .allGreen => true
  | .localGreenGlobalRed => false

def localDashboardDifference : PrimitiveDifference MinimalTrace Bool where
  δ := fun _ _ => true
  Zero := fun b => b = true
  zero_refl := by intro t; rfl
  zero_symm := by intro t u htu; rfl
  zero_trans := by intro t u v htu huv; rfl

theorem minimal_traces_are_locally_zero_related :
    localDashboardDifference.ZeroRel
      MinimalTrace.allGreen MinimalTrace.localGreenGlobalRed := by
  rfl

theorem minimal_local_family_factors :
    ∃ F : localDashboardDifference.ResidualQuotient → (LocalProbe → Bool),
      ∀ t : MinimalTrace,
        F (localDashboardDifference.classOf t) = localVerdict t := by
  apply (local_family_factor_exists_iff
    localDashboardDifference localVerdict).mpr
  intro i t u htu
  rfl

theorem minimal_global_verdict_no_factor :
    ¬ (∃ F : localDashboardDifference.ResidualQuotient → Bool,
        ∀ t : MinimalTrace,
          F (localDashboardDifference.classOf t) = globalVerdict t) := by
  exact
    PrimitiveDifference.invariantFactor_no_factor_of_zeroRel_ne
      localDashboardDifference globalVerdict
      minimal_traces_are_locally_zero_related
      (by decide)

theorem minimal_joint_local_global_no_factor :
    ¬ (∃ F :
          localDashboardDifference.ResidualQuotient →
            ((LocalProbe → Bool) × Bool),
        ∀ t : MinimalTrace,
          F (localDashboardDifference.classOf t) =
            (localVerdict t, globalVerdict t)) := by
  exact
    (local_family_global_obstruction_of_witness
      localDashboardDifference localVerdict globalVerdict
      (by intro i t u htu; rfl)
      minimal_traces_are_locally_zero_related
      (by decide)).2

#print axioms CODAFOC.invariant_family_iff
#print axioms CODAFOC.local_family_factor_exists_iff
#print axioms CODAFOC.joint_local_global_factor_exists_iff
#print axioms CODAFOC.local_family_global_obstruction_of_witness
#print axioms CODAFOC.local_factor_does_not_force_global_factor
#print axioms CODAFOC.minimal_traces_are_locally_zero_related
#print axioms CODAFOC.minimal_local_family_factors
#print axioms CODAFOC.minimal_global_verdict_no_factor
#print axioms CODAFOC.minimal_joint_local_global_no_factor

end CODAFOC


import Foundations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace Coda.FOC
variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

def RepairEquivalent (R : Submodule K V) (x y : V) : Prop := x - y ∈ R

theorem repair_refl (R : Submodule K V) (x : V) : RepairEquivalent R x x := by
  simp [RepairEquivalent]

theorem repair_symm (R : Submodule K V) {x y : V} (h : RepairEquivalent R x y) :
    RepairEquivalent R y x := by
  simpa [RepairEquivalent, neg_sub] using R.neg_mem h

theorem repair_trans (R : Submodule K V) {x y z : V}
    (hxy : RepairEquivalent R x y) (hyz : RepairEquivalent R y z) :
    RepairEquivalent R x z := by
  have h := R.add_mem hxy hyz
  simpa [RepairEquivalent, sub_add_sub_cancel] using h

theorem separator_obstructs (R : Submodule K V) (phi : V →ₗ[K] W)
    (annihilates : ∀ r ∈ R, phi r = 0) {x : V} (nonzero : phi x ≠ 0) : x ∉ R := by
  intro hx
  exact nonzero (annihilates x hx)

theorem exact_closed (d0 : V →ₗ[K] W) (d1 : W →ₗ[K] Z)
    (compatible : ∀ v, d1 (d0 v) = 0) {w : W} (exact : ∃ v, d0 v = w) : d1 w = 0 := by
  obtain ⟨v, rfl⟩ := exact
  exact compatible v

theorem weighted_diagonal_lower (w1 w2 m x y t : ℝ)
    (hm : 0 ≤ m) (hm1 : m ≤ w1) (hm2 : m ≤ w2) :
    m * |x-y| ≤ w1 * |x-t| + w2 * |y-t| := by
  have tri : |x-y| ≤ |x-t| + |y-t| := by
    simpa [abs_sub_comm t y] using abs_sub_le x t y
  have h := mul_le_mul_of_nonneg_left tri hm
  nlinarith [abs_nonneg (x-t), abs_nonneg (y-t)]

theorem diagonal_minimum (w1 w2 x y : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) :
    (∀ t, min w1 w2 * |x-y| ≤ w1 * |x-t| + w2 * |y-t|) ∧
    ∃ t, w1 * |x-t| + w2 * |y-t| = min w1 w2 * |x-y| := by
  constructor
  · intro t
    exact weighted_diagonal_lower w1 w2 (min w1 w2) x y t
      (le_min h1 h2) (min_le_left _ _) (min_le_right _ _)
  · by_cases h : w1 ≤ w2
    · exact ⟨y, by simp [min_eq_left h]⟩
    · exact ⟨x, by simp [min_eq_right (le_of_not_ge h), abs_sub_comm y x]⟩

theorem diagonal_zero_iff (w1 w2 x y : ℝ) (h1 : 0 < w1) (h2 : 0 < w2) :
    min w1 w2 * |x-y| = 0 ↔ x = y := by
  have hm : min w1 w2 ≠ 0 := ne_of_gt (lt_min h1 h2)
  simp [mul_eq_zero, hm, abs_eq_zero, sub_eq_zero]

theorem transport_bound (T : V →ₗ[K] W) (R : Submodule K V) (S : Submodule K W)
    (preserves : ∀ r ∈ R, T r ∈ S) {x y : V} (h : RepairEquivalent R x y) :
    RepairEquivalent S (T x) (T y) := by
  simpa [RepairEquivalent, map_sub] using preserves (x-y) h

/-- Distance to a declared repair set; properness supplies a nearest repair. -/
theorem repair_distance_transport {X Y : Type*} [MetricSpace X] [ProperSpace X]
    [MetricSpace Y] (T : X → Y) (K : NNReal) (lip : LipschitzWith K T)
    (R : Set X) (S : Set Y) (closed : IsClosed R) (inhabited : R.Nonempty)
    (preserves : ∀ r ∈ R, T r ∈ S) (x : X) :
    Metric.infDist (T x) S ≤ (K : ℝ) * Metric.infDist x R := by
  obtain ⟨r,hr,nearest⟩ := closed.exists_infDist_eq_dist inhabited x
  calc
    Metric.infDist (T x) S ≤ dist (T x) (T r) := Metric.infDist_le_dist_of_mem (preserves r hr)
    _ ≤ (K : ℝ) * dist x r := lip.dist_le_mul x r
    _ = (K : ℝ) * Metric.infDist x R := by rw [nearest]

theorem separator_exists (R : Submodule K V) {x : V} (hx : x ∉ R) :
    ∃ phi : V →ₗ[K] K, (∀ r ∈ R, phi r = 0) ∧ phi x ≠ 0 := by
  obtain ⟨phi,hphi,hzero⟩ := R.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨phi,?_,hphi⟩
  intro r hr
  have mem : phi r ∈ R.map phi := ⟨r,hr,rfl⟩
  rw [hzero] at mem
  exact mem
end Coda.FOC



import Mathlib.Data.Set.Function

/-! Independently defined CODA interfaces. No sealed source is imported. -/
namespace Coda
universe u v w

structure WitnessedDifference where
  Carrier : Type u
  relation : Carrier → Carrier → Prop
  irrefl : ∀ x, ¬ relation x x
  left : Carrier
  right : Carrier
  witness : relation left right

theorem witnessed_distinct (d : WitnessedDifference) : d.left ≠ d.right := by
  intro h
  exact d.irrefl d.left (h ▸ d.witness)

def differenceOfDetector {X Δ : Type u} (δ : X → X → Δ) (zero : Δ)
    (diagonal : ∀ x, δ x x = zero) (a b : X) (w : δ a b ≠ zero) : WitnessedDifference where
  Carrier := X
  relation := fun x y => δ x y ≠ zero
  irrefl := fun x h => h (diagonal x)
  left := a
  right := b
  witness := w

theorem detector_pair_distinct {X Δ : Type u} (δ : X → X → Δ) (zero : Δ)
    (diagonal : ∀ x, δ x x = zero) (a b : X) (w : δ a b ≠ zero) : a ≠ b :=
  witnessed_distinct (differenceOfDetector δ zero diagonal a b w)

theorem observation_equivalence {X P : Type*} (p : X → P) :
    Equivalence (fun x y => p x = p y) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

def FiberConstant {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∀ x y, p x = p y → q x = q y

def Factors {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∃ g : P → Y, ∀ x, g (p x) = q x

theorem factor_implies_constant {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} (h : Factors p q) : FiberConstant p q := by
  obtain ⟨g, hg⟩ := h
  intro x y hxy
  rw [← hg x, ← hg y, hxy]

theorem collision_obstructs_factor {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} {x y : X}
    (same : p x = p y) (different : q x ≠ q y) : ¬ Factors p q := by
  intro h
  exact different (factor_implies_constant h x y same)

noncomputable def imageFactor {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Set.range p → Y :=
  fun z => q (Classical.choose z.property)

theorem image_factor_spec {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} (h : FiberConstant p q) (x : X) :
    imageFactor p q ⟨p x, ⟨x, rfl⟩⟩ = q x := by
  apply h
  exact Classical.choose_spec (show p x ∈ Set.range p from ⟨x, rfl⟩)

theorem image_factor_iff {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) :
    (∃ g : Set.range p → Y, ∀ x, g ⟨p x, ⟨x, rfl⟩⟩ = q x) ↔
      FiberConstant p q := by
  constructor
  · rintro ⟨g, hg⟩ x y same
    have eq : (⟨p x, ⟨x, rfl⟩⟩ : Set.range p) = ⟨p y, ⟨y, rfl⟩⟩ := Subtype.ext same
    rw [← hg x, ← hg y, eq]
  · intro h
    exact ⟨imageFactor p q, image_factor_spec h⟩

theorem image_factor_unique {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) (g h : Set.range p → Y)
    (hg : ∀ x, g ⟨p x, ⟨x, rfl⟩⟩ = q x)
    (hh : ∀ x, h ⟨p x, ⟨x, rfl⟩⟩ = q x) : g = h := by
  funext z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = ⟨p x, ⟨x, rfl⟩⟩ := Subtype.ext hx.symm
  rw [hz, hg, hh]

/-- Exhaustion is relative to the full declared menu. -/
def Exhausted {A : Type u} (menu : Set A) (repairs : A → Prop) : Prop :=
  ∀ a ∈ menu, ¬ repairs a

theorem witness_refutes_exhaustion {A : Type u} {menu : Set A} {repairs : A → Prop}
    {a : A} (member : a ∈ menu) (works : repairs a) : ¬ Exhausted menu repairs := by
  intro exhausted
  exact exhausted a member works

theorem exhausted_submenu {A : Type u} {small large : Set A} {repairs : A → Prop}
    (inc : small ⊆ large) (h : Exhausted large repairs) : Exhausted small repairs := by
  intro a ha
  exact h a (inc ha)

theorem truncated_search_countermodel :
    Exhausted ({false} : Set Bool) (fun a => a = true) ∧
      ¬ Exhausted (Set.univ : Set Bool) (fun a => a = true) := by
  constructor
  · intro a ha
    have h : a = false := Set.mem_singleton_iff.mp ha
    simp [h]
  · exact witness_refutes_exhaustion (Set.mem_univ true) rfl


theorem tied_minima {A B : Type*} [Preorder B] (cost : A → B) {a b : A}
    (same : cost a = cost b) (minimal : ∀ x, cost a ≤ cost x) : ∀ x, cost b ≤ cost x := by
  intro x
  rw [← same]
  exact minimal x
end Coda



/-!
# Φ–Γ separation kernel

Logical core of the finite obstruction Φ–Γ split:

  (1) Φ₁(q) = 0  ⇒  Γ₂(q) = 0
  (2) Φ₁(q) > 0 ∧ Γ₂(q) = 0  ↔  q ∈ H¹ ∖ {0}
  (3) Γ₂(q) > 0  ⇒  Φ₁(q) > 0 ∧ q ∉ H¹

with the two nonredundancy corollaries (Γ₂ cannot separate ExactRepair from
CoherentResidual; Φ₁ cannot separate CoherentResidual from NonclosedDefect).

These follow by pure logic from the four **declared primitive** facts of the
finite obstruction complex at the quotient seam Q¹/Q² where Q² = C² / im(a₂),
captured as the fields of `FOCSep`:

* P1 `phi_pos_def`   — Φ₁ is positive-definite on Q¹ (quotient-gauge separation);
* P2 `gamma_pos_def` — the declared Q² norm is positive-definite on the quotient;
* P3 `H1_iff_ker`    — H¹ is the kernel of the induced coboundary d̄₁ : Q¹ → Q²;
* P4 `d1_zero`       — d̄₁ sends 0 to 0.

## Scope (honest)

This kernel proves the **separation/classification implications** *from* P1–P4.
It does **not** re-derive P1–P4 themselves — those are the normed-space /
quotient-gauge construction of Φ₁, Γ₂, H¹ and live outside this pure-Lean core
(the reference Python implementation `code/finite_obstruction.py` checks the
exact rational (Φ,Γ) split via linear programming certificates; cf. `finite_obstruction.py`).
Magnitudes are modeled by `Nat` because
the kernel uses only the zero/positive dichotomy (`= 0` vs `> 0`): for any
ℝ≥0-valued norm `> 0 ↔ ≠ 0`, which `Nat` captures exactly. No `Mathlib`
dependency (pure Lean 4), consistent with the `OmegaCore` library.
-/

namespace FOC.L20A

variable {Q Q2 : Type}

/-- Declared structure of the finite obstruction complex at the Q¹/Q² quotient seam.
Here `Q2` represents the stage-2 quotient space `Q₂ = C₂ / im(a₂)` on which `Γ₂`
evaluates, and `d1bar` represents the induced coboundary `d̄₁ : Q¹ → Q²` sending
`q ↦ [d₁ x]`.
The fields P1–P4 are the standard positive-definiteness / kernel facts; the
theorems below derive L20A from them. -/
structure FOCSep (Q Q2 : Type) where
  zeroQ : Q
  zeroQ2 : Q2
  /-- The induced degree-1 coboundary `d̄₁` from `Q¹` to the quotient `Q²`. -/
  d1bar : Q → Q2
  /-- Φ₁ (only the zero/positive dichotomy is used; `≥ 0` modeled by `Nat`). -/
  phi1 : Q → Nat
  /-- Γ₂ (likewise). -/
  gamma2 : Q → Nat
  /-- Membership `q ∈ H¹`. -/
  inH1 : Q → Prop
  /-- P1: Φ₁ positive-definite on Q¹ (quotient-gauge separation). -/
  phi_pos_def : ∀ q, phi1 q = 0 ↔ q = zeroQ
  /-- P2: the declared Q² norm is positive-definite (zero in quotient Q₂). -/
  gamma_pos_def : ∀ q, gamma2 q = 0 ↔ d1bar q = zeroQ2
  /-- P3: H¹ = ker d̄₁. -/
  H1_iff_ker : ∀ q, inH1 q ↔ d1bar q = zeroQ2
  /-- P4: d̄₁ 0 = 0. -/
  d1_zero : d1bar zeroQ = zeroQ2

namespace FOCSep

variable (S : FOCSep Q Q2)

/-- (1) `Φ₁(q) = 0 ⇒ Γ₂(q) = 0`. -/
theorem phi_zero_imp_gamma_zero (q : Q) (h : S.phi1 q = 0) : S.gamma2 q = 0 := by
  have hq : q = S.zeroQ := (S.phi_pos_def q).mp h
  have hd : S.d1bar q = S.zeroQ2 := by rw [hq]; exact S.d1_zero
  exact (S.gamma_pos_def q).mpr hd

/-- (2) `Φ₁(q) > 0 ∧ Γ₂(q) = 0  ↔  q ∈ H¹ ∧ q ≠ 0`. -/
theorem coherent_residual_iff (q : Q) :
    (0 < S.phi1 q ∧ S.gamma2 q = 0) ↔ (S.inH1 q ∧ q ≠ S.zeroQ) := by
  constructor
  · rintro ⟨hphi, hgam⟩
    have hne : q ≠ S.zeroQ := by
      intro hq
      have hz : S.phi1 q = 0 := (S.phi_pos_def q).mpr hq
      exact Nat.ne_of_gt hphi hz
    have hd : S.d1bar q = S.zeroQ2 := (S.gamma_pos_def q).mp hgam
    exact ⟨(S.H1_iff_ker q).mpr hd, hne⟩
  · rintro ⟨hH, hne⟩
    have hd : S.d1bar q = S.zeroQ2 := (S.H1_iff_ker q).mp hH
    have hgam : S.gamma2 q = 0 := (S.gamma_pos_def q).mpr hd
    have hphi_ne : S.phi1 q ≠ 0 := fun h0 => hne ((S.phi_pos_def q).mp h0)
    exact ⟨Nat.pos_of_ne_zero hphi_ne, hgam⟩

/-- (3) `Γ₂(q) > 0 ⇒ Φ₁(q) > 0 ∧ q ∉ H¹`. -/
theorem nonclosed_of_gamma_pos (q : Q) (h : 0 < S.gamma2 q) :
    0 < S.phi1 q ∧ ¬ S.inH1 q := by
  have hg_ne : S.gamma2 q ≠ 0 := Nat.ne_of_gt h
  have hd_ne : S.d1bar q ≠ S.zeroQ2 := fun hd => hg_ne ((S.gamma_pos_def q).mpr hd)
  have hnotH : ¬ S.inH1 q := fun hH => hd_ne ((S.H1_iff_ker q).mp hH)
  have hq_ne : q ≠ S.zeroQ := by
    intro hq; rw [hq] at hd_ne; exact hd_ne S.d1_zero
  have hphi_ne : S.phi1 q ≠ 0 := fun h0 => hq_ne ((S.phi_pos_def q).mp h0)
  exact ⟨Nat.pos_of_ne_zero hphi_ne, hnotH⟩

/-- Nonredundancy A: `Γ₂` cannot distinguish `ExactRepair` (Φ₁=0) from
`CoherentResidual` (Φ₁>0 ∧ Γ₂=0) — both have `Γ₂ = 0`. -/
theorem gamma_cannot_separate_exact_coherent_residual (q q' : Q)
    (hexact : S.phi1 q = 0) (hcoherent : 0 < S.phi1 q' ∧ S.gamma2 q' = 0) :
    S.gamma2 q = 0 ∧ S.gamma2 q' = 0 :=
  ⟨S.phi_zero_imp_gamma_zero q hexact, hcoherent.2⟩

/-- Nonredundancy B: `Φ₁` cannot distinguish `CoherentResidual` (Φ₁>0 ∧ Γ₂=0)
from `NonclosedDefect` (Γ₂>0) — both have `Φ₁ > 0`. -/
theorem phi_cannot_separate_coherent_residual_nonclosed (q q' : Q)
    (hcoherent : 0 < S.phi1 q ∧ S.gamma2 q = 0) (hnonclosed : 0 < S.gamma2 q') :
    0 < S.phi1 q ∧ 0 < S.phi1 q' :=
  ⟨hcoherent.1, (S.nonclosed_of_gamma_pos q' hnonclosed).1⟩

end FOCSep

/-! ## Non-vacuity witness

A concrete `FOCSep` is exhibited so the theorems above are not quantified over
an empty/degenerate structure (the `Prop`-field vacuity trap). The witness uses
a 3-element carrier, one element per trichotomy regime, and all four primitives
P1–P4 discharge by `decide`. -/
namespace Witness

/-- Concrete 3-class carrier, one constructor per trichotomy regime. -/
inductive Q3 where
  | qE  -- ExactRepair witness   (Φ₁ = 0)
  | qS  -- CoherentResidual      (Φ₁ > 0, Γ₂ = 0)
  | qO  -- NonclosedDefect       (Γ₂ > 0)
deriving DecidableEq

def d1bar : Q3 → Bool
  | .qE => false
  | .qS => false
  | .qO => true

def phi1 : Q3 → Nat
  | .qE => 0
  | .qS => 1
  | .qO => 1

def gamma2 : Q3 → Nat
  | .qE => 0
  | .qS => 0
  | .qO => 1

def inH1 : Q3 → Prop
  | .qE => True
  | .qS => True
  | .qO => False

/-- The witness is a genuine `FOCSep`: all four declared primitives hold. -/
def witness : FOCSep Q3 Bool where
  zeroQ := .qE
  zeroQ2 := false
  d1bar := d1bar
  phi1 := phi1
  gamma2 := gamma2
  inH1 := inH1
  phi_pos_def := by intro q; cases q <;> decide
  gamma_pos_def := by intro q; cases q <;> decide
  H1_iff_ker := by intro q; cases q <;> simp [inH1, d1bar]
  d1_zero := rfl

-- All three regimes are actually inhabited (the trichotomy is non-vacuous):
example : witness.phi1 .qE = 0 := rfl                                  -- ExactRepair
example : 0 < witness.phi1 .qS ∧ witness.gamma2 .qS = 0 := by decide   -- CoherentResidual
example : 0 < witness.gamma2 .qO := by decide                          -- NonclosedDefect

-- The proved characterizations fire on the witness:
example : witness.gamma2 .qE = 0 := witness.phi_zero_imp_gamma_zero .qE rfl
example : witness.inH1 .qS ∧ (Q3.qS ≠ Q3.qE) := (witness.coherent_residual_iff .qS).mp (by decide)
example : 0 < witness.phi1 .qO ∧ ¬ witness.inH1 .qO :=
  witness.nonclosed_of_gamma_pos .qO (by decide)

end Witness

#print axioms FOC.L20A.FOCSep.phi_zero_imp_gamma_zero
#print axioms FOC.L20A.FOCSep.coherent_residual_iff
#print axioms FOC.L20A.FOCSep.nonclosed_of_gamma_pos
#print axioms FOC.L20A.FOCSep.gamma_cannot_separate_exact_coherent_residual
#print axioms FOC.L20A.FOCSep.phi_cannot_separate_coherent_residual_nonclosed

end FOC.L20A


/-!
Primitive difference quotient kernel.

This file records the minimum data needed for the zero-difference relation,
the quotient by that relation, and the condition under which `δ` descends to
the quotient.
-/

namespace OmegaCore

universe u v w z

structure PrimitiveDifference (α : Type u) (β : Type v) where
  δ : α → α → β
  Zero : β → Prop
  zero_refl : ∀ x : α, Zero (δ x x)
  zero_symm : ∀ x y : α, Zero (δ x y) → Zero (δ y x)
  zero_trans : ∀ x y z : α, Zero (δ x y) → Zero (δ y z) → Zero (δ x z)

/-- Root P evaluation difference kernel. Under the CODA two-root doctrine, Root W designates
    witnessed irreflexive relations K = (X, R, Irr R), whereas Root P designates evaluation difference
    kernels δ and quotient defects Q^1 = C^1 / im(d_0). DifferenceKernel is the canonical Root P name. -/
abbrev DifferenceKernel := PrimitiveDifference

namespace PrimitiveDifference


variable {α : Type u} {β : Type v} {γ η : Type w} {κ : Type z}

def ZeroRel (P : PrimitiveDifference α β) (x y : α) : Prop :=
  P.Zero (P.δ x y)

theorem zeroRel_refl (P : PrimitiveDifference α β) :
    ∀ x : α, P.ZeroRel x x :=
  P.zero_refl

theorem zeroRel_symm (P : PrimitiveDifference α β) :
    ∀ {x y : α}, P.ZeroRel x y → P.ZeroRel y x :=
  fun {x y} => P.zero_symm x y

theorem zeroRel_trans (P : PrimitiveDifference α β) :
    ∀ {x y z : α}, P.ZeroRel x y → P.ZeroRel y z → P.ZeroRel x z :=
  fun {x y z} => P.zero_trans x y z

theorem zeroRel_equivalence (P : PrimitiveDifference α β) :
    Equivalence P.ZeroRel where
  refl := zeroRel_refl P
  symm := zeroRel_symm P
  trans := zeroRel_trans P

def zeroSetoid (P : PrimitiveDifference α β) : Setoid α where
  r := P.ZeroRel
  iseqv := zeroRel_equivalence P

def ResidualQuotient (P : PrimitiveDifference α β) : Type u :=
  Quotient (zeroSetoid P)

def classOf (P : PrimitiveDifference α β) (x : α) : P.ResidualQuotient :=
  Quotient.mk (zeroSetoid P) x

theorem classOf_eq_of_zero
    (P : PrimitiveDifference α β) {x y : α} (hxy : P.ZeroRel x y) :
    P.classOf x = P.classOf y :=
  Quotient.sound hxy

theorem classOf_eq_iff_zeroRel
    (P : PrimitiveDifference α β) {x y : α} :
    P.classOf x = P.classOf y ↔ P.ZeroRel x y := by
  constructor
  · exact Quotient.exact
  · exact classOf_eq_of_zero P

def DeltaCongruent (P : PrimitiveDifference α β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    P.δ x y = P.δ x' y'

def deltaFactor
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent) :
    P.ResidualQuotient → P.ResidualQuotient → β :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => P.δ x y)
    (by
      intro x y x' y' hx hy
      exact hcongr x x' y y' hx hy)

theorem deltaFactor_classOf_classOf
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (x y : α) :
    P.deltaFactor hcongr (P.classOf x) (P.classOf y) = P.δ x y := by
  rfl

theorem deltaFactor_requires_congruence
    (P : PrimitiveDifference α β)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    P.DeltaCongruent := by
  intro x x' y y' hx hy
  calc
    P.δ x y = F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = P.δ x' y' := hF x' y'

theorem deltaFactor_exists_iff_deltaCongruent
    (P : PrimitiveDifference α β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y)
      ↔ P.DeltaCongruent := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactor_requires_congruence P F hF
  · intro hcongr
    exact ⟨P.deltaFactor hcongr, deltaFactor_classOf_classOf P hcongr⟩

theorem deltaFactor_unique
    (P : PrimitiveDifference α β) (hcongr : P.DeltaCongruent)
    (F : P.ResidualQuotient → P.ResidualQuotient → β)
    (hF : ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) :
    F = P.deltaFactor hcongr := by
  funext qx qy
  refine Quotient.inductionOn₂ qx qy ?_
  intro x y
  change F (P.classOf x) (P.classOf y) =
    P.deltaFactor hcongr (P.classOf x) (P.classOf y)
  rw [hF x y, deltaFactor_classOf_classOf P hcongr x y]

theorem deltaFactor_no_factor_of_not_deltaCongruent
    (P : PrimitiveDifference α β) (hδ : ¬ P.DeltaCongruent) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  exact hδ ((deltaFactor_exists_iff_deltaCongruent P).mp h)

theorem deltaFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : P.δ x y ≠ P.δ x' y') :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → β,
        ∀ x y : α, F (P.classOf x) (P.classOf y) = P.δ x y) := by
  intro h
  have hcongr : P.DeltaCongruent :=
    (deltaFactor_exists_iff_deltaCongruent P).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def DeltaCongruentMod (P : PrimitiveDifference α β) (S : Setoid β) : Prop :=
  ∀ x x' y y' : α,
    P.ZeroRel x x' →
    P.ZeroRel y y' →
    S.r (P.δ x y) (P.δ x' y')

def deltaFactorMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) :
    P.ResidualQuotient → P.ResidualQuotient → Quotient S :=
  Quotient.lift₂
    (s₁ := zeroSetoid P)
    (s₂ := zeroSetoid P)
    (fun x y => Quotient.mk S (P.δ x y))
    (by
      intro x y x' y' hx hy
      exact Quotient.sound (hcongr x x' y y' hx hy))

theorem deltaFactorMod_classOf_classOf
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hcongr : P.DeltaCongruentMod S) (x y : α) :
    P.deltaFactorMod S hcongr (P.classOf x) (P.classOf y) =
      Quotient.mk S (P.δ x y) :=
  rfl

theorem deltaFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (S : Setoid β)
    (F : P.ResidualQuotient → P.ResidualQuotient → Quotient S)
    (hF : ∀ x y : α,
      F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) :
    P.DeltaCongruentMod S := by
  intro x x' y y' hx hy
  apply Quotient.exact
  calc
    Quotient.mk S (P.δ x y) =
        F (P.classOf x) (P.classOf y) := (hF x y).symm
    _ = F (P.classOf x') (P.classOf y') := by
      rw [classOf_eq_of_zero P hx, classOf_eq_of_zero P hy]
    _ = Quotient.mk S (P.δ x' y') := hF x' y'

theorem deltaFactorMod_exists_iff_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y))
      ↔ P.DeltaCongruentMod S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact deltaFactorMod_requires_congruence P S F hF
  · intro hcongr
    exact ⟨P.deltaFactorMod S hcongr,
      deltaFactorMod_classOf_classOf P S hcongr⟩

theorem deltaFactorMod_no_factor_of_not_deltaCongruentMod
    (P : PrimitiveDifference α β) (S : Setoid β)
    (hδ : ¬ P.DeltaCongruentMod S) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  exact hδ ((deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h)

theorem deltaFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (S : Setoid β)
    {x x' y y' : α}
    (hxx : P.ZeroRel x x') (hyy : P.ZeroRel y y')
    (hne : ¬ S.r (P.δ x y) (P.δ x' y')) :
    ¬ (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) := by
  intro h
  have hcongr : P.DeltaCongruentMod S :=
    (deltaFactorMod_exists_iff_deltaCongruentMod P S).mp h
  exact hne (hcongr x x' y y' hxx hyy)

def quotientMapOfSetoidImp
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b) :
    Quotient S → Quotient T :=
  Quotient.lift
    (fun a => Quotient.mk T a)
    (by
      intro a b hab
      exact Quotient.sound (hST a b hab))

theorem quotientMapOfSetoidImp_mk
    (S T : Setoid γ) (hST : ∀ a b : γ, S.r a b → T.r a b)
    (a : γ) :
    quotientMapOfSetoidImp S T hST (Quotient.mk S a) = Quotient.mk T a :=
  rfl

theorem deltaCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b)
    (hδ : P.DeltaCongruentMod S) :
    P.DeltaCongruentMod T := by
  intro x x' y y' hxx hyy
  exact hST (P.δ x y) (P.δ x' y') (hδ x x' y y' hxx hyy)

theorem deltaFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (S T : Setoid β)
    (hST : ∀ a b : β, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient S,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk S (P.δ x y)) →
      ∃ F : P.ResidualQuotient → P.ResidualQuotient → Quotient T,
        ∀ x y : α,
          F (P.classOf x) (P.classOf y) = Quotient.mk T (P.δ x y) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q r => quotientMapOfSetoidImp S T hST (F q r),
      by
        intro x y
        change
          quotientMapOfSetoidImp S T hST
            (F (P.classOf x) (P.classOf y)) = Quotient.mk T (P.δ x y)
        rw [hF x y]
        exact quotientMapOfSetoidImp_mk S T hST (P.δ x y)⟩

def boolAllZeroNonconstant : PrimitiveDifference Bool Bool where
  δ := fun x _ => x
  Zero := fun _ => True
  zero_refl := by
    intro x
    exact True.intro
  zero_symm := by
    intro x y hxy
    exact True.intro
  zero_trans := by
    intro x y z hxy hyz
    exact True.intro

theorem boolAllZeroNonconstant_not_deltaCongruent :
    ¬ boolAllZeroNonconstant.DeltaCongruent := by
  intro hcongr
  have htf : true = false :=
    hcongr true false false false True.intro True.intro
  cases htf

theorem boolAllZeroNonconstant_no_factorization :
    ¬ (∃ F :
          boolAllZeroNonconstant.ResidualQuotient →
          boolAllZeroNonconstant.ResidualQuotient →
          Bool,
        ∀ x y : Bool,
          F (boolAllZeroNonconstant.classOf x)
            (boolAllZeroNonconstant.classOf y) =
          boolAllZeroNonconstant.δ x y) := by
  exact deltaFactor_no_factor_of_not_deltaCongruent
    boolAllZeroNonconstant boolAllZeroNonconstant_not_deltaCongruent

def InvariantCongruent (P : PrimitiveDifference α β) (φ : α → γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → φ x = φ y

def invariantFactor
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) :
    P.ResidualQuotient → γ :=
  Quotient.lift
    (s := zeroSetoid P)
    φ
    (by
      intro x y hxy
      exact hcongr x y hxy)

theorem invariantFactor_classOf
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ) (x : α) :
    P.invariantFactor φ hcongr (P.classOf x) = φ x :=
  rfl

theorem invariantFactor_unique
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hcongr : P.InvariantCongruent φ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    F = P.invariantFactor φ hcongr := by
  funext q
  refine Quotient.inductionOn q ?_
  intro x
  change F (P.classOf x) = P.invariantFactor φ hcongr (P.classOf x)
  rw [hF x, invariantFactor_classOf P φ hcongr x]

theorem invariantFactor_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ)
    (F : P.ResidualQuotient → γ)
    (hF : ∀ x : α, F (P.classOf x) = φ x) :
    P.InvariantCongruent φ := by
  intro x y hxy
  calc
    φ x = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = φ y := hF y

theorem invariantFactor_exists_iff_invariantCongruent
    (P : PrimitiveDifference α β) (φ : α → γ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x)
      ↔ P.InvariantCongruent φ := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactor_requires_congruence P φ F hF
  · intro hcongr
    exact ⟨P.invariantFactor φ hcongr, invariantFactor_classOf P φ hcongr⟩

theorem invariantFactor_no_factor_of_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  exact hφ ((invariantFactor_exists_iff_invariantCongruent P φ).mp h)

theorem invariantFactor_no_factor_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) := by
  intro h
  have hcongr : P.InvariantCongruent φ :=
    (invariantFactor_exists_iff_invariantCongruent P φ).mp h
  exact hne (hcongr x y hxy)

theorem invariantCongruent_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    P.InvariantCongruent (fun x : α => (φ x, ψ x)) ↔
      P.InvariantCongruent φ ∧ P.InvariantCongruent ψ := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact congrArg Prod.fst (h x y hxy)
    · intro x y hxy
      exact congrArg Prod.snd (h x y hxy)
  · intro h x y hxy
    exact Prod.ext (h.1 x y hxy) (h.2 x y hxy)

theorem invariantFactor_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔ P.InvariantCongruent φ ∧ P.InvariantCongruent ψ :=
  (invariantFactor_exists_iff_invariantCongruent
    P (fun x : α => (φ x, ψ x))).trans
    (invariantCongruent_pair_iff P φ ψ)

theorem invariantFactor_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η) :
    (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → γ,
          ∀ x : α, Fφ (P.classOf x) = φ x) ∧
        (∃ Fψ : P.ResidualQuotient → η,
          ∀ x : α, Fψ (P.classOf x) = ψ x) := by
  constructor
  · intro h
    have hinv := (invariantFactor_pair_exists_iff P φ ψ).mp h
    exact
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mpr hinv.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mpr hinv.2⟩
  · intro h
    exact (invariantFactor_pair_exists_iff P φ ψ).mpr
      ⟨(invariantFactor_exists_iff_invariantCongruent P φ).mp h.1,
        (invariantFactor_exists_iff_invariantCongruent P ψ).mp h.2⟩

theorem invariantPair_no_factor_of_left_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : ¬ P.InvariantCongruent φ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactor_pair_exists_iff P φ ψ).mp h).1

theorem invariantPair_no_factor_of_right_not_invariant
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hψ : ¬ P.InvariantCongruent ψ) :
    ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactor_pair_exists_iff P φ ψ).mp h).2

theorem not_invariantCongruent_of_zeroRel_ne
    (P : PrimitiveDifference α β) (φ : α → γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : φ x ≠ φ y) :
    ¬ P.InvariantCongruent φ := by
  intro hcongr
  exact hne (hcongr x y hxy)

theorem localGreenGlobalRed_pair_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    (hψ : ¬ P.InvariantCongruent ψ) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  constructor
  · exact (invariantFactor_exists_iff_invariantCongruent P φ).mpr hφ
  · exact invariantPair_no_factor_of_right_not_invariant P φ ψ hψ

theorem localGreenGlobalRed_pair_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_obstruction P φ ψ hφ
    (not_invariantCongruent_of_zeroRel_ne P ψ hxy hne)

theorem localGreenGlobalRed_pair_witness_and_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (hφ : P.InvariantCongruent φ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ψ x ≠ ψ y) :
    φ x = φ y ∧
      (φ x, ψ x) ≠ (φ y, ψ y) ∧
      (∃ F : P.ResidualQuotient → γ,
        ∀ x : α, F (P.classOf x) = φ x) ∧
      ¬ (∃ F : P.ResidualQuotient → γ × η,
        ∀ x : α, F (P.classOf x) = (φ x, ψ x)) := by
  refine ⟨hφ x y hxy, ?_, ?_⟩
  · intro hpair
    exact hne (congrArg Prod.snd hpair)
  · exact localGreenGlobalRed_pair_obstruction_of_witness P φ ψ hφ hxy hne

def contextFingerprintPD (κ : Type z) (φ : α → γ) :
    PrimitiveDifference (κ × α) Prop where
  δ := fun x y => φ x.2 = φ y.2
  Zero := fun h => h
  zero_refl := by
    intro x
    rfl
  zero_symm := by
    intro _ _ h
    exact h.symm
  zero_trans := by
    intro _ _ _ hxy hyz
    exact hxy.trans hyz

def contextLocal (φ : α → γ) (x : κ × α) : γ :=
  φ x.2

def contextGlobal (ψ : α → η) (x : κ × α) : η :=
  ψ x.2

theorem contextFingerprint_invariant (φ : α → γ) :
    (contextFingerprintPD κ φ).InvariantCongruent
      (contextLocal (κ := κ) φ) := by
  intro _ _ h
  exact h

theorem context_witness_zero_related
    (φ : α → γ) {x y : α} (c₀ c₁ : κ) (hφxy : φ x = φ y) :
    (contextFingerprintPD κ φ).ZeroRel (c₀, x) (c₁, y) :=
  hφxy

theorem context_global_differs
    (ψ : α → η) {x y : α} (c₀ c₁ : κ) (hne : ψ x ≠ ψ y) :
    contextGlobal (κ := κ) ψ (c₀, x) ≠
      contextGlobal (κ := κ) ψ (c₁, y) :=
  hne

theorem localGreenGlobalRed_context_obstruction_of_witness
    (φ : α → γ) (ψ : α → η)
    {x y : α} (c₀ c₁ : κ)
    (hφxy : φ x = φ y) (hne : ψ x ≠ ψ y) :
    (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            contextLocal (κ := κ) φ s) ∧
      ¬ (∃ F : (contextFingerprintPD κ φ).ResidualQuotient → γ × η,
        ∀ s : κ × α,
          F ((contextFingerprintPD κ φ).classOf s) =
            (contextLocal (κ := κ) φ s, contextGlobal (κ := κ) ψ s)) := by
  exact localGreenGlobalRed_pair_obstruction_of_witness
    (contextFingerprintPD κ φ)
    (contextLocal (κ := κ) φ)
    (contextGlobal (κ := κ) ψ)
    (contextFingerprint_invariant (κ := κ) φ)
    (context_witness_zero_related (κ := κ) φ c₀ c₁ hφxy)
    (context_global_differs (κ := κ) ψ c₀ c₁ hne)

def InvariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) : Prop :=
  ∀ x y : α, P.ZeroRel x y → S.r (φ x) (φ y)

def invariantFactorMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) :
    P.ResidualQuotient → Quotient S :=
  Quotient.lift
    (s := zeroSetoid P)
    (fun x => Quotient.mk S (φ x))
    (by
      intro x y hxy
      exact Quotient.sound (hcongr x y hxy))

theorem invariantFactorMod_classOf
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hcongr : P.InvariantCongruentMod φ S) (x : α) :
    P.invariantFactorMod φ S hcongr (P.classOf x) =
      Quotient.mk S (φ x) :=
  rfl

theorem invariantFactorMod_requires_congruence
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (F : P.ResidualQuotient → Quotient S)
    (hF : ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) :
    P.InvariantCongruentMod φ S := by
  intro x y hxy
  apply Quotient.exact
  calc
    Quotient.mk S (φ x) = F (P.classOf x) := (hF x).symm
    _ = F (P.classOf y) := by
      rw [classOf_eq_of_zero P hxy]
    _ = Quotient.mk S (φ y) := hF y

theorem invariantFactorMod_exists_iff_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x))
      ↔ P.InvariantCongruentMod φ S := by
  constructor
  · intro h
    rcases h with ⟨F, hF⟩
    exact invariantFactorMod_requires_congruence P φ S F hF
  · intro hcongr
    exact ⟨P.invariantFactorMod φ S hcongr,
      invariantFactorMod_classOf P φ S hcongr⟩

theorem invariantFactorMod_no_factor_of_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  exact hφ ((invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h)

theorem invariantFactorMod_no_factor_of_zeroRel_not_rel
    (P : PrimitiveDifference α β) (φ : α → γ) (S : Setoid γ)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ S.r (φ x) (φ y)) :
    ¬ (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) := by
  intro h
  have hcongr : P.InvariantCongruentMod φ S :=
    (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h
  exact hne (hcongr x y hxy)

theorem invariantCongruentMod_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b)
    (hφ : P.InvariantCongruentMod φ S) :
    P.InvariantCongruentMod φ T := by
  intro x y hxy
  exact hST (φ x) (φ y) (hφ x y hxy)

theorem invariantFactorMod_exists_of_setoid_imp
    (P : PrimitiveDifference α β) (φ : α → γ) (S T : Setoid γ)
    (hST : ∀ a b : γ, S.r a b → T.r a b) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) →
      ∃ F : P.ResidualQuotient → Quotient T,
        ∀ x : α, F (P.classOf x) = Quotient.mk T (φ x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact
    ⟨fun q => quotientMapOfSetoidImp S T hST (F q),
      by
        intro x
        change
          quotientMapOfSetoidImp S T hST (F (P.classOf x)) =
            Quotient.mk T (φ x)
        rw [hF x]
        exact quotientMapOfSetoidImp_mk S T hST (φ x)⟩

def productSetoid (S : Setoid γ) (T : Setoid η) : Setoid (γ × η) where
  r p q := S.r p.1 q.1 ∧ T.r p.2 q.2
  iseqv := by
    constructor
    · intro p
      exact ⟨S.refl p.1, T.refl p.2⟩
    · intro p q hpq
      exact ⟨S.symm hpq.1, T.symm hpq.2⟩
    · intro p q r hpq hqr
      exact ⟨S.trans hpq.1 hqr.1, T.trans hpq.2 hqr.2⟩

theorem invariantCongruentMod_pair_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    P.InvariantCongruentMod (fun x : α => (φ x, ψ x)) (productSetoid S T)
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T := by
  constructor
  · intro h
    constructor
    · intro x y hxy
      exact (h x y hxy).1
    · intro x y hxy
      exact (h x y hxy).2
  · intro h x y hxy
    exact ⟨h.1 x y hxy, h.2 x y hxy⟩

theorem invariantFactorMod_pair_exists_iff
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔ P.InvariantCongruentMod φ S ∧ P.InvariantCongruentMod ψ T :=
  (invariantFactorMod_exists_iff_invariantCongruentMod
    P (fun x : α => (φ x, ψ x)) (productSetoid S T)).trans
    (invariantCongruentMod_pair_iff P φ ψ S T)

theorem invariantFactorMod_pair_exists_iff_component_factors
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η) :
    (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x))
      ↔
        (∃ Fφ : P.ResidualQuotient → Quotient S,
          ∀ x : α, Fφ (P.classOf x) = Quotient.mk S (φ x)) ∧
        (∃ Fψ : P.ResidualQuotient → Quotient T,
          ∀ x : α, Fψ (P.classOf x) = Quotient.mk T (ψ x)) := by
  constructor
  · intro h
    have hinv := (invariantFactorMod_pair_exists_iff P φ ψ S T).mp h
    exact
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hinv.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mpr hinv.2⟩
  · intro h
    exact (invariantFactorMod_pair_exists_iff P φ ψ S T).mpr
      ⟨(invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mp h.1,
        (invariantFactorMod_exists_iff_invariantCongruentMod P ψ T).mp h.2⟩

theorem invariantPairMod_no_factor_of_left_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : ¬ P.InvariantCongruentMod φ S) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hφ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).1

theorem invariantPairMod_no_factor_of_right_not_invariantCongruentMod
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  intro h
  exact hψ ((invariantFactorMod_pair_exists_iff P φ ψ S T).mp h).2

theorem localGreenGlobalRed_pair_mod_obstruction
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    (hψ : ¬ P.InvariantCongruentMod ψ T) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  constructor
  · exact (invariantFactorMod_exists_iff_invariantCongruentMod P φ S).mpr hφ
  · exact invariantPairMod_no_factor_of_right_not_invariantCongruentMod
      P φ ψ S T hψ

theorem localGreenGlobalRed_pair_mod_obstruction_of_witness
    (P : PrimitiveDifference α β) (φ : α → γ) (ψ : α → η)
    (S : Setoid γ) (T : Setoid η)
    (hφ : P.InvariantCongruentMod φ S)
    {x y : α} (hxy : P.ZeroRel x y) (hne : ¬ T.r (ψ x) (ψ y)) :
    (∃ F : P.ResidualQuotient → Quotient S,
        ∀ x : α, F (P.classOf x) = Quotient.mk S (φ x)) ∧
      ¬ (∃ F : P.ResidualQuotient → Quotient (productSetoid S T),
        ∀ x : α,
          F (P.classOf x) =
            Quotient.mk (productSetoid S T) (φ x, ψ x)) := by
  exact localGreenGlobalRed_pair_mod_obstruction P φ ψ S T hφ
    (by
      intro hψ
      exact hne (hψ x y hxy))

theorem boolAllZeroNonconstant_classifier_not_invariantCongruent :
    ¬ boolAllZeroNonconstant.InvariantCongruent (fun x : Bool => x) := by
  intro hcongr
  have htf : true = false :=
    hcongr true false True.intro
  cases htf

theorem boolAllZeroNonconstant_no_invariant_factorization :
    ¬ (∃ F : boolAllZeroNonconstant.ResidualQuotient → Bool,
        ∀ x : Bool,
          F (boolAllZeroNonconstant.classOf x) = x) := by
  intro h
  rcases h with ⟨F, hF⟩
  exact boolAllZeroNonconstant_classifier_not_invariantCongruent
    (invariantFactor_requires_congruence
      boolAllZeroNonconstant (fun x : Bool => x) F hF)

end PrimitiveDifference

structure QuotientCompatiblePrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  delta_congr : toPrimitiveDifference.DeltaCongruent

structure PointedPrimitiveDifference (α : Type u) (β : Type v)
    extends PrimitiveDifference α β where
  zero : α

namespace PointedPrimitiveDifference

variable {α : Type u} {β : Type v}

def zeroClass (P : PointedPrimitiveDifference α β) :
    PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference :=
  PrimitiveDifference.classOf P.toPrimitiveDifference P.zero

def IsZeroClass
    (P : PointedPrimitiveDifference α β)
    (q : PrimitiveDifference.ResidualQuotient P.toPrimitiveDifference) : Prop :=
  q = P.zeroClass

end PointedPrimitiveDifference

end OmegaCore


/-!
# Native terminal completeness, decidable kernel

A native obstruction element is either an exact repair, a closed non-exact
coherent residual, or a nonclosed defect.  Typed refusals live outside this
mathematical classifier and are emitted when the declared finite data needed to
run the classifier is absent.
-/

namespace FOC.TerminalCompleteness

variable {C0 C1 C2 : Type}

/-- Image membership predicate. -/
def InImage (f : C0 → C1) (x : C1) : Prop :=
  ∃ c0 : C0, f c0 = x

/-- Exact means membership in the declared repair image. -/
def Exact (d0 : C0 → C1) (x : C1) : Prop :=
  InImage d0 x

/-- CoherentResidual means closed but not exact. -/
def CoherentResidual (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2) (x : C1) : Prop :=
  ¬ Exact d0 x ∧ d1 x = z2

/-- NonclosedDefect means not exact and not closed. -/
def NonclosedDefect (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2) (x : C1) : Prop :=
  ¬ Exact d0 x ∧ d1 x ≠ z2

/-- The cochain condition makes exact repairs closed. -/
theorem exact_implies_closed
    (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2)
    (hcomplex : ∀ c0 : C0, d1 (d0 c0) = z2) (x : C1) :
    Exact d0 x → d1 x = z2 := by
  intro h
  rcases h with ⟨c0, rfl⟩
  exact hcomplex c0

/-- Decidable totality for the exact/coherent residual/nonclosed defect classifier. -/
theorem native_trichotomy_total_decidable
    (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2) (x : C1)
    [Decidable (Exact d0 x)] [Decidable (d1 x = z2)] :
    Exact d0 x ∨ CoherentResidual d0 d1 z2 x ∨ NonclosedDefect d0 d1 z2 x := by
  by_cases hx : Exact d0 x
  · exact Or.inl hx
  · by_cases hd : d1 x = z2
    · exact Or.inr (Or.inl ⟨hx, hd⟩)
    · exact Or.inr (Or.inr ⟨hx, hd⟩)

theorem exact_excludes_coherent_residual
    (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2) (x : C1) :
    Exact d0 x → CoherentResidual d0 d1 z2 x → False := by
  intro hx hs
  exact hs.1 hx

theorem coherent_residual_excludes_nonclosed_defect
    (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2) (x : C1) :
    CoherentResidual d0 d1 z2 x → NonclosedDefect d0 d1 z2 x → False := by
  intro hs ho
  exact ho.2 hs.2

theorem exact_excludes_nonclosed_defect
    (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2) (x : C1) :
    Exact d0 x → NonclosedDefect d0 d1 z2 x → False := by
  intro hx ho
  exact ho.1 hx

/-- Cochain coherence: exact and nonclosed are incompatible even if nonclosed is read
only through non-closure. -/
theorem exact_excludes_nonclosed
    (d0 : C0 → C1) (d1 : C1 → C2) (z2 : C2)
    (hcomplex : ∀ c0 : C0, d1 (d0 c0) = z2) (x : C1) :
    Exact d0 x → d1 x ≠ z2 → False := by
  intro hx hnonclosed
  exact hnonclosed (exact_implies_closed d0 d1 z2 hcomplex x hx)

/-- Three-tag terminal classification. -/
inductive Terminal where
  | exactRepair : Terminal
  | coherentResidual : Terminal
  | nonclosedDefect : Terminal
  deriving DecidableEq

theorem classify_unique (Tri : C1 → Terminal) (x : C1) :
    ∃ t : Terminal, Tri x = t ∧ ∀ y : Terminal, Tri x = y → y = t := by
  refine ⟨Tri x, rfl, ?_⟩
  intro y hy
  exact hy.symm

/-- A fixed classifier always lands in a unique terminal tag. -/
theorem terminal_tag_unique (Tri : C1 → Terminal) (x : C1) :
    ∃ t : Terminal,
      Tri x = t ∧ ∀ y : Terminal, Tri x = y → y = t :=
  classify_unique Tri x

#print axioms exact_implies_closed
#print axioms native_trichotomy_total_decidable
#print axioms exact_excludes_coherent_residual
#print axioms coherent_residual_excludes_nonclosed_defect
#print axioms exact_excludes_nonclosed_defect
#print axioms exact_excludes_nonclosed
#print axioms terminal_tag_unique

end FOC.TerminalCompleteness


