import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Frontier A (`TS-FRONTIER-005`): Attack on Resource-Relativity, Stochastic Quotient Kernels,
and Hidden-Memory Composition

This file is self-contained and shares the exact set-level definitions of `TS-FRONTIER-004`.
- **Sections 1–5** contain complete proofs with no `sorry` and no custom axioms.
- **Section 6** records the `anticipated_lifts` (`ASCEND-A/C`), unbound `Phi_1`/`Gamma_2`/`Xi`,
  and hidden-memory composition lifts as explicit Lean `structure` interfaces.
-/

namespace FrontierA

/-! ## Section 1: Set-Level Partial Moves & Reachable-Subset Descent (`TS-FRONTIER-004` Base) -/

structure PartialMove (X : Type*) where
  dom : Set X
  run : dom → X

def toRange {X Q : Type*} (q : X → Q) (x : X) : Set.range q :=
  ⟨q x, x, rfl⟩

def IsSaturated {X Q : Type*} (q : X → Q) (D : Set X) : Prop :=
  D = q ⁻¹' (q '' D)

theorem isSaturated_iff_fiber {X Q : Type*} (q : X → Q) (D : Set X) :
    IsSaturated q D ↔ ∀ x x' : X, q x = q x' → x ∈ D → x' ∈ D := by
  constructor
  · intro hsat x x' hq hx
    rw [hsat]
    exact ⟨x, hx, hq⟩
  · intro hfiber
    apply Set.ext
    intro x'
    constructor
    · intro hx'; exact ⟨x', hx', rfl⟩
    · intro hpre
      let ⟨x, hx, hq⟩ := hpre
      exact hfiber x x' hq hx

def FiberConstantOutput {X Q : Type*} (q : X → Q) (m : PartialMove X) : Prop :=
  ∀ (x x' : X) (hx : x ∈ m.dom) (hx' : x' ∈ m.dom),
    q x = q x' → q (m.run ⟨x, hx⟩) = q (m.run ⟨x', hx'⟩)

def FactorsThrough {X Q D : Type*} (q : X → Q) (d : X → D) : Prop :=
  ∀ x x' : X, q x = q x' → d x = d x'

structure Descends {X Q : Type*} (q : X → Q) (m : PartialMove X)
    (mbar : PartialMove (Set.range q)) : Prop where
  dom_iff : ∀ x : X, toRange q x ∈ mbar.dom ↔ x ∈ m.dom
  comm : ∀ (x : X) (hx : x ∈ m.dom),
    mbar.run ⟨toRange q x, (dom_iff x).mpr hx⟩ = toRange q (m.run ⟨x, hx⟩)

/-- Exact-domain descent directly onto `Q` (for surjective `q`). -/
structure DescendsTo {X Q : Type*} (q : X → Q) (m : PartialMove X)
    (mbar : PartialMove Q) : Prop where
  dom_iff : ∀ x : X, q x ∈ mbar.dom ↔ x ∈ m.dom
  comm : ∀ (x : X) (hx : x ∈ m.dom),
    mbar.run ⟨q x, (dom_iff x).mpr hx⟩ = q (m.run ⟨x, hx⟩)

/-- Reachable-subset descent: exact domain and output match restricted to preparable `S ⊆ X`. -/
structure DescendsOn {X Q : Type*} (q : X → Q) (S : Set X) (m : PartialMove X)
    (mbar : PartialMove Q) : Prop where
  dom_iff : ∀ x : X, x ∈ S → (q x ∈ mbar.dom ↔ x ∈ m.dom)
  comm : ∀ (x : X) (hxS : x ∈ S) (hx : x ∈ m.dom),
    mbar.run ⟨q x, (dom_iff x hxS).mpr hx⟩ = q (m.run ⟨x, hx⟩)

theorem descends_necessity {X Q : Type*} {q : X → Q} {m : PartialMove X}
    {mbar : PartialMove (Set.range q)} (h : Descends q m mbar) :
    IsSaturated q m.dom ∧ FiberConstantOutput q m := by
  constructor
  · rw [isSaturated_iff_fiber]
    intro x x' hq hx
    have htr : toRange q x = toRange q x' := Subtype.ext hq
    have hmem : toRange q x' ∈ mbar.dom := by
      rw [← htr]
      exact (h.dom_iff x).mpr hx
    exact (h.dom_iff x').mp hmem
  · intro x x' hx hx' hq
    have hsub :
        (⟨toRange q x, (h.dom_iff x).mpr hx⟩ : mbar.dom) =
          ⟨toRange q x', (h.dom_iff x').mpr hx'⟩ :=
      Subtype.ext (Subtype.ext hq)
    have heq : toRange q (m.run ⟨x, hx⟩) = toRange q (m.run ⟨x', hx'⟩) := by
      rw [← h.comm x hx, ← h.comm x' hx']
      exact congrArg mbar.run hsub
    exact congrArg Subtype.val heq


/-! ## Section 2: Finite Stochastic Partial Moves with Sink & Prepared-Fiber Kernels -/

/-- Outcome space `Q ∪ {sink}`, where `none` represents the disabled sink class. -/
abbrev Outcome (Q : Type*) : Type _ := Option Q

abbrev sink {Q : Type*} : Outcome Q := none
abbrev cls {Q : Type*} (c : Q) : Outcome Q := some c

/-- A finite stochastic partial move on `X`: enabled probability `e_x ∈ [0, 1]` and hidden-state
Markov transition kernel `p_x(y)`. -/
structure StochasticPartialMove (X : Type*) [Fintype X] where
  enabled : X → ℝ
  trans : X → X → ℝ
  enabled_nonneg : ∀ x, 0 ≤ enabled x
  enabled_le_one : ∀ x, enabled x ≤ 1
  trans_nonneg : ∀ x y, 0 ≤ trans x y
  trans_sum_one : ∀ x, ∑ y : X, trans x y = 1

/-- Enabled output mass `p_x(c) = ∑_{y : q(y) = c} p_x(y)` landing in fiber `c : Q`. -/
def fiberOutputMass {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (x : X) (c : Q) : ℝ :=
  ∑ y : X, if q y = c then K.trans x y else 0

lemma fiberOutputMass_nonneg {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (x : X) (c : Q) :
    0 ≤ fiberOutputMass q K x c :=
  Finset.sum_nonneg fun y _ => by split_ifs <;> [exact K.trans_nonneg x y; exact le_rfl]

lemma fiberOutputMass_sum_one {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (x : X) :
    ∑ c : Q, fiberOutputMass q K x c = 1 := by
  unfold fiberOutputMass
  rw [Finset.sum_comm]
  have hinner : ∀ y : X, (∑ c : Q, if q y = c then K.trans x y else 0) = K.trans x y := by
    intro y
    simp
  simp only [hinner]
  exact K.trans_sum_one x

/-- Response row `r_x(C) = e_x p_x(C) + (1 - e_x) 1_{C = sink}` on `Q ∪ {sink}`. -/
def responseRow {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (x : X) : Outcome Q → ℝ
  | none => 1 - K.enabled x
  | some c => K.enabled x * fiberOutputMass q K x c

theorem responseRow_nonneg {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (x : X) (C : Outcome Q) :
    0 ≤ responseRow q K x C := by
  cases C with
  | none =>
    simp only [responseRow]
    linarith [K.enabled_le_one x]
  | some c =>
    exact mul_nonneg (K.enabled_nonneg x) (fiberOutputMass_nonneg q K x c)

theorem responseRow_sum_one {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (x : X) :
    ∑ C : Outcome Q, responseRow q K x C = 1 := by
  rw [Fintype.sum_option]
  simp only [responseRow, ← Finset.mul_sum, fiberOutputMass_sum_one]
  ring

/-- A hidden-state probability distribution supported on the single fiber `q⁻¹(a)`. -/
structure FiberPrep {X Q : Type*} [Fintype X] (q : X → Q) (a : Q) where
  weight : X → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  support_fiber : ∀ x, q x ≠ a → weight x = 0
  sum_one : ∑ x : X, weight x = 1

/-- Point-mass hidden preparation `δ_x` supported on `x ∈ q⁻¹(a)`. -/
def pointMassPrep {X Q : Type*} [Fintype X] [DecidableEq X]
    (q : X → Q) (x : X) {a : Q} (hx : q x = a) : FiberPrep q a where
  weight y := if y = x then 1 else 0
  nonneg y := by split_ifs <;> norm_num
  support_fiber y hy := by
    split_ifs with hyx
    · subst hyx; exact absurd hx hy
    · rfl
  sum_one := by simp

/-- Prepared-fiber output distribution `P̄_μ(C) = ∑_x μ_x r_x(C)`. -/
def preparedRow {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) {a : Q} (μ : FiberPrep q a)
    (C : Outcome Q) : ℝ :=
  ∑ x : X, μ.weight x * responseRow q K x C

theorem preparedRow_nonneg {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) {a : Q} (μ : FiberPrep q a) (C : Outcome Q) :
    0 ≤ preparedRow q K μ C :=
  Finset.sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (responseRow_nonneg q K x C)

theorem preparedRow_sum_one {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) {a : Q} (μ : FiberPrep q a) :
    ∑ C : Outcome Q, preparedRow q K μ C = 1 := by
  unfold preparedRow
  rw [Finset.sum_comm]
  have hinner : ∀ x : X,
      (∑ C : Outcome Q, μ.weight x * responseRow q K x C) = μ.weight x := by
    intro x
    rw [← Finset.mul_sum, responseRow_sum_one, mul_one]
  simp only [hinner]
  exact μ.sum_one

lemma preparedRow_pointMass {X Q : Type*} [Fintype X] [DecidableEq X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (x : X) {a : Q} (hx : q x = a) (C : Outcome Q) :
    preparedRow q K (pointMassPrep q x hx) C = responseRow q K x C := by
  simp [preparedRow, pointMassPrep]


/-! ## Section 3: Affine-Span Kernel Descent Criterion & Recovery of Deterministic `(E)`/`(O)` -/

/-- A `q`-level row exists on fiber `a` independently of the allowed hidden preparations `M_a`. -/
def KernelDescendsOnFiber {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (a : Q) (M_a : Set (FiberPrep q a)) : Prop :=
  ∃ row : Outcome Q → ℝ, ∀ μ ∈ M_a, ∀ C : Outcome Q, preparedRow q K μ C = row C

/-- Uniqueness of the descended row when `M_a` is nonempty. -/
theorem kernelDescendsOnFiber_unique {X Q : Type*} [Fintype X] [DecidableEq Q]
    {q : X → Q} {K : StochasticPartialMove X} {a : Q} {M_a : Set (FiberPrep q a)}
    (hne : M_a.Nonempty) {row₁ row₂ : Outcome Q → ℝ}
    (h₁ : ∀ μ ∈ M_a, ∀ C, preparedRow q K μ C = row₁ C)
    (h₂ : ∀ μ ∈ M_a, ∀ C, preparedRow q K μ C = row₂ C) :
    row₁ = row₂ := by
  let ⟨μ, hμ⟩ := hne
  funext C
  rw [← h₁ μ hμ C, h₂ μ hμ C]

/-- **Kernel Criterion (`TS-FRONTIER-005`)**: on any nonempty preparation set `M_a`, a
preparation-independent `q`-level row exists iff `(μ - ν) · r(C) = 0` for all `μ, ν ∈ M_a`
and all `C ∈ Q ∪ {sink}`. -/
theorem kernelDescendsOnFiber_iff_diff_dot_zero {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (a : Q)
    {M_a : Set (FiberPrep q a)} (hne : M_a.Nonempty) :
    KernelDescendsOnFiber q K a M_a ↔
      ∀ μ ∈ M_a, ∀ ν ∈ M_a, ∀ C : Outcome Q,
        ∑ x : X, (μ.weight x - ν.weight x) * responseRow q K x C = 0 := by
  constructor
  · rintro ⟨row, hrow⟩ μ hμ ν hν C
    have hsub :
        (∑ x : X, (μ.weight x - ν.weight x) * responseRow q K x C) =
          preparedRow q K μ C - preparedRow q K ν C := by
      simp only [sub_mul, Finset.sum_sub_distrib, preparedRow]
    rw [hsub, hrow μ hμ C, hrow ν hν C, sub_self]
  · intro hortho
    let ⟨μ₀, hμ₀⟩ := hne
    refine ⟨preparedRow q K μ₀, fun μ hμ C => ?_⟩
    have h0 := hortho μ hμ μ₀ hμ₀ C
    have hsub :
        (∑ x : X, (μ.weight x - μ₀.weight x) * responseRow q K x C) =
          preparedRow q K μ C - preparedRow q K μ₀ C := by
      simp only [sub_mul, Finset.sum_sub_distrib, preparedRow]
    rw [hsub] at h0
    linarith

/-- Affine-span invariance: once `P̄_μ(C) = row C` on `M_a`, the same row is attained on the
entire affine span of `M_a` (`∑ c_i = 1`), and vanishes on every affine-span direction
(`∑ d_i = 0`). -/
theorem preparedRow_affine_eq {X Q : Type*} [Fintype X] [DecidableEq Q]
    {q : X → Q} {K : StochasticPartialMove X} {a : Q} {M_a : Set (FiberPrep q a)}
    {row : Outcome Q → ℝ} (hrow : ∀ μ ∈ M_a, ∀ C, preparedRow q K μ C = row C)
    {k : ℕ} (c : Fin k → ℝ) (hc : ∑ i : Fin k, c i = 1)
    (μ : Fin k → FiberPrep q a) (hμ : ∀ i, μ i ∈ M_a) (C : Outcome Q) :
    ∑ x : X, (∑ i : Fin k, c i * (μ i).weight x) * responseRow q K x C = row C := by
  calc
    ∑ x : X, (∑ i : Fin k, c i * (μ i).weight x) * responseRow q K x C
      = ∑ x : X, ∑ i : Fin k, c i * ((μ i).weight x * responseRow q K x C) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin k, ∑ x : X, c i * ((μ i).weight x * responseRow q K x C) :=
          Finset.sum_comm
    _ = ∑ i : Fin k, c i * preparedRow q K (μ i) C := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; rfl
    _ = ∑ i : Fin k, c i * row C :=
          Finset.sum_congr rfl fun i _ => by rw [hrow (μ i) (hμ i) C]
    _ = (∑ i : Fin k, c i) * row C := (Finset.sum_mul _ _ _).symm
    _ = row C := by rw [hc, one_mul]

theorem affine_tangent_dot_zero {X Q : Type*} [Fintype X] [DecidableEq Q]
    {q : X → Q} {K : StochasticPartialMove X} {a : Q} {M_a : Set (FiberPrep q a)}
    {row : Outcome Q → ℝ} (hrow : ∀ μ ∈ M_a, ∀ C, preparedRow q K μ C = row C)
    {k : ℕ} (d : Fin k → ℝ) (hd : ∑ i : Fin k, d i = 0)
    (μ : Fin k → FiberPrep q a) (hμ : ∀ i, μ i ∈ M_a) (C : Outcome Q) :
    ∑ x : X, (∑ i : Fin k, d i * (μ i).weight x) * responseRow q K x C = 0 := by
  calc
    ∑ x : X, (∑ i : Fin k, d i * (μ i).weight x) * responseRow q K x C
      = ∑ x : X, ∑ i : Fin k, d i * ((μ i).weight x * responseRow q K x C) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin k, ∑ x : X, d i * ((μ i).weight x * responseRow q K x C) :=
          Finset.sum_comm
    _ = ∑ i : Fin k, d i * preparedRow q K (μ i) C := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]; rfl
    _ = ∑ i : Fin k, d i * row C :=
          Finset.sum_congr rfl fun i _ => by rw [hrow (μ i) (hμ i) C]
    _ = (∑ i : Fin k, d i) * row C := (Finset.sum_mul _ _ _).symm
    _ = 0 := by rw [hd, zero_mul]

/-- Affine-span obstruction certificate: failure of kernel descent on fiber `a` is certified
by `μ, ν ∈ M_a` and `C ∈ Q ∪ {sink}` with `(μ - ν) · r(C) ≠ 0`. -/
theorem not_kernelDescendsOnFiber_iff {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (a : Q)
    {M_a : Set (FiberPrep q a)} (hne : M_a.Nonempty) :
    ¬ KernelDescendsOnFiber q K a M_a ↔
      ∃ μ ∈ M_a, ∃ ν ∈ M_a, ∃ C : Outcome Q,
        ∑ x : X, (μ.weight x - ν.weight x) * responseRow q K x C ≠ 0 := by
  rw [kernelDescendsOnFiber_iff_diff_dot_zero q K a hne]
  push_neg
  rfl

/-- If `M_a` contains all point-mass preparations on fiber `a`, preparation independence is
equivalent to `r_x(C)` being constant across the fiber `q⁻¹(a)`. -/
theorem kernelDescends_pointMass_iff_fiberConstant
    {X Q : Type*} [Fintype X] [DecidableEq X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (a : Q)
    (M_a : Set (FiberPrep q a))
    (hpm : ∀ (x : X) (hx : q x = a), pointMassPrep q x hx ∈ M_a) :
    (∀ μ ∈ M_a, ∀ ν ∈ M_a, ∀ C : Outcome Q,
      ∑ x : X, (μ.weight x - ν.weight x) * responseRow q K x C = 0) ↔
    (∀ x x' : X, q x = a → q x' = a → ∀ C : Outcome Q,
      responseRow q K x C = responseRow q K x' C) := by
  constructor
  · intro hortho x x' hx hx' C
    have h0 := hortho (pointMassPrep q x hx) (hpm x hx) (pointMassPrep q x' hx') (hpm x' hx') C
    have hsub :
        (∑ y : X, ((pointMassPrep q x hx).weight y - (pointMassPrep q x' hx').weight y) *
          responseRow q K y C) =
        preparedRow q K (pointMassPrep q x hx) C - preparedRow q K (pointMassPrep q x' hx') C := by
      simp only [sub_mul, Finset.sum_sub_distrib, preparedRow]
    rw [hsub, preparedRow_pointMass, preparedRow_pointMass] at h0
    linarith
  · intro hconst μ _ ν _ C
    have hsub :
        (∑ x : X, (μ.weight x - ν.weight x) * responseRow q K x C) =
          preparedRow q K μ C - preparedRow q K ν C := by
      simp only [sub_mul, Finset.sum_sub_distrib, preparedRow]
    rw [hsub]
    have hnonempty : ∃ x₀ : X, q x₀ = a := by
      by_contra hno
      push_neg at hno
      have hzero : ∑ x : X, μ.weight x = 0 :=
        Finset.sum_eq_zero fun x _ => μ.support_fiber x (hno x)
      linarith [μ.sum_one]
    let ⟨x₀, hx₀⟩ := hnonempty
    have hprep : ∀ (η : FiberPrep q a), preparedRow q K η C = responseRow q K x₀ C := by
      intro η
      unfold preparedRow
      have hterm : ∀ x : X,
          η.weight x * responseRow q K x C = η.weight x * responseRow q K x₀ C := by
        intro x
        by_cases hx : q x = a
        · rw [hconst x x₀ hx hx₀ C]
        · rw [η.support_fiber x hx, zero_mul, zero_mul]
      calc
        ∑ x : X, η.weight x * responseRow q K x C
          = ∑ x : X, η.weight x * responseRow q K x₀ C := Finset.sum_congr rfl fun x _ => hterm x
        _ = (∑ x : X, η.weight x) * responseRow q K x₀ C := (Finset.sum_mul _ _ _).symm
        _ = responseRow q K x₀ C := by rw [η.sum_one, one_mul]
    rw [hprep μ, hprep ν, sub_self]

/-- Canonical embedding of a deterministic partial move `m : PartialMove X` into a finite
stochastic partial move (`e_x = 1_{x ∈ D_m}`, `p_x = δ_{m(x)}`). -/
noncomputable def ofPartialMove {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (m : PartialMove X) : StochasticPartialMove X where
  enabled x := by classical exact if x ∈ m.dom then 1 else 0
  trans x y := by
    classical
    exact if hx : x ∈ m.dom then (if y = m.run ⟨x, hx⟩ then 1 else 0)
      else (if y = Classical.arbitrary X then 1 else 0)
  enabled_nonneg x := by classical split_ifs <;> norm_num
  enabled_le_one x := by classical split_ifs <;> norm_num
  trans_nonneg x y := by classical split_ifs <;> norm_num
  trans_sum_one x := by
    classical
    by_cases hx : x ∈ m.dom
    · simp [hx]
    · simp [hx]

lemma responseRow_ofPartialMove_sink_mem {X Q : Type*} [Fintype X] [DecidableEq X] [DecidableEq Q]
    [Nonempty X] (q : X → Q) (m : PartialMove X) {x : X} (hx : x ∈ m.dom) :
    responseRow q (ofPartialMove m) x none = 0 := by
  classical
  simp [responseRow, ofPartialMove, hx]

lemma responseRow_ofPartialMove_sink_not_mem {X Q : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq Q] [Nonempty X] (q : X → Q) (m : PartialMove X) {x : X} (hx : x ∉ m.dom) :
    responseRow q (ofPartialMove m) x none = 1 := by
  classical
  simp [responseRow, ofPartialMove, hx]

lemma responseRow_ofPartialMove_cls_mem {X Q : Type*} [Fintype X] [DecidableEq X] [DecidableEq Q]
    [Nonempty X] (q : X → Q) (m : PartialMove X) {x : X} (hx : x ∈ m.dom) (c : Q) :
    responseRow q (ofPartialMove m) x (some c) = if q (m.run ⟨x, hx⟩) = c then 1 else 0 := by
  classical
  simp only [responseRow, fiberOutputMass, ofPartialMove, dif_pos hx, if_pos hx, one_mul]
  have hterm : ∀ y : X,
      (if q y = c then (if y = m.run ⟨x, hx⟩ then (1 : ℝ) else 0) else 0) =
      if y = m.run ⟨x, hx⟩ then (if q (m.run ⟨x, hx⟩) = c then 1 else 0) else 0 := by
    intro y
    by_cases hy : y = m.run ⟨x, hx⟩
    · subst hy; simp
    · simp [hy]
  simp [hterm]

lemma responseRow_ofPartialMove_cls_not_mem {X Q : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq Q] [Nonempty X] (q : X → Q) (m : PartialMove X) {x : X} (hx : x ∉ m.dom) (c : Q) :
    responseRow q (ofPartialMove m) x (some c) = 0 := by
  classical
  simp [responseRow, ofPartialMove, hx]

/-- **Exact Recovery of `TS-FRONTIER-004` (`TS-FRONTIER-005`)**: for deterministic `ofPartialMove m`,
fiber-constancy of `r_x(C)` (i.e., point-mass kernel descent) is equivalent to exact `(E)` domain
saturation plus `(O)` fiber-constant output. -/
theorem deterministic_pointMass_iff_E_and_O
    {X Q : Type*} [Fintype X] [DecidableEq X] [DecidableEq Q] [Nonempty X]
    (q : X → Q) (m : PartialMove X) :
    (∀ x x' : X, q x = q x' → ∀ C : Outcome Q,
      responseRow q (ofPartialMove m) x C = responseRow q (ofPartialMove m) x' C) ↔
    (IsSaturated q m.dom ∧ FiberConstantOutput q m) := by
  constructor
  · intro hconst
    constructor
    · rw [isSaturated_iff_fiber]
      intro x x' hq hx
      by_contra hx'
      have hsink := hconst x x' hq none
      rw [responseRow_ofPartialMove_sink_mem q m hx,
        responseRow_ofPartialMove_sink_not_mem q m hx'] at hsink
      norm_num at hsink
    · intro x x' hx hx' hq
      have hcls := hconst x x' hq (some (q (m.run ⟨x, hx⟩)))
      rw [responseRow_ofPartialMove_cls_mem q m hx,
        responseRow_ofPartialMove_cls_mem q m hx', if_pos rfl] at hcls
      by_contra hne
      rw [if_neg (Ne.symm hne)] at hcls
      norm_num at hcls
  · rintro ⟨hE, hO⟩ x x' hq C
    have hdom : x ∈ m.dom ↔ x' ∈ m.dom :=
      ⟨(isSaturated_iff_fiber q m.dom).mp hE x x' hq,
       (isSaturated_iff_fiber q m.dom).mp hE x' x hq.symm⟩
    by_cases hx : x ∈ m.dom
    · have hx' : x' ∈ m.dom := hdom.mp hx
      cases C with
      | none =>
        rw [responseRow_ofPartialMove_sink_mem q m hx,
          responseRow_ofPartialMove_sink_mem q m hx']
      | some c =>
        rw [responseRow_ofPartialMove_cls_mem q m hx c,
          responseRow_ofPartialMove_cls_mem q m hx' c, hO x x' hx hx' hq]
    · have hx' : x' ∉ m.dom := fun h => hx (hdom.mpr h)
      cases C with
      | none =>
        rw [responseRow_ofPartialMove_sink_not_mem q m hx,
          responseRow_ofPartialMove_sink_not_mem q m hx']
      | some c =>
        rw [responseRow_ofPartialMove_cls_not_mem q m hx c,
          responseRow_ofPartialMove_cls_not_mem q m hx' c]


/-! ## Section 4: Reset Markov Composition vs. No-Reset Hidden-Memory Evolution -/

/-- Prepared-fiber `q`-level Markov kernel `P̄` on `Q ∪ {sink}` (with absorbing sink). -/
def preparedKernel {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (μ : ∀ a : Q, FiberPrep q a) :
    Outcome Q → Outcome Q → ℝ
  | none, none => 1
  | none, some _ => 0
  | some a, C => preparedRow q K (μ a) C

theorem preparedKernel_nonneg {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (μ : ∀ a : Q, FiberPrep q a)
    (A C : Outcome Q) :
    0 ≤ preparedKernel q K μ A C := by
  cases A with
  | none => cases C <;> simp [preparedKernel]
  | some a => exact preparedRow_nonneg q K (μ a) C

theorem preparedKernel_sum_one {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (μ : ∀ a : Q, FiberPrep q a) (A : Outcome Q) :
    ∑ C : Outcome Q, preparedKernel q K μ A C = 1 := by
  cases A with
  | none =>
    rw [Fintype.sum_option]
    simp [preparedKernel]
  | some a =>
    exact preparedRow_sum_one q K (μ a)

/-- Two-step Markov composition `(P₁ · P₂)(A, C) = ∑_B P₁(A, B) P₂(B, C)` (requires reset to
`μ_B` after step 1 when applied to `preparedKernel`). -/
def markovComp {Ω : Type*} [Fintype Ω] (P₁ P₂ : Ω → Ω → ℝ) (A C : Ω) : ℝ :=
  ∑ B : Ω, P₁ A B * P₂ B C

/-- Step-1 hidden-state probability mass `P(X₁ = y | X₀ ~ μ)` without resetting. -/
def step1HiddenMass {X Q : Type*} [Fintype X]
    {q : X → Q} (K : StochasticPartialMove X) {a : Q} (μ : FiberPrep q a) (y : X) : ℝ :=
  ∑ x : X, μ.weight x * (K.enabled x * K.trans x y)

/-- Two-step no-reset hidden-memory probability `P(q(X₂) = c | X₀ ~ μ)` of landing in fiber `c`. -/
def noResetTwoStepFiber {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) {a : Q} (μ : FiberPrep q a) (c : Q) : ℝ :=
  ∑ x : X, ∑ y : X, ∑ z : X,
    if q z = c then μ.weight x * (K.enabled x * K.trans x y) * (K.enabled y * K.trans y z)
    else 0

/-- Two-step no-reset pathwise joint probability `P(q(X₁) = b ∧ q(X₂) = c | X₀ ~ μ)`. -/
def noResetPathProb {X Q : Type*} [Fintype X] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) {a : Q} (μ : FiberPrep q a) (b c : Q) : ℝ :=
  ∑ x : X, ∑ y : X, ∑ z : X,
    if q y = b ∧ q z = c then
      μ.weight x * (K.enabled x * K.trans x y) * (K.enabled y * K.trans y z)
    else 0

lemma preparedRow_eq_responseRow_of_fiberConstant {X Q : Type*} [Fintype X] [DecidableEq Q]
    {q : X → Q} {K : StochasticPartialMove X}
    (hconst : ∀ y y' : X, q y = q y' → ∀ C : Outcome Q,
      responseRow q K y C = responseRow q K y' C)
    {b : Q} (μ : FiberPrep q b) {y : X} (hy : q y = b) (C : Outcome Q) :
    preparedRow q K μ C = responseRow q K y C := by
  unfold preparedRow
  have hterm : ∀ x : X, μ.weight x * responseRow q K x C = μ.weight x * responseRow q K y C := by
    intro x
    by_cases hx : q x = b
    · rw [hconst x y (hx.trans hy.symm) C]
    · rw [μ.support_fiber x hx, zero_mul, zero_mul]
  calc
    ∑ x : X, μ.weight x * responseRow q K x C
      = ∑ x : X, μ.weight x * responseRow q K y C := Finset.sum_congr rfl fun x _ => hterm x
    _ = (∑ x : X, μ.weight x) * responseRow q K y C := (Finset.sum_mul _ _ _).symm
    _ = responseRow q K y C := by rw [μ.sum_one, one_mul]

/-- **Positive Composition Theorem**: if `r_y(C)` is fiber-constant on every `q`-fiber
(equivalently, full point-mass kernel descent holds), then no-reset 2-step hidden evolution
agrees identically with Markov composition `P̄²` without needing a hidden reset. -/
theorem noResetTwoStepFiber_eq_markovComp_of_fiberConstant
    {X Q : Type*} [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (μ_fam : ∀ b : Q, FiberPrep q b)
    (hconst : ∀ y y' : X, q y = q y' → ∀ C : Outcome Q,
      responseRow q K y C = responseRow q K y' C)
    (a c : Q) :
    noResetTwoStepFiber q K (μ_fam a) c =
      markovComp (preparedKernel q K μ_fam) (preparedKernel q K μ_fam) (some a) (some c) := by
  unfold noResetTwoStepFiber markovComp
  rw [Fintype.sum_option]
  simp only [preparedKernel, mul_zero, zero_add]
  have hinner_z : ∀ x y : X,
      (∑ z : X, if q z = c then
          (μ_fam a).weight x * (K.enabled x * K.trans x y) * (K.enabled y * K.trans y z)
        else 0) =
      (μ_fam a).weight x * (K.enabled x * K.trans x y) *
        preparedRow q K (μ_fam (q y)) (some c) := by
    intro x y
    have hfactor : ∀ z : X,
        (if q z = c then
            (μ_fam a).weight x * (K.enabled x * K.trans x y) * (K.enabled y * K.trans y z)
          else 0) =
        ((μ_fam a).weight x * (K.enabled x * K.trans x y) * K.enabled y) *
          (if q z = c then K.trans y z else 0) := by
      intro z; split_ifs <;> ring
    simp only [hfactor, ← Finset.mul_sum]
    have hr : K.enabled y * (∑ z : X, if q z = c then K.trans y z else 0) =
        preparedRow q K (μ_fam (q y)) (some c) := by
      rw [preparedRow_eq_responseRow_of_fiberConstant hconst (μ_fam (q y)) rfl (some c)]
      rfl
    calc
      (μ_fam a).weight x * (K.enabled x * K.trans x y) * K.enabled y *
          (∑ z : X, if q z = c then K.trans y z else 0)
        = (μ_fam a).weight x * (K.enabled x * K.trans x y) *
            (K.enabled y * (∑ z : X, if q z = c then K.trans y z else 0)) := by ring
      _ = (μ_fam a).weight x * (K.enabled x * K.trans x y) *
            preparedRow q K (μ_fam (q y)) (some c) := by rw [hr]
  simp only [hinner_z]
  have hsplit_y : ∀ x : X,
      (∑ y : X, (μ_fam a).weight x * (K.enabled x * K.trans x y) *
          preparedRow q K (μ_fam (q y)) (some c)) =
      ∑ b : Q, (μ_fam a).weight x * responseRow q K x (some b) *
          preparedRow q K (μ_fam b) (some c) := by
    intro x
    have hpart : ∀ y : X,
        (μ_fam a).weight x * (K.enabled x * K.trans x y) *
            preparedRow q K (μ_fam (q y)) (some c) =
        ∑ b : Q, if q y = b then
            (μ_fam a).weight x * (K.enabled x * K.trans x y) *
              preparedRow q K (μ_fam b) (some c)
          else 0 := by
      intro y
      have hite : ∀ b : Q,
          (if q y = b then
              (μ_fam a).weight x * (K.enabled x * K.trans x y) *
                preparedRow q K (μ_fam b) (some c)
            else 0) =
          if q y = b then
              (μ_fam a).weight x * (K.enabled x * K.trans x y) *
                preparedRow q K (μ_fam (q y)) (some c)
            else 0 := by
        intro b; split_ifs with h <;> [rw [← h]; rfl]
      simp [hite]
    simp only [hpart]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hpull : ∀ y : X,
        (if q y = b then
            (μ_fam a).weight x * (K.enabled x * K.trans x y) *
              preparedRow q K (μ_fam b) (some c)
          else 0) =
        ((μ_fam a).weight x * K.enabled x * preparedRow q K (μ_fam b) (some c)) *
          (if q y = b then K.trans x y else 0) := by
      intro y; split_ifs <;> ring
    simp only [hpull, ← Finset.mul_sum, responseRow, fiberOutputMass]
    ring
  simp only [hsplit_y]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul]
  rfl


/-! ## Section 5: Concrete Finite Witnesses of `TS-FRONTIER-005` -/

/-- Two-class quotient codomain `Q = {A, B}`. -/
inductive Q2
  | A
  | B
  deriving DecidableEq

instance : Fintype Q2 where
  elems := {Q2.A, Q2.B}
  complete x := by cases x <;> simp

private lemma sum_Q2 {M : Type*} [AddCommMonoid M] (f : Q2 → M) :
    ∑ a : Q2, f a = f .A + f .B := by
  change ({Q2.A, Q2.B} : Finset Q2).sum f = f .A + f .B
  rw [Finset.sum_pair (by decide : Q2.A ≠ Q2.B)]

private lemma fin3_01 : (0 : Fin 3) ≠ 1 := by decide
private lemma fin3_02 : (0 : Fin 3) ≠ 2 := by decide
private lemma fin3_10 : (1 : Fin 3) ≠ 0 := by decide
private lemma fin3_12 : (1 : Fin 3) ≠ 2 := by decide
private lemma fin3_20 : (2 : Fin 3) ≠ 0 := by decide
private lemma fin3_21 : (2 : Fin 3) ≠ 1 := by decide

/-- Quotient map `q3 : Fin 3 → Q2` with `q3(0) = q3(1) = A`, `q3(2) = B`. -/
def q3 : Fin 3 → Q2
  | ⟨0, _⟩ => .A
  | ⟨1, _⟩ => .A
  | ⟨2, _⟩ => .B

@[simp] lemma q3_0 : q3 0 = .A := rfl
@[simp] lemma q3_1 : q3 1 = .A := rfl
@[simp] lemma q3_2 : q3 2 = .B := rfl

/-- Reachable / preparable subset `S = {0, 2} ⊆ Fin 3`. -/
def S3 : Set (Fin 3) := {0, 2}

/-- Quotient-level swap move `A ↦ B, B ↦ A` (total on `Q2`). -/
def mbarSwap : PartialMove Q2 where
  dom := Set.univ
  run := fun y => match y.val with | .A => .B | .B => .A

/-- Quotient-level identity move `A ↦ A, B ↦ B` (total on `Q2`). -/
def mbarId : PartialMove Q2 where
  dom := Set.univ
  run := fun y => y.val

lemma mbarId_ne_mbarSwap : mbarId ≠ mbarSwap := by
  intro h
  have hrun : mbarId.run ⟨.A, trivial⟩ = mbarSwap.run ⟨.A, trivial⟩ := by
    rw [h]
  simp [mbarId, mbarSwap] at hrun

/-! ### 5.1 Enabledness Counterexample: `m_E` vs. `m_F` -/

/-- `m_E`: `D = {0, 2}`, `m_E(0) = 2`, `m_E(2) = 0`. -/
def m_E : PartialMove (Fin 3) where
  dom := {0, 2}
  run := fun x => if x.val = 0 then 2 else 0

/-- `m_F`: `D = univ`, `m_F(0) = 2`, `m_F(1) = 2`, `m_F(2) = 0`. -/
def m_F : PartialMove (Fin 3) where
  dom := Set.univ
  run := fun x => if x.val = 2 then 0 else 2

/-- `m_H`: `D = univ`, `m_H(0) = 0`, `m_H(1) = 2`, `m_H(2) = 2`. -/
def m_H : PartialMove (Fin 3) where
  dom := Set.univ
  run := fun x => if x.val = 0 then 0 else 2

theorem m_E_descendsOn_S3 : DescendsOn q3 S3 m_E mbarSwap where
  dom_iff x hxS := by
    simp only [mbarSwap, Set.mem_univ, true_iff]
    exact hxS
  comm x hxS hx := by
    simp only [S3, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
    cases hxS with
    | inl h0 => subst h0; rfl
    | inr h2 => subst h2; rfl

theorem m_F_descendsTo_mbarSwap : DescendsTo q3 m_F mbarSwap where
  dom_iff _ := Iff.rfl
  comm x _ := by
    fin_cases x <;> rfl

theorem m_F_descendsOn_S3 : DescendsOn q3 S3 m_F mbarSwap where
  dom_iff _ _ := Iff.rfl
  comm x _ hx := m_F_descendsTo_mbarSwap.comm x hx

theorem m_F_saturated_and_output :
    IsSaturated q3 m_F.dom ∧ FiberConstantOutput q3 m_F := by
  refine ⟨(isSaturated_iff_fiber q3 m_F.dom).mpr fun _ _ _ _ => trivial, ?_⟩
  intro x x' _ _ hq
  fin_cases x <;> fin_cases x' <;> simp_all [m_F]

theorem m_E_not_saturated : ¬ IsSaturated q3 m_E.dom := by
  intro hsat
  have h1 : (1 : Fin 3) ∈ m_E.dom :=
    (isSaturated_iff_fiber q3 m_E.dom).mp hsat 0 1 rfl (by simp [m_E])
  simp only [m_E, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
  cases h1 with
  | inl h => exact fin3_10 h
  | inr h => exact fin3_12 h

theorem m_E_no_full_descent : ¬ ∃ mbar : PartialMove (Set.range q3), Descends q3 m_E mbar := by
  rintro ⟨mbar, h⟩
  exact m_E_not_saturated (descends_necessity h).1

/-- **Enabledness Rivalry Witness (`TS-FRONTIER-005`)**: `m_E` and `m_F` share `q3`, `d = q3`,
and identical reachable descendant `mbarSwap` on `S3 = {0, 2}`, yet `m_F` satisfies full `(E),(O)`
while `m_E` fails `(E)` and has no full-fiber descendant. -/
theorem enabledness_rivalry_witness :
    FactorsThrough q3 q3 ∧
    DescendsOn q3 S3 m_E mbarSwap ∧
    DescendsOn q3 S3 m_F mbarSwap ∧
    (IsSaturated q3 m_F.dom ∧ FiberConstantOutput q3 m_F) ∧
    ¬ IsSaturated q3 m_E.dom ∧
    ¬ ∃ mbar, Descends q3 m_E mbar :=
  ⟨fun _ _ h => h, m_E_descendsOn_S3, m_F_descendsOn_S3,
   m_F_saturated_and_output, m_E_not_saturated, m_E_no_full_descent⟩

/-! ### 5.2 Result Counterexample: `m_H` vs. `m_F` -/

theorem m_H_descendsOn_S3 : DescendsOn q3 S3 m_H mbarId where
  dom_iff _ _ := Iff.rfl
  comm x hxS _ := by
    simp only [S3, Set.mem_insert_iff, Set.mem_singleton_iff] at hxS
    cases hxS with
    | inl h0 => subst h0; rfl
    | inr h2 => subst h2; rfl

theorem m_H_saturated : IsSaturated q3 m_H.dom :=
  (isSaturated_iff_fiber q3 m_H.dom).mpr fun _ _ _ _ => trivial

theorem m_H_not_fiberConstantOutput : ¬ FiberConstantOutput q3 m_H := by
  intro hO
  have h := hO 0 1 trivial trivial rfl
  simp [m_H] at h

theorem m_H_no_full_descent : ¬ ∃ mbar : PartialMove (Set.range q3), Descends q3 m_H mbar := by
  rintro ⟨mbar, h⟩
  exact m_H_not_fiberConstantOutput (descends_necessity h).2

/-- **Result Rivalry Witness (`TS-FRONTIER-005`)**: `m_H` and `m_F` share `q3`, `d = q3`, and
identical full domain `Set.univ`, yet `m_H` fails `(O)` and yields a DIFFERENT reachable
descendant `mbarId ≠ mbarSwap` on `S3`. -/
theorem result_rivalry_witness :
    m_H.dom = m_F.dom ∧
    IsSaturated q3 m_H.dom ∧
    ¬ FiberConstantOutput q3 m_H ∧
    ¬ ∃ mbar, Descends q3 m_H mbar ∧
    DescendsOn q3 S3 m_H mbarId ∧
    DescendsOn q3 S3 m_F mbarSwap ∧
    mbarId ≠ mbarSwap :=
  ⟨rfl, m_H_saturated, m_H_not_fiberConstantOutput, m_H_no_full_descent,
   m_H_descendsOn_S3, m_F_descendsOn_S3, mbarId_ne_mbarSwap⟩

/-! ### 5.3 Stochastic Hidden-Variable Rival, Non-Uniqueness, and Hidden-Memory Failure -/

/-- Underlying deterministic transition function of `m_H`: `0 ↦ 0`, `1 ↦ 2`, `2 ↦ 2`. -/
def mH_fn : Fin 3 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 2

@[simp] lemma mH_fn_0 : mH_fn 0 = 0 := rfl
@[simp] lemma mH_fn_1 : mH_fn 1 = 2 := rfl
@[simp] lemma mH_fn_2 : mH_fn 2 = 2 := rfl

/-- Deterministic Markov kernel representation `K_H` of `m_H`. -/
def K_H : StochasticPartialMove (Fin 3) where
  enabled _ := 1
  trans x y := if y = mH_fn x then 1 else 0
  enabled_nonneg _ := by norm_num
  enabled_le_one _ := by norm_num
  trans_nonneg _ _ := by split_ifs <;> norm_num
  trans_sum_one _ := by simp

/-- Distinct hidden move `m_H_swap`: `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 2` (swapped on fiber `A`). -/
def mHSwap_fn : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2

@[simp] lemma mHSwap_fn_0 : mHSwap_fn 0 = 2 := rfl
@[simp] lemma mHSwap_fn_1 : mHSwap_fn 1 = 0 := rfl
@[simp] lemma mHSwap_fn_2 : mHSwap_fn 2 = 2 := rfl

def K_H_swap : StochasticPartialMove (Fin 3) where
  enabled _ := 1
  trans x y := if y = mHSwap_fn x then 1 else 0
  enabled_nonneg _ := by norm_num
  enabled_le_one _ := by norm_num
  trans_nonneg _ _ := by split_ifs <;> norm_num
  trans_sum_one _ := by simp

/-- Fixed hidden preparation `μ_A = (1/2, 1/2, 0)` on fiber `q3⁻¹(A) = {0, 1}`. -/
def muAWeight : Fin 3 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 1 / 2
  | ⟨2, _⟩ => 0

@[simp] lemma muAWeight_0 : muAWeight 0 = 1 / 2 := rfl
@[simp] lemma muAWeight_1 : muAWeight 1 = 1 / 2 := rfl
@[simp] lemma muAWeight_2 : muAWeight 2 = 0 := rfl

def muA : FiberPrep q3 .A where
  weight := muAWeight
  nonneg x := by fin_cases x <;> simp <;> norm_num
  support_fiber x hx := by fin_cases x <;> simp_all
  sum_one := by rw [Fin.sum_univ_three]; simp; norm_num

/-- Fixed hidden preparation `μ_B = (0, 0, 1)` on fiber `q3⁻¹(B) = {2}`. -/
def muBWeight : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

@[simp] lemma muBWeight_0 : muBWeight 0 = 0 := rfl
@[simp] lemma muBWeight_1 : muBWeight 1 = 0 := rfl
@[simp] lemma muBWeight_2 : muBWeight 2 = 1 := rfl

def muB : FiberPrep q3 .B where
  weight := muBWeight
  nonneg x := by fin_cases x <;> simp <;> norm_num
  support_fiber x hx := by fin_cases x <;> simp_all
  sum_one := by rw [Fin.sum_univ_three]; simp

def muFam : ∀ a : Q2, FiberPrep q3 a
  | .A => muA
  | .B => muB

/-- Declared singleton preparation sets `M_A = {μ_A}`, `M_B = {μ_B}`. -/
def fixedM : ∀ a : Q2, Set (FiberPrep q3 a)
  | .A => {muA}
  | .B => {muB}

/-- Prepared-fiber `q`-level Markov kernel `P̄_H` induced by `K_H` and `muFam`. -/
def Pbar_H : Outcome Q2 → Outcome Q2 → ℝ :=
  preparedKernel q3 K_H muFam

private lemma responseRow_KH_0_A : responseRow q3 K_H 0 (some .A) = 1 := by
  simp [responseRow, fiberOutputMass, K_H, Fin.sum_univ_three, fin3_10, fin3_20]

private lemma responseRow_KH_1_A : responseRow q3 K_H 1 (some .A) = 0 := by
  simp [responseRow, fiberOutputMass, K_H, Fin.sum_univ_three, fin3_02, fin3_12]

private lemma responseRow_KH_2_A : responseRow q3 K_H 2 (some .A) = 0 := by
  simp [responseRow, fiberOutputMass, K_H, Fin.sum_univ_three, fin3_02, fin3_12]

private lemma responseRow_KH_0_B : responseRow q3 K_H 0 (some .B) = 0 := by
  simp [responseRow, fiberOutputMass, K_H, Fin.sum_univ_three, fin3_20]

private lemma responseRow_KH_1_B : responseRow q3 K_H 1 (some .B) = 1 := by
  simp [responseRow, fiberOutputMass, K_H, Fin.sum_univ_three]

private lemma responseRow_KH_2_B : responseRow q3 K_H 2 (some .B) = 1 := by
  simp [responseRow, fiberOutputMass, K_H, Fin.sum_univ_three]

private lemma responseRow_KH_sink (x : Fin 3) : responseRow q3 K_H x none = 0 := by
  simp [responseRow, K_H]

/-- Exact prepared-fiber `q`-kernel values (`TS-FRONTIER-005`):
`P̄(A, A) = 1/2`, `P̄(A, B) = 1/2`, `P̄(A, sink) = 0`, `P̄(B, A) = 0`, `P̄(B, B) = 1`, `P̄(B, sink) = 0`. -/
theorem Pbar_H_AA : Pbar_H (some .A) (some .A) = 1 / 2 := by
  simp [Pbar_H, preparedKernel, preparedRow, muFam, muA, Fin.sum_univ_three,
    responseRow_KH_0_A, responseRow_KH_1_A, responseRow_KH_2_A]

theorem Pbar_H_AB : Pbar_H (some .A) (some .B) = 1 / 2 := by
  simp [Pbar_H, preparedKernel, preparedRow, muFam, muA, Fin.sum_univ_three,
    responseRow_KH_0_B, responseRow_KH_1_B, responseRow_KH_2_B]

theorem Pbar_H_Asink : Pbar_H (some .A) none = 0 := by
  simp [Pbar_H, preparedKernel, preparedRow, muFam, muA, Fin.sum_univ_three, responseRow_KH_sink]

theorem Pbar_H_BA : Pbar_H (some .B) (some .A) = 0 := by
  simp [Pbar_H, preparedKernel, preparedRow, muFam, muB, Fin.sum_univ_three,
    responseRow_KH_0_A, responseRow_KH_1_A, responseRow_KH_2_A]

theorem Pbar_H_BB : Pbar_H (some .B) (some .B) = 1 := by
  simp [Pbar_H, preparedKernel, preparedRow, muFam, muB, Fin.sum_univ_three,
    responseRow_KH_0_B, responseRow_KH_1_B, responseRow_KH_2_B]

theorem Pbar_H_Bsink : Pbar_H (some .B) none = 0 := by
  simp [Pbar_H, preparedKernel, preparedRow, muFam, muB, Fin.sum_univ_three, responseRow_KH_sink]

/-- Under fixed preparations `fixedM`, the stochastic `q`-kernel descends cleanly on every fiber
even though `m_H` fails deterministic `(O)` and admits no descended deterministic partial map. -/
theorem K_H_descends_under_fixedM :
    (∀ a : Q2, KernelDescendsOnFiber q3 K_H a (fixedM a)) ∧
    ¬ ∃ mbar : PartialMove (Set.range q3), Descends q3 m_H mbar := by
  refine ⟨fun a => ?_, m_H_no_full_descent⟩
  cases a with
  | A =>
    refine ⟨preparedRow q3 K_H muA, fun μ hμ C => ?_⟩
    simp only [fixedM, Set.mem_singleton_iff] at hμ
    rw [hμ]
  | B =>
    refine ⟨preparedRow q3 K_H muB, fun μ hμ C => ?_⟩
    simp only [fixedM, Set.mem_singleton_iff] at hμ
    rw [hμ]

/-- Hidden-variable non-uniqueness under fixed mixtures: `K_H` and `K_H_swap` have DIFFERENT
hidden response rows on fiber `A` (`r_0(A) = 1 ≠ 0`), yet induce the EXACT SAME prepared-fiber
`q`-level Markov kernel `P̄`. -/
theorem K_H_swap_same_Pbar_diff_hidden :
    responseRow q3 K_H 0 (some .A) ≠ responseRow q3 K_H_swap 0 (some .A) ∧
    preparedKernel q3 K_H muFam = preparedKernel q3 K_H_swap muFam := by
  have hswap_0A : responseRow q3 K_H_swap 0 (some .A) = 0 := by
    simp [responseRow, fiberOutputMass, K_H_swap, Fin.sum_univ_three, fin3_02, fin3_12]
  have hswap_1A : responseRow q3 K_H_swap 1 (some .A) = 1 := by
    simp [responseRow, fiberOutputMass, K_H_swap, Fin.sum_univ_three, fin3_10, fin3_20]
  have hswap_2A : responseRow q3 K_H_swap 2 (some .A) = 0 := by
    simp [responseRow, fiberOutputMass, K_H_swap, Fin.sum_univ_three, fin3_02, fin3_12]
  have hswap_0B : responseRow q3 K_H_swap 0 (some .B) = 1 := by
    simp [responseRow, fiberOutputMass, K_H_swap, Fin.sum_univ_three]
  have hswap_1B : responseRow q3 K_H_swap 1 (some .B) = 0 := by
    simp [responseRow, fiberOutputMass, K_H_swap, Fin.sum_univ_three, fin3_20]
  have hswap_2B : responseRow q3 K_H_swap 2 (some .B) = 1 := by
    simp [responseRow, fiberOutputMass, K_H_swap, Fin.sum_univ_three]
  have hswap_sink : ∀ x : Fin 3, responseRow q3 K_H_swap x none = 0 := by
    intro x; simp [responseRow, K_H_swap]
  constructor
  · rw [responseRow_KH_0_A, hswap_0A]; norm_num
  · funext A C
    cases A with
    | none => cases C <;> rfl
    | some a =>
      cases a <;> cases C with
      | none =>
        simp [preparedKernel, preparedRow, muFam, muA, muB, Fin.sum_univ_three,
          responseRow_KH_sink, hswap_sink]
      | some c =>
        cases c <;>
          simp [preparedKernel, preparedRow, muFam, muA, muB, Fin.sum_univ_three,
            responseRow_KH_0_A, responseRow_KH_1_A, responseRow_KH_2_A,
            responseRow_KH_0_B, responseRow_KH_1_B, responseRow_KH_2_B,
            hswap_0A, hswap_1A, hswap_2A, hswap_0B, hswap_1B, hswap_2B]

/-- Exclusion by variable / point-mass preparations: enlarging `M_A` to include the point mass
`δ_0` violates affine-span independence with explicit obstruction `(μ_A - δ_0) · r(A) = -1/2 ≠ 0`. -/
theorem K_H_excluded_by_pointMass :
    let δ₀ : FiberPrep q3 .A := pointMassPrep q3 0 rfl
    (∑ x : Fin 3, (muA.weight x - δ₀.weight x) * responseRow q3 K_H x (some .A)) = -(1 / 2) ∧
    ¬ KernelDescendsOnFiber q3 K_H .A {muA, δ₀} := by
  intro δ₀
  have hdot :
      (∑ x : Fin 3, (muA.weight x - δ₀.weight x) * responseRow q3 K_H x (some .A)) = -(1 / 2) := by
    rw [Fin.sum_univ_three]
    simp [muA, δ₀, pointMassPrep, responseRow_KH_0_A, responseRow_KH_1_A, responseRow_KH_2_A,
      fin3_10, fin3_20]
    norm_num
  refine ⟨hdot, ?_⟩
  rw [not_kernelDescendsOnFiber_iff q3 K_H .A ⟨muA, by simp⟩]
  refine ⟨muA, by simp, δ₀, by simp, some .A, ?_⟩
  rw [hdot]
  norm_num

/-- **Hidden-Memory Composition Failure (`TS-FRONTIER-005`)**:
1. With reset (Markov composition): `P̄²(A, A) = 1/4`.
2. Without reset (hidden-memory 2-step evolution from `μ_A`): `P(q(X₂) = A) = 1/2`.
3. Pathwise joint `P(q(X₁) = A ∧ q(X₂) = A) = 1/2`, so the conditional probability of a second
   `A` given a first `A` is `(1/2) / (1/2) = 1 ≠ 1/2 = P̄(A, A)`.
4. After a first `A` output from `μ_A`, the hidden state is certainly `0` (mass `1/2` on `0`,
   mass `0` on `1`). -/
theorem Pbar_H_sq_AA :
    markovComp Pbar_H Pbar_H (some .A) (some .A) = 1 / 4 := by
  unfold markovComp
  rw [Fintype.sum_option, sum_Q2]
  have hnone : Pbar_H none (some .A) = 0 := rfl
  rw [hnone, Pbar_H_AA, Pbar_H_AB, Pbar_H_BA]
  norm_num

theorem K_H_noReset_twoStep_AA :
    noResetTwoStepFiber q3 K_H muA .A = 1 / 2 := by
  unfold noResetTwoStepFiber
  simp [Fin.sum_univ_three, K_H, muA, fin3_01, fin3_02, fin3_10, fin3_12, fin3_20, fin3_21]

theorem K_H_markov_composition_fails_without_reset :
    markovComp Pbar_H Pbar_H (some .A) (some .A) ≠ noResetTwoStepFiber q3 K_H muA .A := by
  rw [Pbar_H_sq_AA, K_H_noReset_twoStep_AA]
  norm_num

theorem K_H_pathwise_cond_AA :
    noResetPathProb q3 K_H muA .A .A = 1 / 2 ∧
    noResetPathProb q3 K_H muA .A .A / Pbar_H (some .A) (some .A) = 1 ∧
    noResetPathProb q3 K_H muA .A .A / Pbar_H (some .A) (some .A) ≠ Pbar_H (some .A) (some .A) := by
  have hpath : noResetPathProb q3 K_H muA .A .A = 1 / 2 := by
    unfold noResetPathProb
    simp [Fin.sum_univ_three, K_H, muA, fin3_01, fin3_02, fin3_10, fin3_12, fin3_20, fin3_21]
  refine ⟨hpath, ?_, ?_⟩
  · rw [hpath, Pbar_H_AA]; norm_num
  · rw [hpath, Pbar_H_AA]; norm_num

theorem K_H_step1_posterior_hidden_0 :
    step1HiddenMass K_H muA 0 = 1 / 2 ∧
    step1HiddenMass K_H muA 1 = 0 ∧
    step1HiddenMass K_H muA 0 / Pbar_H (some .A) (some .A) = 1 ∧
    step1HiddenMass K_H muA 1 / Pbar_H (some .A) (some .A) = 0 := by
  have h0 : step1HiddenMass K_H muA 0 = 1 / 2 := by
    simp [step1HiddenMass, Fin.sum_univ_three, K_H, muA, fin3_02]
  have h1 : step1HiddenMass K_H muA 1 = 0 := by
    simp [step1HiddenMass, Fin.sum_univ_three, K_H, muA, fin3_10, fin3_12]
  refine ⟨h0, h1, ?_, ?_⟩
  · rw [h0, Pbar_H_AA]; norm_num
  · rw [h1, Pbar_H_AA]; norm_num


/-! ## Section 6: Open Obligation Interfaces (`TS-FRONTIER-005` Lifts & `ASCEND-A/C`) -/

/-- `ASCEND-A` / Lift `L1`: finite greatest-bisimulation / coarsest-quotient obligation for a
declared family of stochastic partial moves and fiber preparation sets `M_Q`. -/
structure StochasticFamilyBisimulation (X I : Type*) [Fintype X] where
  moves : I → StochasticPartialMove X
  Q : Type*
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  q : X → Q
  allowedPrep : ∀ a : Q, Set (FiberPrep q a)
  allDescend : ∀ (i : I) (a : Q), KernelDescendsOnFiber q (moves i) a (allowedPrep a)

/-- Lift `L2`: interface separating reset-enforced Markov composition from hidden-memory
enriched continuation records. -/
structure HiddenMemoryCompositionSpec (X Q : Type*) [Fintype X] [Fintype Q] [DecidableEq Q]
    (q : X → Q) (K : StochasticPartialMove X) (μ : ∀ a : Q, FiberPrep q a) : Prop where
  exactMarkovTwoStep : ∀ a c : Q,
    noResetTwoStepFiber q K (μ a) c =
      markovComp (preparedKernel q K μ) (preparedKernel q K μ) (some a) (some c)

/-- `ASCEND-C` / Lift `L3` & `bindings_missing`: interface for the REPORTED comparison-complex
obstruction formulas `Phi_1([x]) = min_h ‖x - d0 h‖_{1,w}`, `Gamma_2([x]) = ‖d1 x‖_1`,
cochain invariance `d1 (x - d0 h) = d1 x`, and unbound `Xi`. Kept explicitly uninhabited
rather than asserted as axioms. -/
structure ReportedComparisonComplex where
  C0 : Type
  C1 : Type
  C2 : Type
  [addCommGroupC1 : AddCommGroup C1]
  [addCommGroupC2 : AddCommGroup C2]
  d0 : C0 → C1
  d1 : C1 → C2
  norm1w : C1 → ℝ
  norm1 : C2 → ℝ
  Phi_1 : C1 → ℝ
  Gamma_2 : C2 → ℝ
  Xi : C2 → ℝ
  cochain_invariance : ∀ (x : C1) (h : C0), d1 (x - d0 h) = d1 x
  gamma2_spec : ∀ x : C1, Gamma_2 (d1 x) = norm1 (d1 x)

end FrontierA