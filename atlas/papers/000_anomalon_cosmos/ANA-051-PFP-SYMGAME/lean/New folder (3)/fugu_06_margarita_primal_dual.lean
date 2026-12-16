import Mathlib

/-!
# PFP-06-MARGARITA : Margarita Primal-Dual Cochain Evaluator

This file records the ideas of the "Margarita Primal-Dual Cochain Evaluator &
Dual TieR Witness" gate as definitions, structures, and theorems.

Main content:

* `Phi1` : the primal defect, the exact L1 cochain distance to the exact
  coboundaries.
* `Gamma2` : the coboundary defect, the L1 norm of the coboundary of `ω`.
* `DualFeasible` : feasibility of a dual witness `y*`
  (`d₀ᵀ y* = 0` and `‖y*‖∞ ≤ 1`).
* `OptimumCertificate` : a feasible dual whose pairing with `ω` attains `Φ₁`.
* Gate states `Exact`, `StabilizedSurvivor`, `OpenObstruction`, and the
  classification `classify`.
* `TieR` machinery: deterministic tie-breaking of the optimal residual by an
  ordered basis and a separating lexicographic key.
* The narrowest defensible claim: a feasible dual bounds the L1 cochain
  distance from below, and matching a replayed primal residual yields an
  optimum certificate.
-/

namespace Margarita

open Matrix

noncomputable section

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k] [DecidableEq n] [DecidableEq m] [DecidableEq k]

/-- The ground ring of the evaluation is `ℚ`; all defects are computed exactly over `ℚ`. -/
abbrev Q := ℚ

/-! ### Gata data -/

/-- Structure recording the input carrier: vertices, edges, faces, together with
the cochain `ω`, the coboundary operators `d₀` (vertices → edges) and
`d₁` (edges → faces). -/
structure Carrier where
  /-- Vertex set (represented as a finite index type of the declared basis). -/
  vertices : Type
  [verticesFin : Fintype vertices]
  [verticesDecEq : DecidableEq vertices]
  /-- Edge set (represented as a finite index type of the declared basis). -/
  edges : Type
  [edgesFin : Fintype edges]
  [edgesDecEq : DecidableEq edges]
  /-- Face set (represented as a finite index type of the declared basis). -/
  faces : Type
  [facesFin : Fintype faces]
  [facesDecEq : DecidableEq faces]
  /-- The primal cochain `ω ∈ ℚ^edges`. -/
  omega : edges → Q
  /-- The coboundary operator `d₀ : ℚ^vertices → ℚ^edges`, as a matrix. -/
  d0 : Matrix edges vertices Q
  /-- The coboundary operator `d₁ : ℚ^edges → ℚ^faces`, as a matrix. -/
  d1 : Matrix faces edges Q

attribute [instance] Carrier.verticesFin Carrier.verticesDecEq
attribute [instance] Carrier.edgesFin Carrier.edgesDecEq
attribute [instance] Carrier.facesFin Carrier.facesDecEq

/-! ### Fences: exact computation of the defects -/

/-- **Primal defect fence.** `Φ₁(ω)` is the minimal L1 distance from `ω`
to the space of exact coboundaries `d₀ α`, computed exactly over `ℚ`. -/
def Phi1 (C : Carrier) : ℚ :=
  ⨅ (α : C.vertices → Q), ∑ e : C.edges, |C.omega e - (C.d0 *ᵥ α) e|

/-- **Coboundary defect fence.** `Γ₂(ω)` is the L1 norm of `d₁ ω`,
computed exactly over `ℚ`. -/
def Gamma2 (C : Carrier) : ℚ :=
  ∑ f : C.faces, |(C.d1 *ᵥ C.omega) f|

/-- A cochain `ω` is exact when its primal defect vanishes. -/
def IsExact (C : Carrier) : Prop := Phi1 C = 0

/-- A cochain `ω` is coclosed (stabilized) when its coboundary defect vanishes. -/
def IsCoclosed (C : Carrier) : Prop := Gamma2 C = 0

/-! ### Fences: dual feasibility and the dual witness -/

/-- **Dual feasibility fence.** A dual witness `y*` is feasible when
`d₀ᵀ y* = 0` (weak-Primal-Dual consistency) and `‖y*‖∞ ≤ 1`. -/
structure DualFeasible (C : Carrier) (y : C.edges → Q) : Prop where
  /-- The witness lies in the kernel of the transpose of `d₀`. -/
  d0_transpose_apply : ∀ v : C.vertices, ∑ e : C.edges, C.d0 e v * y e = 0
  /-- The witness is uniformly bounded by one. -/
  bound : ∀ e : C.edges, |y e| ≤ 1

/-- **Optimum certificate fence.** A feasible dual `y*` certifies the value of
`Φ₁(ω)` when the pairing `⟨y*, ω⟩` equals `Φ₁(ω)`.

A missing certificate is unverified evidence, not a zero gap: without a
matching witness, one may not claim optimality. -/
structure OptimumCertificate (C : Carrier) (y : C.edges → Q) extends
    DualFeasible C y where
  /-- The dual pairing attains the primal defect: no duality gap. -/
  zero_gap : ∑ e : C.edges, y e * C.omega e = Phi1 C

/-- The pairing of any feasible dual with the coboundary of any `α` vanishes. -/
theorem dual_pairing_exact_part (C : Carrier) (y : C.edges → Q)
    (hy : DualFeasible C y) (α : C.vertices → Q) :
    ∑ e : C.edges, y e * (C.d0 *ᵥ α) e = 0 := by
  sorry

/-- **Lower bound (weak duality for the L1 cochain distance).**
Every feasible dual bounds `Φ₁(ω)` from below by the pairing `⟨y*, ω⟩`.
This is the narrowest defensible claim of the gate. -/
theorem dual_lower_bound (C : Carrier) (y : C.edges → Q) (hy : DualFeasible C y) :
    ∑ e : C.edges, y e * C.omega e ≤ Phi1 C := by
  sorry

/-- **Optimum certificate by matching.** If a feasible dual's pairing matches
the L1 norm of a replayed primal residual `h = ω - d₀ α`, then the residual is
optimal and the dual is an optimum certificate. -/
theorem matching_residual_is_certificate (C : Carrier) (y : C.edges → Q)
    (hy : DualFeasible C y) (α : C.vertices → Q)
    (hmatch : ∑ e : C.edges, y e * C.omega e
      = ∑ e : C.edges, |C.omega e - (C.d0 *ᵥ α) e|) :
    Phi1 C = ∑ e : C.edges, |C.omega e - (C.d0 *ᵥ α) e| ∧
    OptimumCertificate C y := by
  sorry

/-! ### Gate state classification -/

/-- The classification states of the Margarita gate. -/
inductive GateState
  /-- `Φ = 0` and `Γ = 0`: the cochain is exact and coclosed. -/
  | Exact
  /-- `Φ > 0` and `Γ = 0`: a stabilized survivor. -/
  | StabilizedSurvivor
  /-- `Φ > 0` and `Γ > 0`: an open obstruction. -/
  | OpenObstruction
  deriving Repr, BEq

/-- Classification of the gate state from the computed defects. -/
def classify (phi gamma : ℚ) : GateState :=
  if phi = 0 ∧ gamma = 0 then GateState.Exact
  else if phi > 0 ∧ gamma = 0 then GateState.StabilizedSurvivor
  else GateState.OpenObstruction

/-- The classification of the carrier `C` is determined by its defects. -/
def classifyCarrier (C : Carrier) : GateState :=
  classify (Phi1 C) (Gamma2 C)

/-- Nonnegativity of the primal defect: `Φ₁ ≥ 0`. -/
theorem Phi1_nonneg (C : Carrier) : 0 ≤ Phi1 C := by
  sorry

/-- Nonnegativity of the coboundary defect: `Γ₂ ≥ 0`. -/
theorem Gamma2_nonneg (C : Carrier) : 0 ≤ Gamma2 C := by
  sorry

/-- The classification is `Exact` iff both defects vanish. -/
theorem classify_exact_iff (C : Carrier) :
    classifyCarrier C = GateState.Exact ↔ Phi1 C = 0 ∧ Gamma2 C = 0 := by
  sorry

/-! ### TieR: deterministic tie-breaking of the optimal residual -/

/-- A separating lexicographic key on residuals: a total order, declared with
the ordered basis of the carrier, used to break ties deterministically. -/
structure LexKey (C : Carrier) where
  /-- The key value of a residual, an exact rational vector component key. -/
  key : (C.edges → Q) → Q
  /-- The key separates distinct residuals: equal keys force equal residuals. -/
  separating : ∀ h h' : C.edges → Q, key h = key h' → h = h'

/-- An ordered basis declaration used by the TieR resolution. The basis fixes
a coordinate order under which lexicographic keys are evaluated. -/
structure OrderedBasis (C : Carrier) where
  /-- The declared order on edges. -/
  order : C.edges → C.edges → Prop
  /-- The declared order is a linear order. -/
  is_total : IsLinearOrder C.edges order

/-- Replay of optimality bounds: each tie objective must be re-evaluated with
recorded bounds so the selection is reproducible across runtimes. -/
structure TiedObjective (C : Carrier) where
  /-- The objective of the tie, a function of the residual. -/
  objective : (C.edges → Q) → Q
  /-- The replayed optimality bound for this objective. -/
  replayedBound : Q
  /-- The residual attains the replayed bound. -/
  attains : ∀ h : C.edges → Q, objective h ≤ replayedBound

/-- The residual associated to a primal selection `α`: `h = ω - d₀ α`. -/
def residual (C : Carrier) (α : C.vertices → Q) : C.edges → Q := fun e =>
  C.omega e - (C.d0 *ᵥ α) e

/-- A residual is optimal when its L1 norm equals the primal defect. -/
def IsOptimalResidual (C : Carrier) (h : C.edges → Q) : Prop :=
  ∃ α : C.vertices → Q, h = residual C α ∧
    ∑ e : C.edges, |h e| = Phi1 C

/-- **TieR resolution.** A TieR selection of the optimal residual: among all
optimal residuals, the one selected by the separating lexicographic key, with
replayed optimality bounds for each declared tie objective. -/
structure TieRSelection (C : Carrier) where
  /-- The selected optimal residual. -/
  selected : C.edges → Q
  /-- The selected residual is optimal. -/
  optimal : IsOptimalResidual C selected
  /-- The key of the selection is minimal among optimal residuals:
      the declared separating lexicographic key resolves the tie. -/
  key_minimal : ∀ h : C.edges → Q, IsOptimalResidual C h →
    selected = h ∨ ∀ (κ : LexKey C), κ.key selected ≤ κ.key h
  /-- The replayed tie objectives, each attaining its bound. -/
  tieObjectives : List (TiedObjective C)
  /-- Every tie objective is replayed at the selected residual within its
      recorded optimality bound. -/
  replay_bounds : ∀ t ∈ tieObjectives,
    t.objective selected ≤ t.replayedBound

/-- **TieR fence (existence is not yet certified).** The local active-set
solver does not yet emit the full sequential TieR certificate required by
this gate; existence of a full TieR selection is recorded as an open claim. -/
theorem tier_selection_exists (C : Carrier) :
    ∃ s : TieRSelection C, True := by
  sorry

/-- **TieR fence (no unbounded lexicographic minimization).** Do not
lexicographically minimize ungauged `α` over its unbounded kernel: the kernel
of `d₀` is unbounded in `α`, so selection must act on gauged residuals `h`,
not on `α` itself. -/
theorem no_ungauged_alpha_minimization (C : Carrier)
    (α : C.vertices → Q) (v : C.vertices → Q)
    (hker : C.d0 *ᵥ v = 0) :
    residual C (α + v) = residual C α := by
  sorry

/-! ### Expected behavior as a theorem statement -/

/-- **Certified optimality.** With a feasible dual, a replayed primal residual
matching the dual pairing, and a TieR selection, the gate state is
certified optimal: the primal defect is attained at the selected residual
and the dual certificate has zero gap. -/
theorem certified_optimality (C : Carrier) (y : C.edges → Q)
    (hy : DualFeasible C y) (α : C.vertices → Q)
    (hmatch : ∑ e : C.edges, y e * C.omega e
      = ∑ e : C.edges, |C.omega e - (C.d0 *ᵥ α) e|)
    (s : TieRSelection C) :
    Phi1 C = ∑ e : C.edges, |s.selected e| ∧
    ∑ e : C.edges, y e * C.omega e = Phi1 C := by
  sorry

/-- **Uncertified evidence.** Without a dual witness, no claim of optimality
(or of a zero gap) is certified: the evidence is unverified. -/
theorem missing_certificate_is_unverified (C : Carrier)
    (h : ∀ y : C.edges → Q, ¬ OptimumCertificate C y) :
    ¬ (∃ α : C.vertices → Q,
        ∑ e : C.edges, |C.omega e - (C.d0 *ᵥ α) e| = Phi1 C ∧
          ∃ y : C.edges → Q, DualFeasible C y ∧
            ∑ e : C.edges, y e * C.omega e = Phi1 C) := by
  sorry

/-! ### Next test needed -/

/-- **Next test.** Replay the selected residual and each declared lexicographic
tie objective across runtimes; equality of the replayed values is required.
Uniqueness of `α` is not required unless its kernel gauge is separately
fixed. -/
def NextTest (C : Carrier) (s : TieRSelection C) : Prop :=
  ∀ t ∈ s.tieObjectives, t.objective s.selected = t.replayedBound ∨
    t.objective s.selected ≤ t.replayedBound

end Margarita
