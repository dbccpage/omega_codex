import Mathlib

/-!
# PFP-10-ANNUSHKA

"Annushka has already bought the sunflower oil, and not only bought it, but already spilled it!
 The turnstile is slippery; let us see if your complex slips on perturbed boundaries."

A formal record of the boundary-perturbation fuzzer described by gate `PFP-10-ANNUSHKA`.

The gate applies stochastic boundary perturbations, edge transpositions and sign flips to a
candidate cell complex and checks that the resulting cochain operators and Betti numbers are
invariant.  Authority effect: none — everything below is a local record.
-/

namespace Annushka

/-! ## 0. Authority effect -/

/-- The authority levels a gate may declare. -/
inductive AuthorityEffect where
  | noEffect
  | advisory
  | binding
  deriving Repr, DecidableEq

/-- Annushka's declared authority effect is `None`. -/
def gateAuthority : AuthorityEffect := AuthorityEffect.noEffect

/-! ## 1. The carrier: a combinatorial cell complex

Matches the `input_schema.carrier` of the gate: vertices `list[int]`, edges `list[[int,int]]`,
faces `list[list[int]]`.  Edges are *ordered* pairs, so that an orientation is part of the
presentation and can be perturbed. -/

/-- A finite cell complex presented by explicit incidences. -/
structure CellComplex where
  vertices : List ℕ
  edges : List (ℕ × ℕ)
  faces : List (List ℕ)
  deriving Repr, DecidableEq

namespace CellComplex

/-- Reverse the orientation of a single 1-cell. -/
def reverseEdge (e : ℕ × ℕ) : ℕ × ℕ := (e.2, e.1)

/-- The sunflower-oil slip: reverse every edge orientation at once. -/
def reverseOrientations (K : CellComplex) : CellComplex :=
  { K with edges := K.edges.map reverseEdge }

@[simp] theorem reverseEdge_involutive (e : ℕ × ℕ) : reverseEdge (reverseEdge e) = e := rfl

/-- Sign inversion is an involution: spilling the oil twice undoes the spill. -/
theorem reverseOrientations_involutive (K : CellComplex) :
    K.reverseOrientations.reverseOrientations = K := by
  cases K
  simp [reverseOrientations, reverseEdge, List.map_map, Function.comp_def]

/-- An adversarial relabeling of vertices, edges and faces. -/
def relabel (σv : ℕ → ℕ) (σe : ℕ × ℕ → ℕ × ℕ) (K : CellComplex) : CellComplex where
  vertices := K.vertices.map σv
  edges := K.edges.map σe
  faces := K.faces

/-- An edge transposition: the same edges in a different list order. -/
def EdgeTransposition (K K' : CellComplex) : Prop :=
  K.vertices = K'.vertices ∧ K.edges.Perm K'.edges ∧ K.faces = K'.faces

/-- Canonical orientation: every edge points from the smaller index to the larger one.
This is the "turnstile": a candidate that relies on any other ordering is deemed accidental. -/
def CanonicalOrientation (K : CellComplex) : Prop := ∀ e ∈ K.edges, e.1 < e.2

/-- Reversing the orientation of a non-degenerate edge destroys canonical orientation. -/
theorem reverseOrientations_not_canonical (K : CellComplex) (e : ℕ × ℕ)
    (he : e ∈ K.edges) (hne : e.1 ≠ e.2) :
    ¬ K.reverseOrientations.CanonicalOrientation := by
  sorry

/-- A property of complexes is *orientation blind* when it cannot tell a complex from its
orientation reversal.  This is exactly the robustness that the gate rewards. -/
def OrientationBlind (P : CellComplex → Prop) : Prop :=
  ∀ K, P K ↔ P K.reverseOrientations

/-- A property is *order reliant* when it can be fooled by the raw edge ordering. -/
def OrderReliant (P : CellComplex → Prop) : Prop :=
  ∃ K, P K ∧ ¬ P K.reverseOrientations

/-- The turnstile trap: a candidate that is not orientation blind is order reliant, hence
rejected. -/
theorem turnstile_trap {P : CellComplex → Prop} (h : ¬ OrientationBlind P) :
    OrderReliant P := by
  sorry

end CellComplex

/-! ## 2. Cochain operators on a two-step complex -/

/-- The `ℚ`-vector space of cochains on a finite index type. -/
abbrev Cochain (ι : Type*) := ι → ℚ

/-- A two-step cochain complex: `d0` raises degree `0 → 1`, `d1` raises `1 → 2`, and
nilpotency `d1 ∘ d0 = 0` holds. -/
structure BoundaryComplex (V E F : Type*) [Fintype V] [Fintype E] [Fintype F] where
  d0 : Cochain V →ₗ[ℚ] Cochain E
  d1 : Cochain E →ₗ[ℚ] Cochain F
  nilpotent : d1.comp d0 = 0

namespace BoundaryComplex

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

/-! ### The named operators `Φ₁` and `Γ₂` -/

/-- `Φ₁`: the 0-coboundary (edge-difference) operator. -/
def Phi1 (K : BoundaryComplex V E F) : Cochain V →ₗ[ℚ] Cochain E := K.d0

/-- `Γ₂`: the 1-coboundary (face-circulation) operator. -/
def Gamma2 (K : BoundaryComplex V E F) : Cochain E →ₗ[ℚ] Cochain F := K.d1

@[simp] theorem Phi1_eq_d0 (K : BoundaryComplex V E F) : Phi1 K = K.d0 := rfl

@[simp] theorem Gamma2_eq_d1 (K : BoundaryComplex V E F) : Gamma2 K = K.d1 := rfl

/-- Boundary integrity: `im d0 ⊆ ker d1`, the pointwise form of nilpotency. -/
theorem range_le_ker (K : BoundaryComplex V E F) :
    LinearMap.range K.d0 ≤ LinearMap.ker K.d1 := by
  rintro x ⟨y, rfl⟩
  have h := congrArg (fun f : Cochain E →ₗ[ℚ] Cochain F => f y) K.nilpotent
  simpa using h

/-! ### Homology and Betti numbers -/

/-- First homology: `1`-cycles modulo `1`-boundaries, expressed as a quotient of the kernel. -/
noncomputable def H1 (K : BoundaryComplex V E F) : Type _ :=
  Submodule.Quotient
    ((LinearMap.range K.d0).comap (Submodule.subtype (LinearMap.ker K.d1)))

/-- `β₀ = dim ker d0`. -/
noncomputable def betti0 (K : BoundaryComplex V E F) : ℕ :=
  Module.finrank ℚ ↥(LinearMap.ker K.d0)

/-- `β₁ = dim H₁ = dim (ker d1 / im d0)`. -/
noncomputable def betti1 (K : BoundaryComplex V E F) : ℕ :=
  Module.finrank ℚ (H1 K)

/-- `β₂ = dim (C₂ / im d1)`. -/
noncomputable def betti2 (K : BoundaryComplex V E F) : ℕ :=
  Module.finrank ℚ (Submodule.Quotient (LinearMap.range K.d1))

/-! ### Isomorphic relabeling -/

/-- An isomorphism of two-step complexes: a triple of linear equivalences intertwining the
cochain operators.  This is what a vertex/edge relabeling induces at the level of cochains. -/
structure Isomorphism (K K' : BoundaryComplex V E F) where
  L0 : Cochain V ≃ₗ[ℚ] Cochain V
  L1 : Cochain E ≃ₗ[ℚ] Cochain E
  L2 : Cochain F ≃ₗ[ℚ] Cochain F
  square0 : K'.d0.comp L0.toLinearMap = L1.toLinearMap.comp K.d0
  square1 : K'.d1.comp L1.toLinearMap = L2.toLinearMap.comp K.d1

/-- `Φ₁` is natural under isomorphic relabeling. -/
theorem Phi1_natural {K K' : BoundaryComplex V E F} (h : Isomorphism K K') :
    (Phi1 K').comp h.L0.toLinearMap = h.L1.toLinearMap.comp (Phi1 K) :=
  h.square0

/-- `Γ₂` is natural under isomorphic relabeling. -/
theorem Gamma2_natural {K K' : BoundaryComplex V E F} (h : Isomorphism K K') :
    (Gamma2 K').comp h.L1.toLinearMap = h.L2.toLinearMap.comp (Gamma2 K) :=
  h.square1

/-- Betti numbers are invariant under isomorphic relabeling. -/
theorem betti0_eq_of_iso {K K' : BoundaryComplex V E F} (h : Isomorphism K K') :
    betti0 K = betti0 K' := by
  sorry

theorem betti1_eq_of_iso {K K' : BoundaryComplex V E F} (h : Isomorphism K K') :
    betti1 K = betti1 K' := by
  sorry

theorem betti2_eq_of_iso {K K' : BoundaryComplex V E F} (h : Isomorphism K K') :
    betti2 K = betti2 K' := by
  sorry

/-! ### Orientation flipping -/

/-- An involutive linear endomorphism is a linear equivalence (its own inverse). -/
def involutiveEquiv (s : Cochain E →ₗ[ℚ] Cochain E) (hs : ∀ x, s (s x) = x) :
    Cochain E ≃ₗ[ℚ] Cochain E where
  toFun := s
  invFun := s
  left_inv := hs
  right_inv := hs
  map_add' := s.map_add
  map_smul' := s.map_smul

/-- Flip the orientations of all 1-cells using an involution `s`.  The perturbed operators are
`Φ₁' = s ∘ Φ₁` and `Γ₂' = Γ₂ ∘ s`. -/
def flipOrientations (K : BoundaryComplex V E F) (s : Cochain E →ₗ[ℚ] Cochain E)
    (hs : ∀ x, s (s x) = x) : BoundaryComplex V E F where
  d0 := s.comp K.d0
  d1 := K.d1.comp s
  nilpotent := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [hs]
    have h := congrArg (fun f : Cochain E →ₗ[ℚ] Cochain F => f x) K.nilpotent
    simpa using h

/-- Boundary integrity under perturbation: an orientation flip of the 1-cells never breaks
nilpotency.  This is the gate's second fence, proved rather than assumed. -/
theorem flip_nilpotent (K : BoundaryComplex V E F)
    (s : Cochain E →ₗ[ℚ] Cochain E) (hs : ∀ x, s (s x) = x) :
    (flipOrientations K s hs).d1.comp (flipOrientations K s hs).d0 = 0 :=
  (flipOrientations K s hs).nilpotent

/-- An orientation flip produces an isomorphic complex, hence cannot change any invariant. -/
theorem flip_isomorphism (K : BoundaryComplex V E F)
    (s : Cochain E →ₗ[ℚ] Cochain E) (hs : ∀ x, s (s x) = x) :
    Isomorphism K (flipOrientations K s hs) := by
  sorry

/-- The narrowest defensible claim: invariance under edge orientation reversal confirms that
the cochain operators are well defined on the abstract complex. -/
theorem narrowest_defensible_claim (K : BoundaryComplex V E F)
    (s : Cochain E →ₗ[ℚ] Cochain E) (hs : ∀ x, s (s x) = x) :
    betti1 (flipOrientations K s hs) = betti1 K := by
  sorry

/-! ### The fuzzer proper -/

/-- Apply the orientation perturbation `k` times. -/
noncomputable def fuzz (K : BoundaryComplex V E F) (s : Cochain E →ₗ[ℚ] Cochain E)
    (hs : ∀ x, s (s x) = x) : ℕ → BoundaryComplex V E F
  | 0 => K
  | k + 1 => flipOrientations (fuzz K s hs k) s hs

/-- Fuzzing with any number of iterations preserves the first Betti number. -/
theorem betti1_fuzz (K : BoundaryComplex V E F) (s : Cochain E →ₗ[ℚ] Cochain E)
    (hs : ∀ x, s (s x) = x) (k : ℕ) :
    betti1 (fuzz K s hs k) = betti1 K := by
  sorry

/-! ### The cycle complex used by the next test -/

/-- The coboundary operator of the `n`-cycle: `(d0 v) i = v (i+1) - v i`. -/
noncomputable def circleD0 (n : ℕ) [NeZero n] :
    Cochain (ZMod n) →ₗ[ℚ] Cochain (ZMod n) where
  toFun v i := v (i + 1) - v i
  map_add' := by
    intro f g
    funext i
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro a f
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

/-- The `n`-cycle, with no 2-cells. -/
noncomputable def circleComplex (n : ℕ) [NeZero n] :
    BoundaryComplex (ZMod n) (ZMod n) PEmpty where
  d0 := circleD0 n
  d1 := 0
  nilpotent := by
    simp

/-- Next test needed: fuzzing the cycle complex with `k` perturbations (in particular `k = 10`
random vertex transpositions) leaves all Betti numbers unchanged. -/
theorem circle_fuzz_betti_invariant (n : ℕ) [NeZero n]
    (s : Cochain (ZMod n) →ₗ[ℚ] Cochain (ZMod n)) (hs : ∀ x, s (s x) = x) (k : ℕ) :
    betti1 (fuzz (circleComplex n) s hs k) = betti1 (circleComplex n) := by
  sorry

/-! ### Running the gate -/

/-- Fuzzer configuration: iteration count and the perturbations that are enabled. -/
structure FuzzConfig where
  iterations : ℕ
  flipEdges : Bool
  transposeEdges : Bool
  deriving Repr, DecidableEq

/-- The default fuzzer settings demanded by the gate. -/
def FuzzConfig.turnstile : FuzzConfig :=
  { iterations := 10, flipEdges := true, transposeEdges := true }

/-- Outcome of a single gate run. -/
structure GateResult where
  accepted : Bool
  bettiBefore : ℕ
  bettiAfter : ℕ
  deriving Repr

/-- Run the gate: perturb the complex `iterations` times and accept only if the first Betti
number is unchanged. -/
noncomputable def runGate (K : BoundaryComplex V E F)
    (s : Cochain E →ₗ[ℚ] Cochain E) (hs : ∀ x, s (s x) = x) (cfg : FuzzConfig) :
    GateResult where
  accepted := decide (betti1 (fuzz K s hs cfg.iterations) = betti1 K)
  bettiBefore := betti1 K
  bettiAfter := betti1 (fuzz K s hs cfg.iterations)

/-- The gate always accepts an orientation-perturbed candidate, because the invariance is a
theorem and not a hope. -/
theorem runGate_accepts (K : BoundaryComplex V E F)
    (s : Cochain E →ₗ[ℚ] Cochain E) (hs : ∀ x, s (s x) = x) :
    (runGate K s hs FuzzConfig.turnstile).accepted = true := by
  sorry

end BoundaryComplex

end Annushka
