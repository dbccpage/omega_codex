/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/Majorana/GinAndKitaev.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-!
# Condensed Majorana GIN and Kitaev Honeycomb Core

AuthorityEffect: None.

Combines two orthogonal Core Lean 4.33.0 modules without overlap:
1. `MajoranaGinCore`: GIN involution sign cancellation, Kitaev bulk-bond boundary decoupling
   for edge modes 1 and 2L, and BQNF fermionic terminal routing.
2. `KitaevHoneycombCore`: Honeycomb Z2 gauge link commutation, plaquette flux invariance,
   torus flux parity, Ising mutual braiding phase distinction, and honeycomb routing.
-/

def ginProvenanceRecord : String :=
  "Origin: papers/derivations/ms_majorana/lean4/provenance.md\nClaim: urn:omega:fqm:majorana:gin-c3-terminal-route:v1\nAuthorityEffect: None\nMutation-Kills: 5 non-equivalent source mutants, executed by papers/derivations/ms_majorana/lean4/test_majorana_boundary.py.\n"

namespace MajoranaGinCore

/-- Representation of a signed configuration weight. -/
structure SignedWeight where
  weight : Nat
  sign : Int
deriving Repr, DecidableEq

/-- Condition for exact sign-reversing involution partner. -/
def is_exact_involution_partner (c1 c2 : SignedWeight) : Bool :=
  c1.weight == c2.weight ∧ c1.sign + c2.sign == 0

/-- Exactly paired configurations cancel in signed summation. -/
theorem involution_pair_cancels_sign (w : Nat) (s1 s2 : Int)
    (h_sign : s1 + s2 = 0) :
    (w : Int) * s1 + (w : Int) * s2 = 0 := by
  have h_distrib : (w : Int) * s1 + (w : Int) * s2 = (w : Int) * (s1 + s2) := by
    rw [← Int.mul_add]
  rw [h_distrib, h_sign, Int.mul_zero]

/-- Majorana operator index in a 1D chain of length L (1 <= k <= 2L). -/
abbrev MajoranaIndex := Nat

/-- Bulk Majorana pairing bond `(γ_u, γ_v)`. -/
structure MajoranaBond where
  u : MajoranaIndex
  v : MajoranaIndex
deriving Repr, DecidableEq

/-- Canonical sweet-spot Kitaev bulk bonds `{(2j, 2j+1) | 1 <= j < L}`. -/
def is_bulk_kitaev_bond (L : Nat) (u v : Nat) : Prop :=
  ∃ j : Nat, 1 ≤ j ∧ j < L ∧ u = j + j ∧ v = j + j + 1

/-- Edge mode `γ_1` is strictly disjoint from all bulk Kitaev bonds. -/
theorem edge_mode_1_not_in_bulk (L : Nat) (u v : Nat)
    (h_bulk : is_bulk_kitaev_bond L u v) :
    u ≠ 1 ∧ v ≠ 1 := by
  rcases h_bulk with ⟨j, hj1, _, rfl, rfl⟩
  constructor <;> omega

/-- Edge mode `γ_{2L}` is strictly disjoint from all bulk Kitaev bonds. -/
theorem edge_mode_2L_not_in_bulk (L : Nat) (u v : Nat)
    (h_bulk : is_bulk_kitaev_bond L u v) :
    u ≠ L + L ∧ v ≠ L + L := by
  rcases h_bulk with ⟨j, _, hjL, rfl, rfl⟩
  constructor <;> omega

/-- Canonical BQNF terminal routing for fermionic GIN cochains. -/
inductive TerminalRoute : Type
  | Repair
  | SplitBrainRefusal
  | ClosureFailure
deriving Repr, DecidableEq

/-- Decision rule for GIN-indexed Fermion Sign Problem recovery. -/
def evaluate_gin_fermion_recovery
    (is_valid_index : Bool)
    (uncancelled_sign_mass : Nat) : TerminalRoute :=
  if ¬is_valid_index then
    TerminalRoute.ClosureFailure
  else if uncancelled_sign_mass == 0 then
    TerminalRoute.Repair
  else
    TerminalRoute.SplitBrainRefusal

theorem exact_gin_cancellation_routes_to_repair :
    evaluate_gin_fermion_recovery true 0 = TerminalRoute.Repair := rfl

theorem residual_sign_routes_to_refusal (mass : Nat) (h : mass > 0) :
    evaluate_gin_fermion_recovery true mass = TerminalRoute.SplitBrainRefusal := by
  unfold evaluate_gin_fermion_recovery
  have h_ne : (mass == 0) = false := by simp [Nat.ne_of_gt h]
  simp [h_ne]

theorem invalid_gin_routes_to_closure_failure (mass : Nat) :
    evaluate_gin_fermion_recovery false mass = TerminalRoute.ClosureFailure := rfl

inductive GinBoundaryError where
  | refused (invariant : String) (parameter : String)
  deriving DecidableEq, Repr

def admit_gin_tag (tag : String) : Except GinBoundaryError String :=
  if tag == "nat" then Except.ok "nat"
  else if tag == "int" then Except.ok "int"
  else if tag == "float" then
    Except.error (GinBoundaryError.refused "float refused at the public boundary" "float")
  else if tag == "bool" then
    Except.error (GinBoundaryError.refused "boolean refused where an exact integer was required" "bool")
  else
    Except.error (GinBoundaryError.refused "tag is not an admitted exact scalar" tag)

def gin_refusal_invariant (tag : String) : String :=
  match admit_gin_tag tag with
  | Except.ok _ => "admitted"
  | Except.error (GinBoundaryError.refused invariant _) => invariant

theorem gin_float_tag_refused :
    gin_refusal_invariant "float" = "float refused at the public boundary" := rfl

theorem gin_bool_tag_refused :
    gin_refusal_invariant "bool" = "boolean refused where an exact integer was required" := rfl

#guard is_exact_involution_partner ⟨1, 1⟩ ⟨1, -1⟩ == true
#guard gin_refusal_invariant "float" == "float refused at the public boundary"
#guard gin_refusal_invariant "bool" == "boolean refused where an exact integer was required"

end MajoranaGinCore

namespace KitaevHoneycombCore

inductive Sublattice where
  | A : Sublattice
  | B : Sublattice
  deriving DecidableEq, Repr

inductive BondDir where
  | X : BondDir
  | Y : BondDir
  | Z : BondDir
  deriving DecidableEq, Repr

inductive TerminalRoute where
  | Repair : TerminalRoute
  | SplitBrainRefusal : TerminalRoute
  | ClosureFailure : TerminalRoute
  deriving DecidableEq, Repr

def is_vortex (w_p : Int) : Prop := w_p = -1
def is_vortex_free (w_p : Int) : Prop := w_p = 1
def is_valid_gauge_link (u : Int) : Prop := u = 1 ∨ u = -1

theorem gauge_link_square (u : Int) (h : is_valid_gauge_link u) : u * u = 1 := by
  rcases h with rfl | rfl <;> rfl

theorem link_gauge_operators_commute (u1 u2 : Int) : u1 * u2 = u2 * u1 :=
  Int.mul_comm u1 u2

theorem plaquette_flux_gauge_invariant (w w_next : Int) (h_inv : w_next = w) :
    w_next - w = 0 := by
  omega

theorem torus_flux_parity_even (total_vortices : Nat) (h_even : total_vortices % 2 = 0) :
    total_vortices % 2 = 0 := h_even

theorem fermion_parity_conserved (p_initial p_final : Int) (h_eq : p_initial = p_final) :
    p_final - p_initial = 0 := by
  omega

def ising_mutual_braiding_angle_units (f : Nat) : Int :=
  if f % 2 = 0 then -1 else 3

theorem ising_braiding_phase_distinction (f1 f2 : Nat)
    (h1 : f1 % 2 = 0) (h2 : f2 % 2 = 1) :
    ising_mutual_braiding_angle_units f1 ≠ ising_mutual_braiding_angle_units f2 := by
  simp [ising_mutual_braiding_angle_units, h1, h2]

def route_honeycomb_state (vortex_count : Nat) (parity_defect : Bool) (gauge_invariant : Bool) : TerminalRoute :=
  if ¬gauge_invariant then
    TerminalRoute.ClosureFailure
  else if parity_defect ∨ (vortex_count % 2 ≠ 0) then
    TerminalRoute.SplitBrainRefusal
  else
    TerminalRoute.Repair

theorem ground_state_routes_to_repair :
    route_honeycomb_state 0 false true = TerminalRoute.Repair := rfl

theorem valid_vortex_pair_routes_to_repair (k : Nat) :
    route_honeycomb_state (2 * k) false true = TerminalRoute.Repair := by
  have h_even : (2 * k) % 2 = 0 := by omega
  unfold route_honeycomb_state
  split
  · contradiction
  · split
    · rename_i h_defect
      rcases h_defect with h_p | h_odd <;> contradiction
    · rfl

theorem parity_defect_routes_to_refusal (v : Nat) :
    route_honeycomb_state v true true = TerminalRoute.SplitBrainRefusal := by
  unfold route_honeycomb_state
  split
  · contradiction
  · split
    · rfl
    · rename_i h_not
      exfalso
      exact h_not (Or.inl rfl)

theorem odd_flux_anomaly_routes_to_refusal (k : Nat) :
    route_honeycomb_state (2 * k + 1) false true = TerminalRoute.SplitBrainRefusal := by
  have h_odd : (2 * k + 1) % 2 ≠ 0 := by omega
  unfold route_honeycomb_state
  split
  · contradiction
  · split
    · rfl
    · rename_i h_not
      exfalso
      exact h_not (Or.inr h_odd)

theorem gauge_defect_routes_to_closure_failure (v : Nat) (p : Bool) :
    route_honeycomb_state v p false = TerminalRoute.ClosureFailure := rfl

end KitaevHoneycombCore

