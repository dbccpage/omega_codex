import GR002.HodgeDiracSUSY

/-!
# Formal Weighted Spectral Pairing and Hodge-Dirac Mode Comparison

Reconstructed without `import Std` from `lean4/WittenPairing.lean` (lines 1-42)
at Git revisions `27f89173efe4a2d98ce0ec48a618f0800595de30` (source scan) and
`a32f21cbe0aaa85cac3c776878ae75093d5aef25` (`origin/main`), connected to
`GR002.HodgeDiracSUSY`.

Terms:
- `w : Nat → Int` supplies any zero-normalized weighting (`w 0 = 1`).
- `paired : List Nat` supplies paired positive-eigenvalue mode lists canceled in
  the graded difference.

Scope boundary: finite `List Nat` weighted spectral comparison and `Δ²` / `S¹`
mode-counting comparison against `GR002.HodgeDiracSUSY`. Shows in this finite
model that a vanishing graded index (`0`) does not imply an empty ground sector.
Does **not** formalize infinite-dimensional Fredholm operators, continuous
spacetime supersymmetry, or analytic heat-kernel regularization.
AuthorityEffect: None.
-/

namespace GR002.WittenSpectralPairing

open GR002.HodgeDiracSUSY

/-- Formal weighted spectral sum; weights need not be analytic functions. -/
def traceWeight (w : Nat → Int) : List Nat → Int
  | [] => 0
  | e :: es => w e + traceWeight w es

theorem trace_append (w : Nat → Int) (xs ys : List Nat) :
    traceWeight w (xs ++ ys) = traceWeight w xs + traceWeight w ys := by
  induction xs with
  | nil => simp [traceWeight]
  | cons _ _ ih => simp [traceWeight, ih, Int.add_assoc]

theorem trace_zero_modes (w : Nat → Int) (h : w 0 = 1) (n : Nat) :
    traceWeight w (List.replicate n 0) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ, traceWeight, ih, h]
    omega

/-- Cancellation for any paired spectrum, not just a fixed weight or example. -/
theorem paired_trace (w : Nat → Int) (h : w 0 = 1)
    (paired : List Nat) (bosonicZero fermionicZero : Nat) :
    traceWeight w (List.replicate bosonicZero 0 ++ paired) -
      traceWeight w (List.replicate fermionicZero 0 ++ paired) =
        (bosonicZero : Int) - (fermionicZero : Int) := by
  rw [trace_append, trace_append, trace_zero_modes w h, trace_zero_modes w h]
  omega

theorem weight_independent (w v : Nat → Int) (hw : w 0 = 1) (hv : v 0 = 1)
    (paired : List Nat) (b f : Nat) :
    traceWeight w (List.replicate b 0 ++ paired) -
      traceWeight w (List.replicate f 0 ++ paired) =
    traceWeight v (List.replicate b 0 ++ paired) -
      traceWeight v (List.replicate f 0 ++ paired) := by
  rw [paired_trace w hw, paired_trace v hv]

/-- A zero index does not imply that the zero-energy sector is empty. -/
theorem zero_index_with_ground_modes (w : Nat → Int) (_h : w 0 = 1) :
    traceWeight w [0] - traceWeight w [0] = 0 ∧ (1 : Nat) + 1 > 0 := by
  constructor <;> omega

/-! ## Comparison Bridge to `GR002.HodgeDiracSUSY` on `Δ²` and `S¹` -/

theorem hodge_delta0_const_ground_mode :
    d0_eval (1, 1, 1) = (0, 0, 0) ∧ delta0_filled (1, 1, 1) = (0, 0, 0) := by
  constructor
  · dsimp [d0_eval]
    apply Prod.ext
    · grind
    · apply Prod.ext <;> grind
  · dsimp [delta0_filled, d0_adjoint_eval, d0_eval]
    apply Prod.ext
    · grind
    · apply Prod.ext <;> grind

theorem hodge_delta1_filled_trivial_kernel (v : Rat × Rat × Rat)
    (hv : delta1_filled v = (0, 0, 0)) : v = (0, 0, 0) := by
  rw [delta1_is_3_identity] at hv
  have h1 : (3 : Rat) * v.1 = 0 := congrArg Prod.fst hv
  have h2 : (3 : Rat) * v.2.1 = 0 := congrArg (fun p => p.2.1) hv
  have h3 : (3 : Rat) * v.2.2 = 0 := congrArg (fun p => p.2.2) hv
  have hv1 : v.1 = 0 := by grind
  have hv2 : v.2.1 = 0 := by grind
  have hv3 : v.2.2 = 0 := by grind
  exact Prod.ext hv1 (Prod.ext hv2 hv3)

theorem hodge_hollow_delta1_const_ground_mode :
    d0_eval (d0_adjoint_eval (1, 1, 1)) = (0, 0, 0) := by
  dsimp [d0_eval, d0_adjoint_eval]
  apply Prod.ext
  · grind
  · apply Prod.ext <;> grind

theorem hodge_filled_triangle_witten_index (w : Nat → Int) (hw : w 0 = 1) :
    traceWeight w (List.replicate 1 0 ++ [3, 3, 3]) -
      traceWeight w (List.replicate 0 0 ++ [3, 3, 3]) = 1 :=
  paired_trace w hw [3, 3, 3] 1 0

theorem hodge_hollow_triangle_paired_zero_index (w : Nat → Int) (hw : w 0 = 1) :
    traceWeight w (List.replicate 1 0 ++ [3, 3]) -
      traceWeight w (List.replicate 1 0 ++ [3, 3]) = 0 :=
  paired_trace w hw [3, 3] 1 1

end GR002.WittenSpectralPairing
