import Aleph.«0.1.6.2.0.GenerativeReconstruction»
import Aleph.Core.HistoricalMinusOne

/-!
# Cochain examples for the generative reconstruction

AuthorityEffect: None.

These fixtures name their coefficient groups, coordinate observations, and
coboundaries. The three-patch example uses the checked historical section.
-/

set_option autoImplicit false

namespace Aleph.GenerativeReconstruction

open Aleph.MinusOne

/-! ## R17 — Linear Structures (Finite Coordinate Module & Equal-Support Falsifier)
    Positive: finite coordinate `Int`-vectors with `L1` norm and linearity.
    Obstruction: equal nonzero support on `C3` over `Z3` separates exact from
    non-exact 1-cochains, showing incidence cannot recover linearity/coboundary. -/

abbrev CoordVec (n : Nat) := Fin n → Int

def vAdd {n : Nat} (u v : CoordVec n) : CoordVec n := fun i => u i + v i
def vScale {n : Nat} (c : Int) (v : CoordVec n) : CoordVec n := fun i => c * v i

/-- Sum of coordinate absolute values. -/
def vL1 {n : Nat} (v : CoordVec n) : Nat :=
  ((List.finRange n).map fun i => (v i).natAbs).sum

theorem vL1_zero (n : Nat) : vL1 (fun _ : Fin n => 0) = 0 := by
  unfold vL1
  induction List.finRange n with
  | nil => rfl
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons, Int.natAbs_zero, Nat.zero_add]
    exact ih

theorem r17_scale_distrib {n : Nat} (c : Int) (u v : CoordVec n) (i : Fin n) :
    vScale c (vAdd u v) i = vAdd (vScale c u) (vScale c v) i :=
  Int.mul_add c (u i) (v i)

def d0Z3 (f : Idx3 → Z3) : Idx3 → Z3
  | .i0 => z3Add (f .i1) (z3Neg (f .i0))
  | .i1 => z3Add (f .i2) (z3Neg (f .i1))
  | .i2 => z3Add (f .i0) (z3Neg (f .i2))

def d1Z3 (ω : Idx3 → Z3) : Z3 := z3Add (z3Add (ω .i0) (ω .i1)) (ω .i2)

theorem r17_c3_d1_d0_zero (f : Idx3 → Z3) : d1Z3 (d0Z3 f) = .z0 := by
  have ha : ∀ a b c : Z3, z3Add (z3Add (z3Add b (z3Neg a)) (z3Add c (z3Neg b))) (z3Add a (z3Neg c)) = .z0 := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  exact ha (f .i0) (f .i1) (f .i2)

def omegaExact : Idx3 → Z3 | .i0 => .z1 | .i1 => .z2 | .i2 => .z0
def omegaNonExact : Idx3 → Z3 | .i0 => .z1 | .i1 => .z1 | .i2 => .z0

theorem r17_equal_support_separates_exact_and_nonexact :
    (∀ e : Idx3, (omegaExact e ≠ .z0) ↔ (omegaNonExact e ≠ .z0)) ∧
    (∃ f : Idx3 → Z3, ∀ e : Idx3, d0Z3 f e = omegaExact e) ∧
    (¬ ∃ f : Idx3 → Z3, ∀ e : Idx3, d0Z3 f e = omegaNonExact e) := by
  refine ⟨?_, ⟨fun | .i0 => .z0 | .i1 => .z1 | .i2 => .z0, fun e => by cases e <;> rfl⟩, ?_⟩
  · intro e; cases e <;> exact ⟨by decide, by decide⟩
  · rintro ⟨f, hf⟩
    have h0 := r17_c3_d1_d0_zero f
    have h1 : d1Z3 (d0Z3 f) = d1Z3 omegaNonExact := by
      unfold d1Z3
      rw [hf .i0, hf .i1, hf .i2]
    rw [h1] at h0
    cases h0

/-! ## R18 — Boundary & Coboundary (`IR-1` Strictly Weaker than `IR-2`)
    Positive: `d0` and `d0twice` have the exact same zero kernel on `C0 → Int`,
    so `IR-1` report kernels treat them identically.
    Obstruction: their images diverge (`(1, 1, -2)` is in `Im d0` but not `Im d0twice`). -/

abbrev C0 := Idx3 → Int
abbrev C1 := Idx3 → Int

def d0Int (f : C0) : C1
  | .i0 => f .i1 - f .i0
  | .i1 => f .i2 - f .i1
  | .i2 => f .i0 - f .i2

def d0TwiceInt (f : C0) : C1 := fun e => 2 * d0Int f e

theorem r18_same_kernel_diff_image :
    (∀ f g : C0, d0Int f = d0Int g ↔ d0TwiceInt f = d0TwiceInt g) ∧
    (∃ ω : C1, (∃ f : C0, d0Int f = ω) ∧ ¬ ∃ f : C0, d0TwiceInt f = ω) := by
  constructor
  · intro f g
    constructor
    · intro h
      funext e
      change 2 * d0Int f e = 2 * d0Int g e
      rw [h]
    · intro h
      funext e
      have he : 2 * d0Int f e = 2 * d0Int g e := congrFun h e
      omega
  · refine ⟨d0Int (fun | .i0 => 0 | .i1 => 1 | .i2 => 2), ⟨_, rfl⟩, ?_⟩
    rintro ⟨f, hf⟩
    have h0 : 2 * (f .i1 - f .i0) = 1 := congrFun hf .i0
    omega

/-! ## R19 — Coboundary records -/

theorem r19_lggr_all_green_global_red :
    (∀ e : Historical.MinusOne.Edge6, ∃ α : Historical.MinusOne.Patch3,
      Historical.MinusOne.patchUpper e = α) ∧
    (∀ α : Historical.MinusOne.Patch3, Historical.MinusOne.patchLocalTally α = 0) ∧
    Historical.MinusOne.patchGlobalI = 6 :=
  Historical.MinusOne.lggr_three_patch_all_green_global_red

theorem r19_coupled_two_edge_sound (s : CoupledSection)
    (shared : s.atU1 = s.atU2) (j1 : coupledJ1 s = 0) (j2 : coupledJ2 s = 0) :
    coupledI s = 0 ∧ s.atX = s.atU1 :=
  coupled_two_edge_nontrivial_kernels_sound.2.2 s shared j1 j2

end Aleph.GenerativeReconstruction

/-! ## Public theorem axiom census -/

#print axioms Aleph.GenerativeReconstruction.r17_c3_d1_d0_zero
#print axioms Aleph.GenerativeReconstruction.r17_equal_support_separates_exact_and_nonexact
#print axioms Aleph.GenerativeReconstruction.r17_scale_distrib
#print axioms Aleph.GenerativeReconstruction.r18_same_kernel_diff_image
#print axioms Aleph.GenerativeReconstruction.r19_coupled_two_edge_sound
#print axioms Aleph.GenerativeReconstruction.r19_lggr_all_green_global_red
#print axioms Aleph.GenerativeReconstruction.vL1_zero
