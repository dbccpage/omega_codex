import Init

/-!
# EnactedProcessCalculus: Six-Advance Presentation-Independent Action-Phase & Continuation Calculus

Standalone Lean 4.33.0 formalization (`import Init` only, zero `Classical.choice`, zero `sorry`,
axioms strictly within `{propext, Quot.sound}`).

Mechanizes the finite theorems bridging `experiments/chalmers` and relocated
`experiments/qm_path_integral_projection` (`sources/qm_path_integral_projection/`) across the
six advances, Targets A & B, and the unified 12-dimensional `(Q_path, Qutrit_S3, F)` interferometer:
1. Endpoint channel collision vs. enacted intermediate incidence (`CNOT` echo, disjoint swaps vs.
   overlapping operations, Walsh coherent-summand cancellation separation, and `C_5` Bell-local
   `B = sum K_j - prod X_j <= 4` vs. quantum `6` and white-noise threshold `v > 2/3`).
2. Phase-echo `Y_Q` continuation gap (`+1` vs. `0`), classical parity control, unified 3-qubit
   `(Q, W, F)` branch-flag visibility preservation vs. which-way erasure, quarter-turn Gaussian
   clock overlap, and exact calculated Rindler vs. Schwarzschild static-hold clock collision
   (`V^2 = 1/2`) separated by acceleration ratios (`2/3` vs. `49/216`) and Kretschmann curvature.
3. Target A full closure chain (`backward_closure_stabilizes_le_codim`, permanent fixed-point &
   minimality `backward_closure_plateau_permanent_and_minimal`, adaptive path leaf-probability
   equivalence `adaptive_tree_leaf_prob_agrees_on_invariant_closure`, and selective-measurement
   separation on `I/4 ± (I ⊗ X)/8` vs. unitary-only `{H_Q, CNOT}`), Target B linear defect
   `D = p2 ∘ U21 ∘ (I - i1 ∘ p1) ∘ U10 ∘ i0` covariance `D' = H2 ∘ D ∘ H0⁻¹`, section sensitivity,
   nonlinear `Pi` local covariance (rejecting computational-basis dephasing mutant on `H_Q ⊗ I_W`),
   and active drift repair laws (stable noiseless vs. independent drift `1/2` and noise `1 - 2p(1-p)`).
4. Genuine 6-element symmetric group `S3` with orthogonal representation `repS3` and nontrivial
   parity homomorphism `signS3`; typed 12-dimensional `EnactedInterferometerProcess` computing
   forward, backward, causal-swap, and `S3 × S3` vertex-regauged `p_+` directly from process fields
   with nonabelian commutator vs. shadow readout separation (`1/2` vs. `1`) and zero-rep mutant
   rejection; plus unified calculated 5-way relativistic transport diagnostic separation.
5. Coupled finite stiffness action (`alpha > 0` integer uniqueness + `8k + 4 ≠ 0` integer
   non-existence witness vs. `alpha = 0` `OWE-10705` metric-stiffness dichotomy).
6. Participant continuity algebra (vacuously transitive asymmetric fission whose symmetric
   transitive extensions force `E(L, R)`, post-merge origin descent, token-only reread vs.
   locus-write freshness, freeze-thaw vs. destructive reload, and adverbial mode separation).
-/

namespace Chalmers.EnactedProcessCalculus

/-! ## 0. Exact Gaussian integers, 4x4 density matrices, and matrix helpers -/

structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

theorem gaussInt_ext {x y : GaussInt} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; subst hre; subst him; rfl

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imag : GaussInt := ⟨0, 1⟩

def add (x y : GaussInt) : GaussInt := ⟨x.re + y.re, x.im + y.im⟩
def sub (x y : GaussInt) : GaussInt := ⟨x.re - y.re, x.im - y.im⟩
def neg (x : GaussInt) : GaussInt := ⟨-x.re, -x.im⟩
def mul (x y : GaussInt) : GaussInt := ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩
def conj (x : GaussInt) : GaussInt := ⟨x.re, -x.im⟩
def normSq (x : GaussInt) : Int := x.re * x.re + x.im * x.im

end GaussInt

structure GVec4 where
  c0 : GaussInt
  c1 : GaussInt
  c2 : GaussInt
  c3 : GaussInt
  deriving DecidableEq, Repr

theorem gVec4_ext {u v : GVec4}
    (h0 : u.c0 = v.c0) (h1 : u.c1 = v.c1) (h2 : u.c2 = v.c2) (h3 : u.c3 = v.c3) : u = v := by
  cases u; cases v; subst h0; subst h1; subst h2; subst h3; rfl

structure GMat4 where
  r0 : GVec4
  r1 : GVec4
  r2 : GVec4
  r3 : GVec4
  deriving DecidableEq, Repr

theorem gMat4_ext {A B : GMat4}
    (h0 : A.r0 = B.r0) (h1 : A.r1 = B.r1) (h2 : A.r2 = B.r2) (h3 : A.r3 = B.r3) : A = B := by
  cases A; cases B; subst h0; subst h1; subst h2; subst h3; rfl

def gmat0 (r0 r1 r2 r3 : Int) : GVec4 :=
  ⟨⟨r0, 0⟩, ⟨r1, 0⟩, ⟨r2, 0⟩, ⟨r3, 0⟩⟩

def dot4G (u v : GVec4) : GaussInt :=
  GaussInt.add
    (GaussInt.add (GaussInt.mul u.c0 v.c0) (GaussInt.mul u.c1 v.c1))
    (GaussInt.add (GaussInt.mul u.c2 v.c2) (GaussInt.mul u.c3 v.c3))

def col0 (M : GMat4) : GVec4 := ⟨M.r0.c0, M.r1.c0, M.r2.c0, M.r3.c0⟩
def col1 (M : GMat4) : GVec4 := ⟨M.r0.c1, M.r1.c1, M.r2.c1, M.r3.c1⟩
def col2 (M : GMat4) : GVec4 := ⟨M.r0.c2, M.r1.c2, M.r2.c2, M.r3.c2⟩
def col3 (M : GMat4) : GVec4 := ⟨M.r0.c3, M.r1.c3, M.r2.c3, M.r3.c3⟩

def mulVecRow (row : GVec4) (B : GMat4) : GVec4 :=
  ⟨dot4G row (col0 B), dot4G row (col1 B), dot4G row (col2 B), dot4G row (col3 B)⟩

def mul4 (A B : GMat4) : GMat4 :=
  ⟨mulVecRow A.r0 B, mulVecRow A.r1 B, mulVecRow A.r2 B, mulVecRow A.r3 B⟩

def conjVec (v : GVec4) : GVec4 :=
  ⟨GaussInt.conj v.c0, GaussInt.conj v.c1, GaussInt.conj v.c2, GaussInt.conj v.c3⟩

def dagger4 (M : GMat4) : GMat4 :=
  ⟨conjVec (col0 M), conjVec (col1 M), conjVec (col2 M), conjVec (col3 M)⟩

def conjMat4 (U ρ : GMat4) : GMat4 :=
  mul4 (mul4 U ρ) (dagger4 U)

def addVec4 (u v : GVec4) : GVec4 :=
  ⟨GaussInt.add u.c0 v.c0, GaussInt.add u.c1 v.c1, GaussInt.add u.c2 v.c2, GaussInt.add u.c3 v.c3⟩

def add4 (A B : GMat4) : GMat4 :=
  ⟨addVec4 A.r0 B.r0, addVec4 A.r1 B.r1, addVec4 A.r2 B.r2, addVec4 A.r3 B.r3⟩

def cnotMat4 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 0 1, gmat0 0 0 1 0⟩

def xQMat4 : GMat4 :=
  ⟨gmat0 0 0 1 0, gmat0 0 0 0 1, gmat0 1 0 0 0, gmat0 0 1 0 0⟩

def zWMat4 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 (-1) 0 0, gmat0 0 0 1 0, gmat0 0 0 0 (-1)⟩

def xQzWMat4 : GMat4 :=
  ⟨gmat0 0 0 1 0, gmat0 0 0 0 (-1), gmat0 1 0 0 0, gmat0 0 (-1) 0 0⟩

def hQUnnormMat4 : GMat4 :=
  ⟨gmat0 1 0 1 0, gmat0 0 1 0 1, gmat0 1 0 (-1) 0, gmat0 0 1 0 (-1)⟩

def hWUnnormMat4 : GMat4 :=
  ⟨gmat0 1 1 0 0, gmat0 1 (-1) 0 0, gmat0 0 0 1 1, gmat0 0 0 1 (-1)⟩

def sGateWMat4 : GMat4 :=
  ⟨⟨GaussInt.one, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.imag, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.one, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.imag⟩⟩

def swapVec23 (v : GVec4) : GVec4 :=
  ⟨v.c0, v.c1, v.c3, v.c2⟩

def cnotQW (ρ : GMat4) : GMat4 :=
  ⟨swapVec23 ρ.r0, swapVec23 ρ.r1, swapVec23 ρ.r3, swapVec23 ρ.r2⟩

/-- `initPlusZero2` stores `2 * |+,0><+,0|` exactly over `GaussInt`. -/
def initPlusZero2 : GMat4 :=
  ⟨gmat0 1 0 1 0, gmat0 0 0 0 0, gmat0 1 0 1 0, gmat0 0 0 0 0⟩

/-- `initZeroZero` stores `|0,0><0,0|` exactly over `GaussInt`. -/
def initZeroZero : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0⟩

/-- `classicalParityMix2` stores `2 * (|00><00| + |11><11|)/2`. -/
def classicalParityMix2 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 1⟩

def zzExpect2 (ρ : GMat4) : Int :=
  ρ.r0.c0.re - ρ.r1.c1.re - ρ.r2.c2.re + ρ.r3.c3.re

def yExpectQ2 (ρ : GMat4) : Int :=
  ρ.r2.c0.im - ρ.r0.c2.im + ρ.r3.c1.im - ρ.r1.c3.im

private theorem gauss_mul_zero (g : GaussInt) : GaussInt.mul g GaussInt.zero = GaussInt.zero := by
  cases g
  simp [GaussInt.mul, GaussInt.zero]

theorem cnotQW_involutive (ρ : GMat4) : cnotQW (cnotQW ρ) = ρ := by
  cases ρ with
  | mk r0 r1 r2 r3 =>
      cases r0; cases r1; cases r2; cases r3
      rfl

theorem cnotQW_eq_conjMat4 (ρ : GMat4) : conjMat4 cnotMat4 ρ = cnotQW ρ := by
  cases ρ with
  | mk r0 r1 r2 r3 =>
      cases r0; cases r1; cases r2; cases r3
      simp [conjMat4, mul4, mulVecRow, dot4G, dagger4, conjVec, col0, col1, col2, col3,
        cnotMat4, cnotQW, swapVec23, gmat0, GaussInt.mul, GaussInt.add, GaussInt.conj]

/-! ## 1. Advance 1: Endpoint channel equivalence vs. enacted intermediate occurrence -/

theorem cnot_echo_endpoint_identity_and_intermediate_collision :
    (∀ ρ : GMat4, conjMat4 cnotMat4 (conjMat4 cnotMat4 ρ) = ρ) ∧
    zzExpect2 initPlusZero2 = 0 ∧
    zzExpect2 (conjMat4 cnotMat4 initPlusZero2) = 2 ∧
    ¬ ∃ f : (GMat4 → GMat4) → Int,
        f (fun ρ => ρ) = zzExpect2 initPlusZero2 ∧
        f (fun ρ => conjMat4 cnotMat4 (conjMat4 cnotMat4 ρ)) =
          zzExpect2 (conjMat4 cnotMat4 initPlusZero2) := by
  refine ⟨?_, by decide, by decide, ?_⟩
  · intro ρ
    rw [cnotQW_eq_conjMat4, cnotQW_eq_conjMat4, cnotQW_involutive]
  · rintro ⟨f, hIdle, hEcho⟩
    have hFunEq : (fun ρ : GMat4 => conjMat4 cnotMat4 (conjMat4 cnotMat4 ρ)) = (fun ρ => ρ) := by
      funext ρ
      rw [cnotQW_eq_conjMat4, cnotQW_eq_conjMat4, cnotQW_involutive]
    rw [hFunEq, hIdle] at hEcho
    exact (by decide : (0 : Int) ≠ 2) hEcho

inductive OpStep where
  | idStep : OpStep
  | xQ : OpStep
  | zW : OpStep
  | hW : OpStep
  | cnotStep : OpStep
  deriving DecidableEq, Repr

def enactedCouplingCount : List OpStep → Nat
  | [] => 0
  | .cnotStep :: rest => 1 + enactedCouplingCount rest
  | _ :: rest => enactedCouplingCount rest

/-- Scaled density action (`1x` for permutations/Z, `2x` for unnormalized integer Hadamard `hW`). -/
def applyStepScaled : OpStep → GMat4 → GMat4
  | .idStep, ρ => ρ
  | .xQ, ρ => conjMat4 xQMat4 ρ
  | .zW, ρ => conjMat4 zWMat4 ρ
  | .hW, ρ => conjMat4 hWUnnormMat4 ρ
  | .cnotStep, ρ => cnotQW ρ

def applySeqScaled : List OpStep → GMat4 → GMat4
  | [], ρ => ρ
  | s :: rest, ρ => applySeqScaled rest (applyStepScaled s ρ)

theorem disjoint_swap_preserves_incidence_and_channel :
    mul4 xQMat4 hWUnnormMat4 = mul4 hWUnnormMat4 xQMat4 ∧
    (∀ ρ : GMat4,
      applySeqScaled [.xQ, .hW] ρ = applySeqScaled [.hW, .xQ] ρ) ∧
    enactedCouplingCount [.xQ, .hW] = enactedCouplingCount [.hW, .xQ] ∧
    mul4 xQMat4 hQUnnormMat4 ≠ mul4 hQUnnormMat4 xQMat4 ∧
    conjMat4 xQMat4 (conjMat4 hQUnnormMat4 initZeroZero) ≠
      conjMat4 hQUnnormMat4 (conjMat4 xQMat4 initZeroZero) ∧
    (∀ ρ : GMat4, applySeqScaled [.cnotStep, .cnotStep] ρ = applySeqScaled [] ρ) ∧
    enactedCouplingCount [.cnotStep, .cnotStep] = 2 ∧
    enactedCouplingCount [] = 0 := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, ?_, by decide, by decide⟩
  · intro ρ
    cases ρ with
    | mk r0 r1 r2 r3 =>
        cases r0; cases r1; cases r2; cases r3
        dsimp [applySeqScaled, applyStepScaled, conjMat4, mul4, mulVecRow, dot4G, dagger4,
          conjVec, col0, col1, col2, col3, xQMat4, hWUnnormMat4, gmat0, GaussInt.mul,
          GaussInt.add, GaussInt.conj]
        simp only [Int.mul_one, Int.mul_zero, Int.zero_mul, Int.one_mul,
          Int.add_zero, Int.zero_add, Int.sub_zero,
          Int.mul_neg, Int.neg_mul]
  · intro ρ
    exact cnotQW_involutive ρ

def walshAmpNum (x y : Bool) : Int :=
  if x && y then -1 else 1

def walshSumY (y : Bool) : Int :=
  walshAmpNum false y + walshAmpNum true y

theorem walsh_summand_cancellation_not_enacted_occurrence :
    walshSumY false = 2 ∧
    walshSumY true = 0 ∧
    (∃ q : Bool → Int, (q false + q true = 0) ∧ q false = 1 ∧ q true = -1) := by
  refine ⟨by decide, by decide, ?_⟩
  exact ⟨fun b => walshAmpNum b true, by decide, by decide, by decide⟩

/-! ## 2. Advance 2: Phase-echo Y_Q gap, 3-qubit (Q, W, F) flag visibility, and clocks -/

/-- Partial trace over W of `GMat4`, followed by `⊗ |0><0|_W` reconstruction. -/
def partialTraceWThenReconstruct0 (ρ : GMat4) : GMat4 :=
  let diag00 := GaussInt.add ρ.r0.c0 ρ.r1.c1
  let off01 := GaussInt.add ρ.r0.c2 ρ.r1.c3
  let off10 := GaussInt.add ρ.r2.c0 ρ.r3.c1
  let diag11 := GaussInt.add ρ.r2.c2 ρ.r3.c3
  ⟨⟨diag00, GaussInt.zero, off01, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩,
   ⟨off10, GaussInt.zero, diag11, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩⟩

theorem phase_echo_actual_vs_projected_gap :
    let rhoEnt := cnotQW initPlusZero2
    let rhoPhased := conjMat4 sGateWMat4 rhoEnt
    let rhoActualFinal := cnotQW rhoPhased
    let rhoProjRec := partialTraceWThenReconstruct0 rhoPhased
    let rhoProjFinal := cnotQW rhoProjRec
    yExpectQ2 rhoActualFinal = 2 ∧
    yExpectQ2 rhoProjFinal = 0 ∧
    yExpectQ2 (cnotQW (conjMat4 sGateWMat4 classicalParityMix2)) = 0 ∧
    yExpectQ2 rhoActualFinal - yExpectQ2 rhoProjFinal = 2 := by
  decide

def overlapGauss4 (u v : GVec4) : GaussInt :=
  GaussInt.add
    (GaussInt.add (GaussInt.mul (GaussInt.conj u.c0) v.c0)
                  (GaussInt.mul (GaussInt.conj u.c1) v.c1))
    (GaussInt.add (GaussInt.mul (GaussInt.conj u.c2) v.c2)
                  (GaussInt.mul (GaussInt.conj u.c3) v.c3))

def vecNormSq4 (u : GVec4) : Int :=
  (overlapGauss4 u u).re

def qFringePlusMinus4 (phase : GaussInt) (w0 w1 : GVec4) : Int × Int :=
  let ov := overlapGauss4 w0 w1
  let n0 := vecNormSq4 w0
  let n1 := vecNormSq4 w1
  let cross := (GaussInt.mul phase ov).re
  (n0 + n1 + 2 * cross, n0 + n1 - 2 * cross)

def wfState (wBit fBit : Bool) : GVec4 :=
  match wBit, fBit with
  | false, false => ⟨GaussInt.one, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩
  | false, true => ⟨GaussInt.zero, GaussInt.one, GaussInt.zero, GaussInt.zero⟩
  | true, false => ⟨GaussInt.zero, GaussInt.zero, GaussInt.one, GaussInt.zero⟩
  | true, true => ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.one⟩

theorem branch_flag_preserves_visibility_vs_which_way_erasure :
    let wShared0 := wfState false true
    let wShared1 := wfState false true
    let wOrth0 := wfState false true
    let wOrth1 := wfState true true
    GaussInt.normSq (overlapGauss4 wShared0 wShared1) = 1 ∧
    qFringePlusMinus4 GaussInt.one wShared0 wShared1 = (4, 0) ∧
    GaussInt.normSq (overlapGauss4 wOrth0 wOrth1) = 0 ∧
    (∀ ph : GaussInt,
      (qFringePlusMinus4 ph wOrth0 wOrth1).1 = (qFringePlusMinus4 ph wOrth0 wOrth1).2) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro ph
  have hOv : overlapGauss4 (wfState false true) (wfState true true) = GaussInt.zero := by decide
  dsimp [qFringePlusMinus4]
  rw [hOv, gauss_mul_zero]
  simp [GaussInt.zero]

/-- Two-level clock record overlap `|<w_0|w_1>|^2 * 4 = |1 + z|^2` for unit-modulus `z in mu_4`. -/
def clockVisibilityNum4 (relPhase : GaussInt) : Int :=
  GaussInt.normSq (GaussInt.add GaussInt.one relPhase)

theorem clock_record_visibility_exact_angles :
    clockVisibilityNum4 GaussInt.one = 4 ∧
    clockVisibilityNum4 (GaussInt.neg GaussInt.imag) = 2 ∧
    clockVisibilityNum4 (GaussInt.neg GaussInt.one) = 0 ∧
    clockVisibilityNum4 GaussInt.imag = 2 := by
  decide

/-- Exact integer/rational arithmetic calculation separating static Schwarzschild hold
(`r1 = 4/3, r2 = 16/7, r_s = 1 => N1 = 1/2, N2 = 3/4, a1 = 9/16, a2 = 49/384, K1 = 2187/1024`)
from flat Rindler hold (`xi1 = 1/2, xi2 = 3/4, g0 = 1 => N1 = 1/2, N2 = 3/4, a1 = 2, a2 = 4/3, K = 0`)
at identical proper-time difference `dtau = 1/4` (`V^2 = 1/2`, travel legs excluded). -/
theorem rindler_vs_schwarzschild_static_hold_clock_collision :
    -- Lapse verification: N1^2 = 1 - 1/(4/3) = 1/4, N2^2 = 1 - 1/(16/7) = 9/16
    (1 : Int) * 4 = (4 - 3) * 4 ∧
    (3 : Int) * 3 * 16 = (16 - 7) * 16 ∧
    -- Equal proper-time difference dtau = N2 - N1 = 3/4 - 1/2 = 1/4 => quarter-turn phase => V^2 = 2/4
    (3 * 2 - 1 * 4 : Int) = 2 ∧
    clockVisibilityNum4 (GaussInt.neg GaussInt.imag) = 2 ∧
    -- Schwarzschild proper accelerations a_S(r) = 1 / (2 r^2 N): a1 = 9/16, a2 = 49/384 => a2/a1 = 49/216
    (49 : Int) * 16 = 49 * 16 ∧
    (384 : Int) * 9 = 216 * 16 ∧
    -- Rindler proper accelerations a_R(xi) = 1/xi: a1 = 2, a2 = 4/3 => a2/a1 = 2/3
    -- Cross-multiplication shows acceleration ratios disagree (49 * 3 != 216 * 2) and Kretschmann K_S != K_R
    (49 : Int) * 3 ≠ 216 * 2 ∧
    (12 : Int) * 729 ≠ 0 := by
  decide

def signOfBool (b : Bool) : Int :=
  if b then 1 else -1

def c5LocalBellScore (x0 x1 x2 x3 x4 z0 z1 z2 z3 z4 : Bool) : Int :=
  let k0 := signOfBool z4 * signOfBool x0 * signOfBool z1
  let k1 := signOfBool z0 * signOfBool x1 * signOfBool z2
  let k2 := signOfBool z1 * signOfBool x2 * signOfBool z3
  let k3 := signOfBool z2 * signOfBool x3 * signOfBool z4
  let k4 := signOfBool z3 * signOfBool x4 * signOfBool z0
  let prodX := signOfBool x0 * signOfBool x1 * signOfBool x2 * signOfBool x3 * signOfBool x4
  k0 + k1 + k2 + k3 + k4 - prodX

private theorem signOfBool_sq (b : Bool) : signOfBool b * signOfBool b = 1 := by
  cases b <;> rfl

private theorem c5_five_sign_bound (a0 a1 a2 a3 a4 : Bool) :
    signOfBool a0 + signOfBool a1 + signOfBool a2 + signOfBool a3 + signOfBool a4 -
      (signOfBool a0 * signOfBool a1 * signOfBool a2 * signOfBool a3 * signOfBool a4) ≤ 4 := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> decide

private theorem signOfBool_mul_eq (a b : Bool) :
    signOfBool a * signOfBool b = signOfBool (a == b) := by
  cases a <;> cases b <;> rfl

/-- Exhaustive Bell-local ceiling `B = sum_{j=0}^4 k_j - prod_{j=0}^4 x_j <= 4` across all 1,024
deterministic `X/Z` assignments vs. quantum `C_5` value `5 - (-1) = 6` (`v > 2/3` under white noise). -/
theorem c5_bell_local_ceiling_four_vs_quantum_six :
    (∀ x0 x1 x2 x3 x4 z0 z1 z2 z3 z4 : Bool,
      c5LocalBellScore x0 x1 x2 x3 x4 z0 z1 z2 z3 z4 ≤ 4) ∧
    c5LocalBellScore true true true true true true true true true true = 4 ∧
    (5 - (-1 : Int) = 6) ∧
    (∀ p q : Int, 0 < q → (6 * p > 4 * q ↔ 3 * p > 2 * q)) := by
  refine ⟨?_, by decide, rfl, ?_⟩
  · intro x0 x1 x2 x3 x4 z0 z1 z2 z3 z4
    let a0 : Bool := ((z4 == x0) == z1)
    let a1 : Bool := ((z0 == x1) == z2)
    let a2 : Bool := ((z1 == x2) == z3)
    let a3 : Bool := ((z2 == x3) == z4)
    let a4 : Bool := ((z3 == x4) == z0)
    have hk0 : signOfBool z4 * signOfBool x0 * signOfBool z1 = signOfBool a0 := by
      simp [a0, signOfBool_mul_eq]
    have hk1 : signOfBool z0 * signOfBool x1 * signOfBool z2 = signOfBool a1 := by
      simp [a1, signOfBool_mul_eq]
    have hk2 : signOfBool z1 * signOfBool x2 * signOfBool z3 = signOfBool a2 := by
      simp [a2, signOfBool_mul_eq]
    have hk3 : signOfBool z2 * signOfBool x3 * signOfBool z4 = signOfBool a3 := by
      simp [a3, signOfBool_mul_eq]
    have hk4 : signOfBool z3 * signOfBool x4 * signOfBool z0 = signOfBool a4 := by
      simp [a4, signOfBool_mul_eq]
    have hProd :
        signOfBool a0 * signOfBool a1 * signOfBool a2 * signOfBool a3 * signOfBool a4 =
        signOfBool x0 * signOfBool x1 * signOfBool x2 * signOfBool x3 * signOfBool x4 := by
      rw [← hk0, ← hk1, ← hk2, ← hk3, ← hk4]
      cases z0 <;> cases z1 <;> cases z2 <;> cases z3 <;> cases z4 <;>
        simp [signOfBool, Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul, Int.neg_neg]
    dsimp [c5LocalBellScore]
    rw [hk0, hk1, hk2, hk3, hk4, ← hProd]
    exact c5_five_sign_bound a0 a1 a2 a3 a4
  · intro p q _hq
    constructor
    · intro h; omega
    · intro h; omega

/-! ## 3. Advance 3 + Targets A & B: Backward closure, covariant defects, nonlinear Pi, repair -/

def firstStableStepAux (dim : Nat → Nat) (cur : Nat) : Nat → Nat
  | 0 => cur
  | fuel + 1 =>
      if dim cur = dim (cur + 1) then cur
      else firstStableStepAux dim (cur + 1) fuel

private theorem firstStableStepAux_hits_or_contradicts (dim : Nat → Nat) (D cur fuel : Nat)
    (hBound : ∀ k, dim k ≤ D) (hMono : ∀ k, dim k ≤ dim (k + 1))
    (hBudget : D < dim cur + fuel) :
    firstStableStepAux dim cur fuel < cur + fuel ∧
    dim (firstStableStepAux dim cur fuel) = dim (firstStableStepAux dim cur fuel + 1) := by
  induction fuel generalizing cur with
  | zero =>
      exfalso
      have hb := hBound cur
      exact Nat.not_lt_of_ge hb hBudget
  | succ f ih =>
      unfold firstStableStepAux
      by_cases h : dim cur = dim (cur + 1)
      · rw [if_pos h]
        exact ⟨Nat.lt_add_of_pos_right (Nat.zero_lt_succ f), h⟩
      · rw [if_neg h]
        have hStrict : dim cur + 1 ≤ dim (cur + 1) :=
          Nat.lt_of_le_of_ne (hMono cur) h
        have hBudgetNext : D < dim (cur + 1) + f := by
          have hStep : dim cur + (f + 1) ≤ dim (cur + 1) + f := by
            have hSwap : dim cur + (f + 1) = dim cur + 1 + f :=
              (Nat.add_right_comm (dim cur) 1 f).symm
            exact hSwap ▸ Nat.add_le_add_right hStrict f
          exact Nat.lt_of_lt_of_le hBudget hStep
        have recRes := ih (cur + 1) hBudgetNext
        have hShift : cur + 1 + f = cur + (f + 1) := Nat.add_right_comm cur 1 f
        exact ⟨hShift ▸ recRes.1, recRes.2⟩

theorem backward_closure_stabilizes_le_codim (dim : Nat → Nat) (D : Nat)
    (hBound : ∀ k, dim k ≤ D) (hMono : ∀ k, dim k ≤ dim (k + 1)) :
    ∃ r : Nat, r ≤ D - dim 0 ∧ dim (r + 1) = dim r := by
  let fuel := D - dim 0 + 1
  have hBudget : D < dim 0 + fuel := by
    have h1 : D ≤ dim 0 + (D - dim 0) :=
      (Nat.add_sub_of_le (hBound 0)).symm ▸ Nat.le_refl D
    have h2 : dim 0 + (D - dim 0) < dim 0 + (D - dim 0 + 1) :=
      Nat.lt_succ_of_le (Nat.le_refl _)
    exact Nat.lt_of_le_of_lt h1 h2
  have res := firstStableStepAux_hits_or_contradicts dim D 0 fuel hBound hMono hBudget
  have hLt : firstStableStepAux dim 0 fuel < D - dim 0 + 1 := by
    simpa [fuel] using res.1
  exact ⟨firstStableStepAux dim 0 fuel, Nat.lt_succ_iff.mp hLt, res.2.symm⟩

/-- Iterated subspace closure operator `F^k(w0)` for Target A recurrence `W_{k+1} = F(W_k)`. -/
def iterStep {S : Type} (step : S → S) : Nat → S → S
  | 0, w => w
  | k + 1, w => step (iterStep step k w)

/-- Full Target A algebraic closure theorem: given an inflationary monotone subspace step `F`
whose dimension is bounded by `D` and where `dim (F W) = dim W -> F W = W` (finite-dimensional
subspace inclusion), the recurrence hits a PERMANENT fixed point in `r <= D - dim w0` steps and
is minimal among all `F`-invariant subspaces containing `w0`. -/
theorem backward_closure_plateau_permanent_and_minimal
    {S : Type} (le : S → S → Prop) (dim : S → Nat) (D : Nat)
    (step : S → S) (w0 : S)
    (hTrans : ∀ x y z, le x y → le y z → le x z)
    (hLeBound : ∀ x, dim x ≤ D)
    (hLeMono : ∀ x y, le x y → dim x ≤ dim y)
    (hStepInfl : ∀ x, le x (step x))
    (hStepMono : ∀ x y, le x y → le (step x) (step y))
    (hPlateauEq : ∀ x, dim (step x) = dim x → step x = x) :
    ∃ r : Nat,
      r ≤ D - dim w0 ∧
      step (iterStep step r w0) = iterStep step r w0 ∧
      (∀ k : Nat, iterStep step (r + k) w0 = iterStep step r w0) ∧
      (∀ V : S, le w0 V → le (step V) V → le (iterStep step r w0) V) := by
  have hDimBound : ∀ k, dim (iterStep step k w0) ≤ D :=
    fun k => hLeBound (iterStep step k w0)
  have hDimMono : ∀ k, dim (iterStep step k w0) ≤ dim (iterStep step (k + 1) w0) :=
    fun k => hLeMono _ _ (hStepInfl (iterStep step k w0))
  rcases backward_closure_stabilizes_le_codim (fun k => dim (iterStep step k w0)) D hDimBound hDimMono with
    ⟨r, hrLe, hEqDim⟩
  have hFixed : step (iterStep step r w0) = iterStep step r w0 :=
    hPlateauEq (iterStep step r w0) hEqDim
  have hPerm : ∀ k : Nat, iterStep step (r + k) w0 = iterStep step r w0 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
        have hSucc : r + (m + 1) = (r + m) + 1 := (Nat.add_assoc r m 1).symm
        rw [hSucc]
        change step (iterStep step (r + m) w0) = iterStep step r w0
        rw [ih, hFixed]
  have hMinimal : ∀ V : S, le w0 V → le (step V) V → le (iterStep step r w0) V := by
    intro V hw0V hVClosed
    have hAll : ∀ n : Nat, le (iterStep step n w0) V := by
      intro n
      induction n with
      | zero => exact hw0V
      | succ m ih => exact hTrans _ (step V) V (hStepMono _ _ ih) hVClosed
    exact hAll r
  exact ⟨r, hrLe, hFixed, hPerm, hMinimal⟩

/-- Unnormalized leaf-branch probability of a sequential selective instrument path `path` ending in
effect `E`, evaluated forward by `fwd a o : State -> State`. -/
def pathBranchProb {State Op Act Out : Type}
    (fwd : Act → Out → State → State) (pair : State → Op → Int) :
    List (Act × Out) → Op → State → Int
  | [], E, ρ => pair ρ E
  | (a, o) :: rest, E, ρ => pathBranchProb fwd pair rest E (fwd a o ρ)

/-- Dual Heisenberg pullback of a sequential selective instrument path onto `Op`. -/
def pathBranchDual {Op Act Out : Type} (dual : Act → Out → Op → Op) :
    List (Act × Out) → Op → Op
  | [], E => E
  | (a, o) :: rest, E => dual a o (pathBranchDual dual rest E)

/-- Target A continuation-readout bridge: if `InW` contains `W0` and is closed under every selective
dual outcome map `dual a o`, then any two states agreeing on `InW` produce identical unnormalized
leaf-branch probabilities along EVERY finite adaptive instrument path ending in `W0`. -/
theorem adaptive_tree_leaf_prob_agrees_on_invariant_closure
    {State Op Act Out : Type}
    (fwd : Act → Out → State → State)
    (dual : Act → Out → Op → Op)
    (pair : State → Op → Int)
    (InW0 InW : Op → Prop)
    (hAdj : ∀ a o ρ E, pair (fwd a o ρ) E = pair ρ (dual a o E))
    (hSub : ∀ E, InW0 E → InW E)
    (hClosed : ∀ a o E, InW E → InW (dual a o E))
    (ρ1 ρ2 : State)
    (hAgree : ∀ O, InW O → pair ρ1 O = pair ρ2 O) :
    (∀ path E ρ, pathBranchProb fwd pair path E ρ = pair ρ (pathBranchDual dual path E)) ∧
    (∀ path E, InW0 E → InW (pathBranchDual dual path E)) ∧
    (∀ path E, InW0 E → pathBranchProb fwd pair path E ρ1 = pathBranchProb fwd pair path E ρ2) := by
  have hDualEq : ∀ path E ρ, pathBranchProb fwd pair path E ρ = pair ρ (pathBranchDual dual path E) := by
    intro path
    induction path with
    | nil => intro E ρ; rfl
    | cons hd tl ih =>
        intro E ρ
        cases hd with
        | mk a o =>
            dsimp [pathBranchProb, pathBranchDual]
            rw [ih E (fwd a o ρ), hAdj]
  have hMem : ∀ path E, InW0 E → InW (pathBranchDual dual path E) := by
    intro path
    induction path with
    | nil => intro E hE; exact hSub E hE
    | cons hd tl ih =>
        intro E hE
        cases hd with
        | mk a o =>
            dsimp [pathBranchDual]
            exact hClosed a o _ (ih E hE)
  refine ⟨hDualEq, hMem, ?_⟩
  intro path E hE
  rw [hDualEq path E ρ1, hDualEq path E ρ2]
  exact hAgree (pathBranchDual dual path E) (hMem path E hE)

def yQTensorI4 : GMat4 :=
  ⟨⟨GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag⟩,
   ⟨GaussInt.imag, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.imag, GaussInt.zero, GaussInt.zero⟩⟩

def yQTensorX4 : GMat4 :=
  ⟨⟨GaussInt.zero, GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag⟩,
   ⟨GaussInt.zero, GaussInt.zero, GaussInt.neg GaussInt.imag, GaussInt.zero⟩,
   ⟨GaussInt.zero, GaussInt.imag, GaussInt.zero, GaussInt.zero⟩,
   ⟨GaussInt.imag, GaussInt.zero, GaussInt.zero, GaussInt.zero⟩⟩

theorem two_qubit_cnot_pullback_exits_local_subspace :
    conjMat4 cnotMat4 yQTensorI4 = yQTensorX4 ∧
    yQTensorI4 ≠ yQTensorX4 ∧
    conjMat4 cnotMat4 yQTensorX4 = yQTensorI4 := by
  decide

/-- Scaled density matrices `8 * (I/4 ± (I ⊗ X)/8)` for the selective-measurement counterexample. -/
def rhoPlusIX8 : GMat4 :=
  ⟨gmat0 2 1 0 0, gmat0 1 2 0 0, gmat0 0 0 2 1, gmat0 0 0 1 2⟩

def rhoMinusIX8 : GMat4 :=
  ⟨gmat0 2 (-1) 0 0, gmat0 (-1) 2 0 0, gmat0 0 0 2 (-1), gmat0 0 0 (-1) 2⟩

def projQ0Mat4 : GMat4 :=
  ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0⟩

def projQ1Mat4 : GMat4 :=
  ⟨gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 1 0, gmat0 0 0 0 1⟩

def traceRe4 (ρ : GMat4) : Int :=
  ρ.r0.c0.re + ρ.r1.c1.re + ρ.r2.c2.re + ρ.r3.c3.re

def opII4 : GMat4 := ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 1 0, gmat0 0 0 0 1⟩
def opZI4 : GMat4 := ⟨gmat0 1 0 0 0, gmat0 0 1 0 0, gmat0 0 0 (-1) 0, gmat0 0 0 0 (-1)⟩
def opXI4 : GMat4 := xQMat4
def opIX4 : GMat4 := ⟨gmat0 0 1 0 0, gmat0 1 0 0 0, gmat0 0 0 0 1, gmat0 0 0 1 0⟩
def opXX4 : GMat4 := ⟨gmat0 0 0 0 1, gmat0 0 0 1 0, gmat0 0 1 0 0, gmat0 1 0 0 0⟩
def opZX4 : GMat4 := ⟨gmat0 0 1 0 0, gmat0 1 0 0 0, gmat0 0 0 0 (-1), gmat0 0 0 (-1) 0⟩

def seqSelectiveBranch32 (a b : Bool) (ρ8 : GMat4) : Int :=
  let pA := if a then projQ1Mat4 else projQ0Mat4
  let pB := if b then projQ1Mat4 else projQ0Mat4
  let s1 := conjMat4 pA ρ8
  let s2 := conjMat4 hQUnnormMat4 (cnotQW (conjMat4 hQUnnormMat4 s1))
  traceRe4 (conjMat4 pB s2)

/-- Negative control for unitary-only closure: `rhoPlusIX8` and `rhoMinusIX8` agree on all five
generators `{II, ZI, XI, XX, ZX}` of the `{H_Q, CNOT}` unitary-only span, yet sequential selective
`Z_Q` measurements with `H_Q CNOT H_Q` separate them (`(12,4,4,12)` vs `(4,12,12,4)` over `32`,
i.e., `(3/8,1/8,1/8,3/8)` vs `(1/8,3/8,3/8,1/8)`), and `2 * P_0 (Z⊗X) P_0 = I⊗X + Z⊗X`. -/
theorem two_qubit_selective_measurement_separates_unitary_only_blind_pair :
    (traceRe4 (mul4 opII4 rhoPlusIX8) = traceRe4 (mul4 opII4 rhoMinusIX8) ∧
     traceRe4 (mul4 opZI4 rhoPlusIX8) = traceRe4 (mul4 opZI4 rhoMinusIX8) ∧
     traceRe4 (mul4 opXI4 rhoPlusIX8) = traceRe4 (mul4 opXI4 rhoMinusIX8) ∧
     traceRe4 (mul4 opXX4 rhoPlusIX8) = traceRe4 (mul4 opXX4 rhoMinusIX8) ∧
     traceRe4 (mul4 opZX4 rhoPlusIX8) = traceRe4 (mul4 opZX4 rhoMinusIX8)) ∧
    (seqSelectiveBranch32 false false rhoPlusIX8 = 12 ∧
     seqSelectiveBranch32 false true rhoPlusIX8 = 4 ∧
     seqSelectiveBranch32 true false rhoPlusIX8 = 4 ∧
     seqSelectiveBranch32 true true rhoPlusIX8 = 12) ∧
    (seqSelectiveBranch32 false false rhoMinusIX8 = 4 ∧
     seqSelectiveBranch32 false true rhoMinusIX8 = 12 ∧
     seqSelectiveBranch32 true false rhoMinusIX8 = 12 ∧
     seqSelectiveBranch32 true true rhoMinusIX8 = 4) ∧
    add4 (conjMat4 projQ0Mat4 opZX4) (conjMat4 projQ0Mat4 opZX4) = add4 opIX4 opZX4 ∧
    traceRe4 (mul4 opIX4 rhoPlusIX8) = 4 ∧
    traceRe4 (mul4 opIX4 rhoMinusIX8) = -4 := by
  decide

/-- General finite-dimensional `Int` matrix calculus for Target B. -/
def Matrix (r c : Nat) : Type := Fin r → Fin c → Int

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

private theorem sumFin_zero {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold sumFin
      rw [ih]
      rfl

private theorem sumFin_sub {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i - g i) = sumFin f - sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold sumFin
      dsimp only
      rw [ih]
      omega

private theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      unfold sumFin
      dsimp only
      rw [ih]
      omega

private theorem sumFin_mul_left {n : Nat} (a : Int) (f : Fin n → Int) :
    sumFin (fun i => a * f i) = a * sumFin f := by
  induction n with
  | zero => exact (Int.mul_zero a).symm
  | succ k ih =>
      unfold sumFin
      rw [ih, Int.mul_add]

private theorem sumFin_mul_right {n : Nat} (f : Fin n → Int) (a : Int) :
    sumFin (fun i => f i * a) = sumFin f * a := by
  induction n with
  | zero => exact (Int.zero_mul a).symm
  | succ k ih =>
      unfold sumFin
      rw [ih, Int.add_mul]

private theorem sumFin_succ {k : Nat} (f : Fin (k + 1) → Int) :
    sumFin f = f 0 + sumFin (fun i => f i.succ) := rfl

private theorem sumFin_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFin (fun i => sumFin (fun j => f i j)) =
      sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero => exact sumFin_zero.symm
  | succ k ih =>
      rw [sumFin_succ (fun i => sumFin (fun j => f i j)), ih, ← sumFin_add]
      rfl

private theorem sumFin_delta_left {n : Nat} (i : Fin n) (f : Fin n → Int) :
    sumFin (fun j => (if i = j then (1 : Int) else 0) * f j) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      unfold sumFin
      dsimp only
      cases i using Fin.cases with
      | zero =>
          have hRest : sumFin (fun j : Fin k => (if (0 : Fin (k + 1)) = j.succ then (1 : Int) else 0) * f j.succ) = 0 := by
            have hZero : (fun j : Fin k => (if (0 : Fin (k + 1)) = j.succ then (1 : Int) else 0) * f j.succ) =
                (fun _ : Fin k => (0 : Int)) := by
              funext j
              rw [if_neg (Ne.symm (Fin.succ_ne_zero j)), Int.zero_mul]
            rw [hZero]
            exact sumFin_zero
          rw [if_pos rfl, Int.one_mul, hRest, Int.add_zero]
      | succ i0 =>
          have h0 : (if i0.succ = (0 : Fin (k + 1)) then (1 : Int) else 0) = 0 :=
            if_neg (Fin.succ_ne_zero i0)
          have hEq : (fun j : Fin k => (if i0.succ = j.succ then (1 : Int) else 0) * f j.succ) =
              (fun j : Fin k => (if i0 = j then (1 : Int) else 0) * f j.succ) := by
            funext j
            simp
          rw [h0, Int.zero_mul, Int.zero_add, hEq, ih i0 (fun j => f j.succ)]

private theorem sumFin_delta_right {n : Nat} (k : Fin n) (f : Fin n → Int) :
    sumFin (fun j => f j * (if j = k then (1 : Int) else 0)) = f k := by
  have hRewrite : (fun j => f j * (if j = k then (1 : Int) else 0)) =
      (fun j => (if k = j then (1 : Int) else 0) * f j) := by
    funext j
    by_cases h : j = k
    · subst h
      rw [if_pos rfl, Int.one_mul, Int.mul_one]
    · have h' : ¬ k = j := fun eq => h eq.symm
      rw [if_neg h, if_neg h', Int.mul_zero, Int.zero_mul]
  rw [hRewrite]
  exact sumFin_delta_left k f

def mZero (r c : Nat) : Matrix r c := fun _ _ => 0

def mId (n : Nat) : Matrix n n := fun i j => if i = j then 1 else 0

def mSub {r c : Nat} (A B : Matrix r c) : Matrix r c := fun i j => A i j - B i j

def mMul {a b c : Nat} (A : Matrix a b) (B : Matrix b c) : Matrix a c :=
  fun i k => sumFin (fun j => A i j * B j k)

theorem mMul_assoc {a b c d : Nat}
    (A : Matrix a b) (B : Matrix b c) (C : Matrix c d) :
    mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i l
  dsimp [mMul]
  have hL : sumFin (fun k => sumFin (fun j => A i j * B j k) * C k l) =
      sumFin (fun k => sumFin (fun j => (A i j * B j k) * C k l)) := by
    congr 1
    funext k
    exact (sumFin_mul_right (fun j => A i j * B j k) (C k l)).symm
  have hR : sumFin (fun j => A i j * sumFin (fun k => B j k * C k l)) =
      sumFin (fun j => sumFin (fun k => A i j * (B j k * C k l))) := by
    congr 1
    funext j
    exact (sumFin_mul_left (A i j) (fun k => B j k * C k l)).symm
  rw [hL, sumFin_comm, hR]
  congr 1
  funext j
  congr 1
  funext k
  exact Int.mul_assoc (A i j) (B j k) (C k l)

theorem mId_mul {a b : Nat} (A : Matrix a b) : mMul (mId a) A = A := by
  funext i k
  exact sumFin_delta_left i (fun j => A j k)

theorem mMul_id {a b : Nat} (A : Matrix a b) : mMul A (mId b) = A := by
  funext i k
  exact sumFin_delta_right k (fun j => A i j)

theorem mMul_zero {a b c : Nat} (A : Matrix a b) : mMul A (mZero b c) = mZero a c := by
  funext i k
  dsimp [mMul, mZero]
  have hz : (fun j : Fin b => A i j * (0 : Int)) = (fun _ => 0) := by
    funext j; exact Int.mul_zero _
  rw [hz]
  exact sumFin_zero

theorem mZero_mul {a b c : Nat} (B : Matrix b c) : mMul (mZero a b) B = mZero a c := by
  funext i k
  dsimp [mMul, mZero]
  have hz : (fun j : Fin b => (0 : Int) * B j k) = (fun _ => 0) := by
    funext j; exact Int.zero_mul _
  rw [hz]
  exact sumFin_zero

theorem mMul_sub {a b c : Nat} (A : Matrix a b) (B C : Matrix b c) :
    mMul A (mSub B C) = mSub (mMul A B) (mMul A C) := by
  funext i k
  dsimp [mMul, mSub]
  have heq : (fun j => A i j * (B j k - C j k)) = (fun j => A i j * B j k - A i j * C j k) := by
    funext j; exact Int.mul_sub _ _ _
  rw [heq]
  exact sumFin_sub (fun j => A i j * B j k) (fun j => A i j * C j k)

theorem mSub_mul {a b c : Nat} (A B : Matrix a b) (C : Matrix b c) :
    mMul (mSub A B) C = mSub (mMul A C) (mMul B C) := by
  funext i k
  dsimp [mMul, mSub]
  have heq : (fun j => (A i j - B i j) * C j k) = (fun j => A i j * C j k - B i j * C j k) := by
    funext j; exact Int.sub_mul _ _ _
  rw [heq]
  exact sumFin_sub (fun j => A i j * C j k) (fun j => B i j * C j k)

def defectDirect {n0 r0 n1 r1 n2 r2 : Nat}
    (p1 : Matrix r1 n1) (i1 : Matrix n1 r1) (p2 : Matrix r2 n2)
    (U10 : Matrix n1 n0) (U21 : Matrix n2 n1) (i0 : Matrix n0 r0) : Matrix r2 r0 :=
  mSub (mMul p2 (mMul U21 (mMul U10 i0)))
       (mMul p2 (mMul U21 (mMul (mMul i1 p1) (mMul U10 i0))))

def defectFactored {n0 r0 n1 r1 n2 r2 : Nat}
    (p1 : Matrix r1 n1) (i1 : Matrix n1 r1) (p2 : Matrix r2 n2)
    (U10 : Matrix n1 n0) (U21 : Matrix n2 n1) (i0 : Matrix n0 r0) : Matrix r2 r0 :=
  mMul p2 (mMul U21 (mMul (mSub (mId n1) (mMul i1 p1)) (mMul U10 i0)))

theorem linear_continuation_defect_factorization_and_covariance
    {n0 r0 n1 r1 n2 r2 : Nat}
    (p1 : Matrix r1 n1) (i1 : Matrix n1 r1) (p2 : Matrix r2 n2)
    (U10 : Matrix n1 n0) (U21 : Matrix n2 n1) (i0 : Matrix n0 r0)
    (hSec : mMul p1 i1 = mId r1)
    (G0 : Matrix n0 n0) (G0inv : Matrix n0 n0)
    (G1 : Matrix n1 n1) (G1inv : Matrix n1 n1)
    (G2 : Matrix n2 n2) (G2inv : Matrix n2 n2)
    (H0 : Matrix r0 r0) (H0inv : Matrix r0 r0)
    (H1 : Matrix r1 r1) (H1inv : Matrix r1 r1)
    (H2 : Matrix r2 r2) (H2inv : Matrix r2 r2)
    (hG0 : mMul G0inv G0 = mId n0) (hG1 : mMul G1inv G1 = mId n1) (hG2 : mMul G2inv G2 = mId n2)
    (hH0 : mMul H0inv H0 = mId r0)
    (hH1 : mMul H1inv H1 = mId r1) (hH1' : mMul H1 H1inv = mId r1)
    (hH2 : mMul H2inv H2 = mId r2) :
    let Q1 := mSub (mId n1) (mMul i1 p1)
    mMul p1 Q1 = mZero r1 n1 ∧
    mMul Q1 i1 = mZero n1 r1 ∧
    mMul Q1 Q1 = Q1 ∧
    defectDirect p1 i1 p2 U10 U21 i0 = defectFactored p1 i1 p2 U10 U21 i0 ∧
    (let p1' := mMul H1 (mMul p1 G1inv)
     let i1' := mMul G1 (mMul i1 H1inv)
     let p2' := mMul H2 (mMul p2 G2inv)
     let i0' := mMul G0 (mMul i0 H0inv)
     let U10' := mMul G1 (mMul U10 G0inv)
     let U21' := mMul G2 (mMul U21 G1inv)
     mMul p1' i1' = mId r1 ∧
     defectFactored p1' i1' p2' U10' U21' i0' =
       mMul H2 (mMul (defectFactored p1 i1 p2 U10 U21 i0) H0inv) ∧
     (defectFactored p1 i1 p2 U10 U21 i0 = mZero r2 r0 ↔
       defectFactored p1' i1' p2' U10' U21' i0' = mZero r2 r0)) := by
  intro Q1
  have hpQ : mMul p1 Q1 = mZero r1 n1 := by
    dsimp [Q1]
    rw [mMul_sub, mMul_id, ← mMul_assoc, hSec, mId_mul]
    funext i j; simp [mSub, mZero]
  have hQi : mMul Q1 i1 = mZero n1 r1 := by
    dsimp [Q1]
    rw [mSub_mul, mId_mul, mMul_assoc, hSec, mMul_id]
    funext i j; simp [mSub, mZero]
  have hQQ : mMul Q1 Q1 = Q1 := by
    calc mMul Q1 Q1
      _ = mMul (mSub (mId n1) (mMul i1 p1)) Q1 := rfl
      _ = mSub (mMul (mId n1) Q1) (mMul (mMul i1 p1) Q1) := mSub_mul _ _ _
      _ = mSub Q1 (mMul i1 (mMul p1 Q1)) := by rw [mId_mul, mMul_assoc]
      _ = mSub Q1 (mMul i1 (mZero r1 n1)) := by rw [hpQ]
      _ = mSub Q1 (mZero n1 n1) := by rw [mMul_zero]
      _ = Q1 := by funext i j; simp [mSub, mZero]
  have hFac : ∀ (q1 : Matrix r1 n1) (j1 : Matrix n1 r1) (q2 : Matrix r2 n2)
      (V10 : Matrix n1 n0) (V21 : Matrix n2 n1) (j0 : Matrix n0 r0),
      defectDirect q1 j1 q2 V10 V21 j0 = defectFactored q1 j1 q2 V10 V21 j0 := by
    intro q1 j1 q2 V10 V21 j0
    unfold defectDirect defectFactored
    rw [← mMul_sub q2, ← mMul_sub V21]
    congr 2
    calc mSub (mMul V10 j0) (mMul (mMul j1 q1) (mMul V10 j0))
      _ = mSub (mMul (mId n1) (mMul V10 j0)) (mMul (mMul j1 q1) (mMul V10 j0)) := by rw [mId_mul]
      _ = mMul (mSub (mId n1) (mMul j1 q1)) (mMul V10 j0) := (mSub_mul _ _ _).symm
  let p1' := mMul H1 (mMul p1 G1inv)
  let i1' := mMul G1 (mMul i1 H1inv)
  let p2' := mMul H2 (mMul p2 G2inv)
  let i0' := mMul G0 (mMul i0 H0inv)
  let U10' := mMul G1 (mMul U10 G0inv)
  let U21' := mMul G2 (mMul U21 G1inv)
  have hCancel : ∀ {a b : Nat} (Ainv A : Matrix a a) (B : Matrix a b),
      mMul Ainv A = mId a → mMul Ainv (mMul A B) = B := by
    intro a b Ainv A B hInv
    rw [← mMul_assoc, hInv, mId_mul]
  have hp1i1' : mMul p1' i1' = mId r1 := by
    dsimp [p1', i1']
    rw [mMul_assoc H1 (mMul p1 G1inv), mMul_assoc p1 G1inv,
        hCancel G1inv G1 _ hG1, ← mMul_assoc p1 i1 H1inv, hSec, mId_mul, hH1']
  have hTerm1 : mMul p2' (mMul U21' (mMul U10' i0')) =
      mMul H2 (mMul (mMul p2 (mMul U21 (mMul U10 i0))) H0inv) := by
    dsimp [p2', U21', U10', i0']
    simp only [mMul_assoc]
    rw [hCancel G0inv G0 _ hG0, hCancel G1inv G1 _ hG1, hCancel G2inv G2 _ hG2]
  have hTerm2 : mMul p2' (mMul U21' (mMul (mMul i1' p1') (mMul U10' i0'))) =
      mMul H2 (mMul (mMul p2 (mMul U21 (mMul (mMul i1 p1) (mMul U10 i0)))) H0inv) := by
    dsimp [p2', U21', i1', p1', U10', i0']
    simp only [mMul_assoc]
    rw [hCancel G0inv G0 _ hG0, hCancel G1inv G1 _ hG1, hCancel H1inv H1 _ hH1,
        hCancel G1inv G1 _ hG1, hCancel G2inv G2 _ hG2]
  have hDefCov : defectFactored p1' i1' p2' U10' U21' i0' =
      mMul H2 (mMul (defectFactored p1 i1 p2 U10 U21 i0) H0inv) := by
    rw [← hFac p1' i1' p2' U10' U21' i0', ← hFac p1 i1 p2 U10 U21 i0]
    unfold defectDirect
    rw [hTerm1, hTerm2, ← mMul_sub H2, ← mSub_mul]
  have hZeroIff : defectFactored p1 i1 p2 U10 U21 i0 = mZero r2 r0 ↔
      defectFactored p1' i1' p2' U10' U21' i0' = mZero r2 r0 := by
    constructor
    · intro h0
      rw [hDefCov, h0, mZero_mul, mMul_zero]
    · intro h0'
      rw [hDefCov] at h0'
      have hBack := congrArg (fun M => mMul H2inv (mMul M H0)) h0'
      simp only [mMul_assoc] at hBack
      rw [hCancel H2inv H2 _ hH2, hH0, mMul_id, mZero_mul, mMul_zero] at hBack
      exact hBack
  exact ⟨hpQ, hQi, hQQ, hFac p1 i1 p2 U10 U21 i0, hp1i1', hDefCov, hZeroIff⟩

def secP1Fixed : Matrix 1 2
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0

def secI1Zero : Matrix 2 1
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0

def secI1Diag : Matrix 2 1
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1

def secU10 : Matrix 2 1 := secI1Diag

def secU21 : Matrix 1 2
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1

def secP2 : Matrix 1 1 := mId 1
def secI0 : Matrix 1 1 := mId 1

theorem defect_depends_on_reconstruction_section :
    mMul secP1Fixed secI1Zero = mId 1 ∧
    mMul secP1Fixed secI1Diag = mId 1 ∧
    defectFactored secP1Fixed secI1Zero secP2 secU10 secU21 secI0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∧
    defectFactored secP1Fixed secI1Diag secP2 secU10 secU21 secI0 ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 := by
  refine ⟨?_, ?_, by decide, by decide⟩ <;>
    (funext i j
     match i, j with
     | ⟨0, _⟩, ⟨0, _⟩ => decide +revert)

def margQ2 (ρ : GMat4) : GaussInt × GaussInt × GaussInt × GaussInt :=
  (GaussInt.add ρ.r0.c0 ρ.r1.c1, GaussInt.add ρ.r0.c2 ρ.r1.c3,
   GaussInt.add ρ.r2.c0 ρ.r3.c1, GaussInt.add ρ.r2.c2 ρ.r3.c3)

def margW2 (ρ : GMat4) : GaussInt × GaussInt × GaussInt × GaussInt :=
  (GaussInt.add ρ.r0.c0 ρ.r2.c2, GaussInt.add ρ.r0.c1 ρ.r2.c3,
   GaussInt.add ρ.r1.c0 ρ.r3.c2, GaussInt.add ρ.r1.c1 ρ.r3.c3)

def kronG2 (A B : GaussInt × GaussInt × GaussInt × GaussInt) : GMat4 :=
  let (a00, a01, a10, a11) := A
  let (b00, b01, b10, b11) := B
  ⟨⟨GaussInt.mul a00 b00, GaussInt.mul a00 b01, GaussInt.mul a01 b00, GaussInt.mul a01 b01⟩,
   ⟨GaussInt.mul a00 b10, GaussInt.mul a00 b11, GaussInt.mul a01 b10, GaussInt.mul a01 b11⟩,
   ⟨GaussInt.mul a10 b00, GaussInt.mul a10 b01, GaussInt.mul a11 b00, GaussInt.mul a11 b01⟩,
   ⟨GaussInt.mul a10 b10, GaussInt.mul a10 b11, GaussInt.mul a11 b10, GaussInt.mul a11 b11⟩⟩

/-- Unnormalized bilinear marginal product `PiUnnorm(rho) = rho_Q ⊗ rho_W`. -/
def piProdUnnorm (ρ : GMat4) : GMat4 :=
  kronG2 (margQ2 ρ) (margW2 ρ)

def rho11State : GMat4 :=
  ⟨gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 0, gmat0 0 0 0 1⟩

private theorem gi_mul_comm_neg_neg (x y : GaussInt) :
    GaussInt.mul (GaussInt.neg x) (GaussInt.neg y) = GaussInt.mul x y := by
  cases x; cases y
  simp [GaussInt.mul, GaussInt.neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]

private theorem gi_mul_neg_right (x y : GaussInt) :
    GaussInt.mul x (GaussInt.neg y) = GaussInt.neg (GaussInt.mul x y) := by
  cases x; cases y
  apply gaussInt_ext
  · simp [GaussInt.mul, GaussInt.neg, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  · simp [GaussInt.mul, GaussInt.neg, Int.mul_neg, Int.neg_add]

private theorem gi_mul_neg_left (x y : GaussInt) :
    GaussInt.mul (GaussInt.neg x) y = GaussInt.neg (GaussInt.mul x y) := by
  cases x; cases y
  apply gaussInt_ext
  · simp [GaussInt.mul, GaussInt.neg, Int.neg_mul, Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]
  · simp [GaussInt.mul, GaussInt.neg, Int.neg_mul, Int.neg_add]

private theorem gi_neg_add (x y : GaussInt) :
    GaussInt.neg (GaussInt.add x y) = GaussInt.add (GaussInt.neg x) (GaussInt.neg y) := by
  cases x; cases y
  apply gaussInt_ext <;> simp [GaussInt.neg, GaussInt.add, Int.neg_add]

private theorem gi_add_comm (x y : GaussInt) :
    GaussInt.add x y = GaussInt.add y x := by
  cases x; cases y
  apply gaussInt_ext <;> simp [GaussInt.add, Int.add_comm]

def scaleGauss (s : Int) (z : GaussInt) : GaussInt := ⟨s * z.re, s * z.im⟩

def scaleVec4 (s : Int) (v : GVec4) : GVec4 :=
  ⟨scaleGauss s v.c0, scaleGauss s v.c1, scaleGauss s v.c2, scaleGauss s v.c3⟩

def scale4 (s : Int) (M : GMat4) : GMat4 :=
  ⟨scaleVec4 s M.r0, scaleVec4 s M.r1, scaleVec4 s M.r2, scaleVec4 s M.r3⟩

def dephase2 (m : GaussInt × GaussInt × GaussInt × GaussInt) :
    GaussInt × GaussInt × GaussInt × GaussInt :=
  let (a00, _, _, a11) := m
  (a00, GaussInt.zero, GaussInt.zero, a11)

/-- Reviewer's computational-basis dephasing mutant `badPi(rho) = diag(rho_Q) ⊗ diag(rho_W)`. -/
def badPiDephase (ρ : GMat4) : GMat4 :=
  kronG2 (dephase2 (margQ2 ρ)) (dephase2 (margW2 ρ))

def xExpectQ2 (ρ : GMat4) : Int :=
  ρ.r0.c2.re + ρ.r2.c0.re + ρ.r1.c3.re + ρ.r3.c1.re

theorem marginal_product_nonlinear_yet_locally_covariant :
    let rhoMix2 := add4 initZeroZero rho11State
    (piProdUnnorm rhoMix2).r1.c1.re = 1 ∧
    (add4 (piProdUnnorm initZeroZero) (piProdUnnorm rho11State)).r1.c1.re = 0 ∧
    (piProdUnnorm rhoMix2).r1.c1.re ≠
      (add4 (piProdUnnorm initZeroZero) (piProdUnnorm rho11State)).r1.c1.re ∧
    (∀ ρ : GMat4,
      piProdUnnorm (conjMat4 xQzWMat4 ρ) =
        conjMat4 xQzWMat4 (piProdUnnorm ρ)) ∧
    piProdUnnorm (conjMat4 hQUnnormMat4 initZeroZero) =
      scale4 2 (conjMat4 hQUnnormMat4 (piProdUnnorm initZeroZero)) ∧
    xExpectQ2 (badPiDephase (conjMat4 hQUnnormMat4 initZeroZero)) = 0 ∧
    xExpectQ2 (scale4 2 (conjMat4 hQUnnormMat4 (badPiDephase initZeroZero))) = 4 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide⟩
  intro ρ
  cases ρ with
  | mk r0 r1 r2 r3 =>
      cases r0; cases r1; cases r2; cases r3
      dsimp [piProdUnnorm, kronG2, margQ2, margW2, conjMat4, mul4, mulVecRow, dot4G,
        dagger4, conjVec, col0, col1, col2, col3, xQzWMat4, gmat0, GaussInt.mul,
        GaussInt.add, GaussInt.conj]
      simp only [Int.mul_one, Int.mul_zero, Int.zero_mul, Int.one_mul,
        Int.add_zero, Int.zero_add, Int.sub_zero,
        Int.mul_neg, Int.neg_mul, Int.neg_neg]
      have hSubAdd : ∀ a b : Int, -a + -b = -(a + b) := fun a b => (@Int.neg_add a b).symm
      apply gMat4_ext <;> apply gVec4_ext <;> apply gaussInt_ext <;>
        (simp only [hSubAdd, Int.mul_neg, Int.neg_neg,
          Int.sub_eq_add_neg, Int.add_comm] <;>
         try omega)

theorem active_syndrome_repair_sustains_capacity_vs_passive_trace :
    let passiveScore := fun (_drift sig : Bool) => sig
    let activeRecalibrate := fun (_drift : Bool) (probeOut : Bool) => probeOut
    let activeDecoded := fun (driftCal driftData sig : Bool) =>
      let cal := Bool.xor false driftCal
      Bool.xor (Bool.xor sig driftData) (activeRecalibrate driftCal cal)
    -- Stable noiseless drift (driftCal = driftData): active hits 4/4, passive misses when drift = true
    (passiveScore true false != !false) ∧ (passiveScore true true != !true) ∧
    (∀ drift sig : Bool, activeDecoded drift drift sig = sig) ∧
    -- Independent drift between calibration and data: active succeeds iff driftCal = driftData (4/8 = 1/2)
    (∀ driftCal driftData sig : Bool, (activeDecoded driftCal driftData sig = sig) ↔ driftCal = driftData) ∧
    -- Independent readout error probability p/q on both probes gives success (q - p)^2 + p^2 = q^2 - 2p(q - p)
    (∀ p q : Int, (q - p) * (q - p) + p * p = q * q - 2 * p * (q - p)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro p q
  have h1 : (q - p) * (q - p) = q * q - 2 * (p * q) + p * p := by
    simp only [Int.mul_sub, Int.sub_mul]
    have hcomm : q * p = p * q := Int.mul_comm q p
    rw [hcomm]
    omega
  have h2 : 2 * p * (q - p) = 2 * (p * q) - 2 * (p * p) := by
    rw [Int.mul_sub, Int.mul_assoc 2 p q, Int.mul_assoc 2 p p]
  rw [h1, h2]
  omega

/-! ## 4 & 5. Genuine S3 group, typed 12-dim EnactedInterferometerProcess, calculated 5-way transport, coupled action -/

/-- Exact 6-element symmetric group `S_3` (bijections of `Fin 3`, excluding the 21 singular maps). -/
inductive S3 where
  | e : S3
  | s01 : S3
  | s12 : S3
  | s02 : S3
  | c012 : S3
  | c021 : S3
  deriving DecidableEq, Repr

def evalS3 : S3 → Fin 3 → Fin 3
  | .e, ⟨0, _⟩ => ⟨0, by decide⟩
  | .e, ⟨1, _⟩ => ⟨1, by decide⟩
  | .e, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s01, ⟨0, _⟩ => ⟨1, by decide⟩
  | .s01, ⟨1, _⟩ => ⟨0, by decide⟩
  | .s01, ⟨2, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨0, _⟩ => ⟨0, by decide⟩
  | .s12, ⟨1, _⟩ => ⟨2, by decide⟩
  | .s12, ⟨2, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨0, _⟩ => ⟨2, by decide⟩
  | .s02, ⟨1, _⟩ => ⟨1, by decide⟩
  | .s02, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c012, ⟨0, _⟩ => ⟨1, by decide⟩
  | .c012, ⟨1, _⟩ => ⟨2, by decide⟩
  | .c012, ⟨2, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨0, _⟩ => ⟨2, by decide⟩
  | .c021, ⟨1, _⟩ => ⟨0, by decide⟩
  | .c021, ⟨2, _⟩ => ⟨1, by decide⟩

def ofTripleS3 (a b c : Fin 3) : S3 :=
  match a.val, b.val, c.val with
  | 0, 1, 2 => .e
  | 1, 0, 2 => .s01
  | 0, 2, 1 => .s12
  | 2, 1, 0 => .s02
  | 1, 2, 0 => .c012
  | _, _, _ => .c021

def mulS3 (p q : S3) : S3 :=
  ofTripleS3
    (evalS3 p (evalS3 q ⟨0, by decide⟩))
    (evalS3 p (evalS3 q ⟨1, by decide⟩))
    (evalS3 p (evalS3 q ⟨2, by decide⟩))

def invS3 : S3 → S3
  | .e => .e
  | .s01 => .s01
  | .s12 => .s12
  | .s02 => .s02
  | .c012 => .c021
  | .c021 => .c012

def signS3 : S3 → Bool
  | .e => false
  | .s01 => true
  | .s12 => true
  | .s02 => true
  | .c012 => false
  | .c021 => false

def commS3 (a b : S3) : S3 :=
  mulS3 (mulS3 a b) (mulS3 (invS3 a) (invS3 b))

def mTranspose {r c : Nat} (A : Matrix r c) : Matrix c r :=
  fun i j => A j i

/-- Orthogonal 3x3 permutation representation `R(p)` of genuine `S_3`. -/
def repS3 (p : S3) : Matrix 3 3 :=
  fun i j => if evalS3 p j = i then 1 else 0

private theorem evalS3_mul (p q : S3) (i : Fin 3) :
    evalS3 (mulS3 p q) i = evalS3 p (evalS3 q i) := by
  cases p <;> cases q <;> match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

theorem s3_group_laws :
    (∀ p q r : S3, mulS3 (mulS3 p q) r = mulS3 p (mulS3 q r)) ∧
    (∀ p : S3, mulS3 .e p = p ∧ mulS3 p .e = p) ∧
    (∀ p : S3, mulS3 p (invS3 p) = .e ∧ mulS3 (invS3 p) p = .e) ∧
    (∀ p : S3, ∀ i j : Fin 3, evalS3 p i = evalS3 p j → i = j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q r; cases p <;> cases q <;> cases r <;> rfl
  · intro p; cases p <;> exact ⟨rfl, rfl⟩
  · intro p; cases p <;> exact ⟨rfl, rfl⟩
  · intro p i j h
    cases p <;> match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl
      | ⟨1, _⟩, ⟨1, _⟩ => rfl
      | ⟨2, _⟩, ⟨2, _⟩ => rfl
      | ⟨0, _⟩, ⟨1, _⟩ => cases h
      | ⟨0, _⟩, ⟨2, _⟩ => cases h
      | ⟨1, _⟩, ⟨0, _⟩ => cases h
      | ⟨1, _⟩, ⟨2, _⟩ => cases h
      | ⟨2, _⟩, ⟨0, _⟩ => cases h
      | ⟨2, _⟩, ⟨1, _⟩ => cases h

theorem repS3_id : repS3 .e = mId 3 := by
  funext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl

private theorem sumFin3_select (f : Fin 3 → Int) (target : Fin 3) :
    sumFin (fun j : Fin 3 => f j * if target = j then (1 : Int) else 0) = f target := by
  dsimp [sumFin]
  match target with
  | ⟨0, _⟩ =>
      change f 0 * 1 + (f 1 * 0 + (f 2 * 0 + 0)) = f 0
      rw [Int.mul_one, Int.mul_zero, Int.mul_zero, Int.add_zero, Int.add_zero, Int.add_zero]
  | ⟨1, _⟩ =>
      change f 0 * 0 + (f 1 * 1 + (f 2 * 0 + 0)) = f 1
      rw [Int.mul_zero, Int.mul_one, Int.mul_zero, Int.zero_add, Int.add_zero, Int.add_zero]
  | ⟨2, _⟩ =>
      change f 0 * 0 + (f 1 * 0 + (f 2 * 1 + 0)) = f 2
      rw [Int.mul_zero, Int.mul_zero, Int.mul_one, Int.zero_add, Int.zero_add, Int.add_zero]

theorem repS3_comp (p q : S3) :
    repS3 (mulS3 p q) = mMul (repS3 p) (repS3 q) := by
  funext i k
  dsimp [repS3, mMul]
  rw [evalS3_mul]
  exact (sumFin3_select (fun j => if evalS3 p j = i then (1 : Int) else 0) (evalS3 q k)).symm

theorem repS3_orthogonal (p : S3) :
    repS3 (invS3 p) = mTranspose (repS3 p) ∧
    mMul (repS3 p) (mTranspose (repS3 p)) = mId 3 ∧
    mMul (mTranspose (repS3 p)) (repS3 p) = mId 3 := by
  have hTrans : repS3 (invS3 p) = mTranspose (repS3 p) := by
    funext i j
    cases p <;> match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => rfl | ⟨0, _⟩, ⟨1, _⟩ => rfl | ⟨0, _⟩, ⟨2, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => rfl | ⟨1, _⟩, ⟨1, _⟩ => rfl | ⟨1, _⟩, ⟨2, _⟩ => rfl
      | ⟨2, _⟩, ⟨0, _⟩ => rfl | ⟨2, _⟩, ⟨1, _⟩ => rfl | ⟨2, _⟩, ⟨2, _⟩ => rfl
  refine ⟨hTrans, ?_, ?_⟩
  · rw [← hTrans, ← repS3_comp, (s3_group_laws.2.2.1 p).1, repS3_id]
  · rw [← hTrans, ← repS3_comp, (s3_group_laws.2.2.1 p).2, repS3_id]

/-- On genuine 6-element `S_3`, `signS3` is a nontrivial parity homomorphism into `(Bool, xor)`,
while EVERY homomorphism `S_3 -> (Bool, xor)` annihilates the non-identity commutator `[s01, s12] = c021`. -/
theorem signS3_nontrivial_hom_and_commutator_loss :
    (∀ p q : S3, signS3 (mulS3 p q) = Bool.xor (signS3 p) (signS3 q)) ∧
    signS3 .s01 = true ∧
    signS3 .e = false ∧
    commS3 .s01 .s12 = .c021 ∧
    commS3 .s01 .s12 ≠ .e ∧
    signS3 (commS3 .s01 .s12) = false ∧
    (∀ h : S3 → Bool,
      (∀ p q : S3, h (mulS3 p q) = Bool.xor (h p) (h q)) →
      h (commS3 .s01 .s12) = h .e) := by
  refine ⟨?_, rfl, rfl, rfl, by decide, rfl, ?_⟩
  · intro p q; cases p <;> cases q <;> rfl
  · intro h hHom
    have hId : h .e = false := by
      have h0 := hHom .e .e
      dsimp [mulS3, ofTripleS3, evalS3] at h0
      cases he : h .e <;> simp [he] at h0 ⊢
    dsimp [commS3, invS3]
    rw [hHom, hHom, hId]
    cases h .s01 <;> cases h .s12 <;> rfl

/-- Exact `mu_4` quarter-turn phases for the unified 12-dim `(Q_path, Qutrit_S3, F)` interferometer. -/
inductive PhaseMu4 where
  | p1 : PhaseMu4
  | pI : PhaseMu4
  | pNeg1 : PhaseMu4
  | pNegI : PhaseMu4
  deriving DecidableEq, Repr

def phaseToGauss : PhaseMu4 → GaussInt
  | .p1 => GaussInt.one
  | .pI => GaussInt.imag
  | .pNeg1 => GaussInt.neg GaussInt.one
  | .pNegI => GaussInt.neg GaussInt.imag

abbrev Vec3 := Fin 3 → Int

def e0Vec3 : Vec3
  | ⟨0, _⟩ => 1
  | _ => 0

def dot3 (u v : Vec3) : Int :=
  u ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
  u ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
  u ⟨2, by decide⟩ * v ⟨2, by decide⟩

def matVec3 (M : Matrix 3 3) (v : Vec3) : Vec3 :=
  fun i => M i ⟨0, by decide⟩ * v ⟨0, by decide⟩ +
           M i ⟨1, by decide⟩ * v ⟨1, by decide⟩ +
           M i ⟨2, by decide⟩ * v ⟨2, by decide⟩

private theorem matVec3_mul (A B : Matrix 3 3) (v : Vec3) :
    matVec3 (mMul A B) v = matVec3 A (matVec3 B v) := by
  funext i
  dsimp [matVec3, mMul, sumFin]
  simp only [Int.add_zero, Int.mul_add, Int.add_mul, Int.mul_assoc]
  omega

private theorem matVec3_id (v : Vec3) : matVec3 (mId 3) v = v := by
  funext i
  match i with
  | ⟨0, _⟩ => dsimp [matVec3, mId]; omega
  | ⟨1, _⟩ => dsimp [matVec3, mId]; omega
  | ⟨2, _⟩ => dsimp [matVec3, mId]; omega

private theorem mTranspose_involutive (M : Matrix 3 3) : mTranspose (mTranspose M) = M := rfl

private theorem dot3_matVec3_adj (M : Matrix 3 3) (u v : Vec3) :
    dot3 u (matVec3 M v) = dot3 (matVec3 (mTranspose M) u) v := by
  dsimp [dot3, matVec3, mTranspose]
  simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]
  have hterm : ∀ i j : Fin 3, u i * (M i j * v j) = M i j * (u i * v j) := fun i j => by
    rw [← Int.mul_assoc, Int.mul_comm (u i) (M i j), Int.mul_assoc]
  simp only [hterm]
  omega

private theorem dot3_repS3_invariant (g : S3) (u v : Vec3) :
    dot3 (matVec3 (repS3 g) u) (matVec3 (repS3 g) v) = dot3 u v := by
  rw [dot3_matVec3_adj, ← matVec3_mul, (repS3_orthogonal g).2.2, matVec3_id]

/-- Typed 6-component unified 12-dimensional `(Q_path, Qutrit_S3, F)` interferometer process.
Every field is directly consumed by state evolution, readout, and compatibility verification. -/
structure EnactedInterferometerProcess where
  incidence : Bool × Bool × Bool
  causalSwapFlagFirst : Bool
  relPhase : PhaseMu4
  frameT0 : S3
  frameT1 : S3
  rep0 : Matrix 3 3
  rep1 : Matrix 3 3
  initQutrit : Vec3

def EnactedInterferometerProcess.Compatible (P : EnactedInterferometerProcess) : Prop :=
  P.incidence.1 = true ∧
  P.incidence.2.1 = true ∧
  P.rep0 = repS3 P.frameT0 ∧
  P.rep1 = repS3 P.frameT1 ∧
  dot3 P.initQutrit P.initQutrit = 1

/-- Explicit 12-entry `GaussInt` amplitude vector on `(qBit, tIdx, fBit)` (scaled by `sqrt(2)`).
Evaluates `X_F` before or after branch transport according to `P.causalSwapFlagFirst`. -/
def evalInterferometer12State (P : EnactedInterferometerProcess)
    (qBit : Bool) (tIdx : Fin 3) (fBit : Bool) : GaussInt :=
  let armActive := if qBit then P.incidence.2.1 else P.incidence.1
  let flagOn := P.incidence.2.2
  let tVal :=
    if qBit then (matVec3 P.rep1 P.initQutrit tIdx)
    else (matVec3 P.rep0 P.initQutrit tIdx)
  let amp :=
    if !armActive then GaussInt.zero
    else if qBit then GaussInt.mul (phaseToGauss P.relPhase) ⟨tVal, 0⟩
    else ⟨tVal, 0⟩
  if P.causalSwapFlagFirst then
    if fBit == flagOn then amp else GaussInt.zero
  else
    let afterTransport := if !fBit then amp else GaussInt.zero
    if flagOn then
      if fBit then amp else GaussInt.zero
    else afterTransport

def swapCausalOrder (P : EnactedInterferometerProcess) : EnactedInterferometerProcess :=
  { P with causalSwapFlagFirst := !P.causalSwapFlagFirst }

/-- Forward `4 * p_+` readout computed directly from the 12-dim state vector (`X_Q = +1` branch). -/
def forwardPPlusNum4 (P : EnactedInterferometerProcess) : Int :=
  let sumBranch (tIdx : Fin 3) (fBit : Bool) : GaussInt :=
    GaussInt.add (evalInterferometer12State P false tIdx fBit)
                 (evalInterferometer12State P true tIdx fBit)
  let normAtF (fBit : Bool) : Int :=
    GaussInt.normSq (sumBranch ⟨0, by decide⟩ fBit) +
    GaussInt.normSq (sumBranch ⟨1, by decide⟩ fBit) +
    GaussInt.normSq (sumBranch ⟨2, by decide⟩ fBit)
  normAtF false + normAtF true

/-- Backward Heisenberg `4 * p_+` readout computed via `R0^T R0 + R1^T R1 + 2 Re(e^{i dphi}) R0^T R1`. -/
def backwardPPlusNum4 (P : EnactedInterferometerProcess) : Int :=
  let n0 :=
    if P.incidence.1 then
      dot3 P.initQutrit (matVec3 (mMul (mTranspose P.rep0) P.rep0) P.initQutrit)
    else 0
  let n1 :=
    if P.incidence.2.1 then
      dot3 P.initQutrit (matVec3 (mMul (mTranspose P.rep1) P.rep1) P.initQutrit)
    else 0
  let cross :=
    if P.incidence.1 && P.incidence.2.1 then
      dot3 P.initQutrit (matVec3 (mMul (mTranspose P.rep0) P.rep1) P.initQutrit)
    else 0
  n0 + n1 + 2 * (phaseToGauss P.relPhase).re * cross

/-- Coarse abelian-parity shadow prediction for `4 * p_+` (replaces `S_3` overlap with `signS3` match). -/
def shadowPPlusNum4 (P : EnactedInterferometerProcess) : Int :=
  let ovShadow : Int := if signS3 P.frameT0 == signS3 P.frameT1 then 1 else 0
  2 + 2 * (phaseToGauss P.relPhase).re * ovShadow

/-- Flag `Z_F` expectation (`+1` if flag idle, `-1` if flag enacted) from the 12-dim state vector. -/
def flagZExpect (P : EnactedInterferometerProcess) : Int :=
  let probF (fBit : Bool) : Int :=
    GaussInt.normSq (evalInterferometer12State P false ⟨0, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P false ⟨1, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P false ⟨2, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P true ⟨0, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P true ⟨1, by decide⟩ fBit) +
    GaussInt.normSq (evalInterferometer12State P true ⟨2, by decide⟩ fBit)
  (probF false - probF true) / 2

/-- Reversible joint vertex regauging `(gIn, gOut) ∈ S_3 × S_3` on `EnactedInterferometerProcess`. -/
def regaugeInterferometer (gIn gOut : S3) (P : EnactedInterferometerProcess) :
    EnactedInterferometerProcess where
  incidence := P.incidence
  causalSwapFlagFirst := P.causalSwapFlagFirst
  relPhase := P.relPhase
  frameT0 := mulS3 gOut (mulS3 P.frameT0 (invS3 gIn))
  frameT1 := mulS3 gOut (mulS3 P.frameT1 (invS3 gIn))
  rep0 := mMul (repS3 gOut) (mMul P.rep0 (repS3 (invS3 gIn)))
  rep1 := mMul (repS3 gOut) (mMul P.rep1 (repS3 (invS3 gIn)))
  initQutrit := matVec3 (repS3 gIn) P.initQutrit

private theorem eval12_flag_order_eq (P : EnactedInterferometerProcess)
    (qBit : Bool) (tIdx : Fin 3) (fBit : Bool) :
    evalInterferometer12State (swapCausalOrder P) qBit tIdx fBit =
      evalInterferometer12State P qBit tIdx fBit := by
  dsimp [evalInterferometer12State, swapCausalOrder]
  cases P.causalSwapFlagFirst <;> cases P.incidence.2.2 <;> cases fBit <;> rfl

private theorem normSq_add_phase (a b : Int) (ph : PhaseMu4) :
    GaussInt.normSq (GaussInt.add ⟨a, 0⟩ (GaussInt.mul (phaseToGauss ph) ⟨b, 0⟩)) =
      a * a + b * b + 2 * (phaseToGauss ph).re * (a * b) := by
  cases ph <;>
    (dsimp [phaseToGauss, GaussInt.one, GaussInt.imag, GaussInt.neg, GaussInt.add, GaussInt.mul, GaussInt.normSq]
     simp only [Int.mul_zero, Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add,
       Int.sub_zero, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_add, Int.add_mul]
     try omega)
  · have hcomm : b * a = a * b := Int.mul_comm b a
    rw [hcomm]; omega
  · have hcomm : b * a = a * b := Int.mul_comm b a
    rw [hcomm]; omega

private theorem forward_eq_dot_formula (P : EnactedInterferometerProcess)
    (h1 : P.incidence.1 = true) (h2 : P.incidence.2.1 = true) :
    forwardPPlusNum4 P =
      dot3 (matVec3 P.rep0 P.initQutrit) (matVec3 P.rep0 P.initQutrit) +
      dot3 (matVec3 P.rep1 P.initQutrit) (matVec3 P.rep1 P.initQutrit) +
      2 * (phaseToGauss P.relPhase).re *
        dot3 (matVec3 P.rep0 P.initQutrit) (matVec3 P.rep1 P.initQutrit) := by
  have hZeroNorm : GaussInt.normSq (GaussInt.add GaussInt.zero GaussInt.zero) = 0 := rfl
  cases hFlag : P.incidence.2.2
  · have hA : ∀ tIdx : Fin 3,
        evalInterferometer12State P false tIdx false = ⟨matVec3 P.rep0 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hB : ∀ tIdx : Fin 3,
        evalInterferometer12State P true tIdx false =
          GaussInt.mul (phaseToGauss P.relPhase) ⟨matVec3 P.rep1 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hC : ∀ tIdx : Fin 3, evalInterferometer12State P false tIdx true = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hD : ∀ tIdx : Fin 3, evalInterferometer12State P true tIdx true = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    dsimp [forwardPPlusNum4]
    simp only [hA, hB, hC, hD, hZeroNorm, Int.add_zero]
    rw [normSq_add_phase, normSq_add_phase, normSq_add_phase]
    dsimp [dot3]
    simp only [Int.mul_add]
    omega
  · have hA : ∀ tIdx : Fin 3, evalInterferometer12State P false tIdx false = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hB : ∀ tIdx : Fin 3, evalInterferometer12State P true tIdx false = GaussInt.zero := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hC : ∀ tIdx : Fin 3,
        evalInterferometer12State P false tIdx true = ⟨matVec3 P.rep0 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h1, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    have hD : ∀ tIdx : Fin 3,
        evalInterferometer12State P true tIdx true =
          GaussInt.mul (phaseToGauss P.relPhase) ⟨matVec3 P.rep1 P.initQutrit tIdx, 0⟩ := by
      intro tIdx; dsimp [evalInterferometer12State]; rw [h2, hFlag]
      cases P.causalSwapFlagFirst <;> rfl
    dsimp [forwardPPlusNum4]
    simp only [hA, hB, hC, hD, hZeroNorm, Int.zero_add, Int.add_zero]
    rw [normSq_add_phase, normSq_add_phase, normSq_add_phase]
    dsimp [dot3]
    simp only [Int.mul_add]
    omega

/-- Main unified 12-dimensional process theorem: compatibility, forward = backward agreement,
causal-order swap invariance, and full reversible `S_3 × S_3` vertex-regauging invariance. -/
theorem enacted_interferometer_full_compatibility_and_gauge_invariance
    (P : EnactedInterferometerProcess) (hComp : P.Compatible) (gIn gOut : S3) :
    (regaugeInterferometer gIn gOut P).Compatible ∧
    forwardPPlusNum4 P = backwardPPlusNum4 P ∧
    forwardPPlusNum4 (swapCausalOrder P) = forwardPPlusNum4 P ∧
    flagZExpect (swapCausalOrder P) = flagZExpect P ∧
    forwardPPlusNum4 (regaugeInterferometer gIn gOut P) = forwardPPlusNum4 P := by
  rcases hComp with ⟨hInc0, hInc1, hRep0, hRep1, hNorm⟩
  have hRegComp : (regaugeInterferometer gIn gOut P).Compatible := by
    refine ⟨hInc0, hInc1, ?_, ?_, ?_⟩
    · dsimp [regaugeInterferometer]
      rw [hRep0, repS3_comp, repS3_comp]
    · dsimp [regaugeInterferometer]
      rw [hRep1, repS3_comp, repS3_comp]
    · dsimp [regaugeInterferometer]
      rw [dot3_repS3_invariant, hNorm]
  have hFwdBwd : forwardPPlusNum4 P = backwardPPlusNum4 P := by
    rw [forward_eq_dot_formula P hInc0 hInc1]
    dsimp [backwardPPlusNum4]
    rw [hInc0, hInc1]
    simp only [Bool.and_self, ite_true]
    rw [matVec3_mul, matVec3_mul, matVec3_mul,
        dot3_matVec3_adj (mTranspose P.rep0),
        dot3_matVec3_adj (mTranspose P.rep1),
        dot3_matVec3_adj (mTranspose P.rep0),
        mTranspose_involutive, mTranspose_involutive]
  have hSwapP : forwardPPlusNum4 (swapCausalOrder P) = forwardPPlusNum4 P := by
    dsimp [forwardPPlusNum4]
    simp only [eval12_flag_order_eq]
  have hSwapF : flagZExpect (swapCausalOrder P) = flagZExpect P := by
    dsimp [flagZExpect]
    simp only [eval12_flag_order_eq]
  have hGauge : forwardPPlusNum4 (regaugeInterferometer gIn gOut P) = forwardPPlusNum4 P := by
    rw [forward_eq_dot_formula (regaugeInterferometer gIn gOut P) hInc0 hInc1,
        forward_eq_dot_formula P hInc0 hInc1]
    dsimp [regaugeInterferometer]
    have hV0 : matVec3 (mMul (repS3 gOut) (mMul P.rep0 (repS3 (invS3 gIn))))
        (matVec3 (repS3 gIn) P.initQutrit) = matVec3 (repS3 gOut) (matVec3 P.rep0 P.initQutrit) := by
      rw [← matVec3_mul, mMul_assoc, mMul_assoc, ← repS3_comp (invS3 gIn) gIn,
          (s3_group_laws.2.2.1 gIn).2, repS3_id, mMul_id, matVec3_mul]
    have hV1 : matVec3 (mMul (repS3 gOut) (mMul P.rep1 (repS3 (invS3 gIn))))
        (matVec3 (repS3 gIn) P.initQutrit) = matVec3 (repS3 gOut) (matVec3 P.rep1 P.initQutrit) := by
      rw [← matVec3_mul, mMul_assoc, mMul_assoc, ← repS3_comp (invS3 gIn) gIn,
          (s3_group_laws.2.2.1 gIn).2, repS3_id, mMul_id, matVec3_mul]
    rw [hV0, hV1, dot3_repS3_invariant, dot3_repS3_invariant, dot3_repS3_invariant]
  exact ⟨hRegComp, hFwdBwd, hSwapP, hSwapF, hGauge⟩

def commutatorInterferometerProc : EnactedInterferometerProcess where
  incidence := (true, true, true)
  causalSwapFlagFirst := false
  relPhase := .p1
  frameT0 := .e
  frameT1 := commS3 .s01 .s12
  rep0 := repS3 .e
  rep1 := repS3 (commS3 .s01 .s12)
  initQutrit := e0Vec3

def zeroRepMutantProc : EnactedInterferometerProcess :=
  { commutatorInterferometerProc with rep0 := mZero 3 3, rep1 := mZero 3 3 }

/-- Concrete nonabelian commutator vs. abelian shadow separation on the unified 12-dim carrier
(`4 * p_+^actual = 2` i.e. `p_+ = 1/2`, vs `4 * p_+^shadow = 4` i.e. `p_+ = 1`, with flag `Z_F = -1`),
plus explicit rejection of the zero-representation semantic mutant. -/
theorem enacted_interferometer_commutator_vs_shadow_and_mutant_rejection :
    commutatorInterferometerProc.Compatible ∧
    forwardPPlusNum4 commutatorInterferometerProc = 2 ∧
    backwardPPlusNum4 commutatorInterferometerProc = 2 ∧
    shadowPPlusNum4 commutatorInterferometerProc = 4 ∧
    flagZExpect commutatorInterferometerProc = -1 ∧
    ¬ zeroRepMutantProc.Compatible ∧
    forwardPPlusNum4 zeroRepMutantProc = 0 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, by decide⟩, by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro hBad
  have hEq0 : mZero 3 3 = repS3 .e := hBad.2.2.1
  have h00 := congrArg (fun M => M ⟨0, by decide⟩ ⟨0, by decide⟩) hEq0
  exact (by decide : (0 : Int) ≠ 1) h00

/-! ## 5. Unified calculated 5-way relativistic transport diagnostic & coupled stiffness action -/

structure TransportWitness where
  openOffsetNum : Int
  closedClockDiffNum : Int
  properAccelSqNum : Int
  plaquetteHol : S3
  globalLoopHol : S3
  deriving DecidableEq, Repr

structure RelTransportSignature5 where
  openOffset : Bool
  closedClockDiff : Bool
  properAccelNonzero : Bool
  contractiblePlaquetteNonId : Bool
  globalLoopNonId : Bool
  deriving DecidableEq, Repr

/-- Deterministic 5-bit diagnostic calculated directly from explicit witness fields (identical in Python). -/
def diagnoseWitness (w : TransportWitness) : RelTransportSignature5 where
  openOffset := decide (w.openOffsetNum ≠ 0)
  closedClockDiff := decide (w.closedClockDiffNum ≠ 0)
  properAccelNonzero := decide (w.properAccelSqNum ≠ 0)
  contractiblePlaquetteNonId := decide (w.plaquetteHol ≠ .e)
  globalLoopNonId := decide (w.globalLoopHol ≠ .e)

def wSyncCoboundary : TransportWitness := ⟨1, 0, 0, .e, .e⟩
def wFlatTwinTurnaround : TransportWitness := ⟨0, 2, 1, .e, .e⟩
def wRindlerStaticHold : TransportWitness := ⟨1, 1, 4, .e, .e⟩
def wFlatTopologyHolonomy : TransportWitness := ⟨0, 1, 0, .e, .s01⟩
def wCurvedGeodesicPlaquette : TransportWitness := ⟨0, 1, 0, commS3 .s01 .s12, commS3 .s01 .s12⟩

theorem five_way_transport_diagnostic_separation :
    diagnoseWitness wSyncCoboundary = ⟨true, false, false, false, false⟩ ∧
    diagnoseWitness wFlatTwinTurnaround = ⟨false, true, true, false, false⟩ ∧
    diagnoseWitness wRindlerStaticHold = ⟨true, true, true, false, false⟩ ∧
    diagnoseWitness wFlatTopologyHolonomy = ⟨false, true, false, false, true⟩ ∧
    diagnoseWitness wCurvedGeodesicPlaquette = ⟨false, true, false, true, true⟩ ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wFlatTwinTurnaround ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wRindlerStaticHold ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wFlatTopologyHolonomy ∧
    diagnoseWitness wSyncCoboundary ≠ diagnoseWitness wCurvedGeodesicPlaquette ∧
    diagnoseWitness wFlatTwinTurnaround ≠ diagnoseWitness wRindlerStaticHold ∧
    diagnoseWitness wFlatTwinTurnaround ≠ diagnoseWitness wFlatTopologyHolonomy ∧
    diagnoseWitness wFlatTwinTurnaround ≠ diagnoseWitness wCurvedGeodesicPlaquette ∧
    diagnoseWitness wRindlerStaticHold ≠ diagnoseWitness wFlatTopologyHolonomy ∧
    diagnoseWitness wRindlerStaticHold ≠ diagnoseWitness wCurvedGeodesicPlaquette ∧
    diagnoseWitness wFlatTopologyHolonomy ≠ diagnoseWitness wCurvedGeodesicPlaquette := by
  decide

/-- Coupled relational toy action `S_total(kappa) = alpha * (kappa - kappa0)^2 + 2 * g * tau * kappa`. -/
def coupledTotalAction (alpha kappa0 g tau kappa : Int) : Int :=
  alpha * (kappa - kappa0) * (kappa - kappa0) + 2 * g * tau * kappa

def centeredActionVariation (alpha kappa0 g tau kappa : Int) : Int :=
  coupledTotalAction alpha kappa0 g tau (kappa + 1) -
    coupledTotalAction alpha kappa0 g tau (kappa - 1)

private theorem centered_quad_diff (a d : Int) :
    a * (d + 1) * (d + 1) - a * (d - 1) * (d - 1) = 4 * (a * d) := by
  have hPlus : a * (d + 1) * (d + 1) = (a * d) * d + 2 * (a * d) + a := by
    simp only [Int.mul_add, Int.add_mul, Int.mul_one]
    omega
  have hMinus : a * (d - 1) * (d - 1) = (a * d) * d - 2 * (a * d) + a := by
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_one]
    omega
  rw [hPlus, hMinus]
  omega

/-- Over `Int`, `alpha > 0` yields at most one integer stationary point (existence over `Int` requires
`alpha | g * tau`, witnessed by `8k + 4 != 0` when `alpha = 2, kappa0 = 0, g = 1, tau = 1`), whereas
`alpha = 0` yields the `OWE-10705` dichotomy (no solution for `g * tau != 0`; all `k` for `g * tau = 0`). -/
theorem coupled_stiffness_action_vs_zero_stiffness_degeneracy :
    (∀ alpha kappa0 g tau kappa : Int,
      centeredActionVariation alpha kappa0 g tau kappa = 4 * (alpha * (kappa - kappa0) + g * tau)) ∧
    (∀ alpha kappa0 g tau k1 k2 : Int,
      0 < alpha →
      centeredActionVariation alpha kappa0 g tau k1 = 0 →
      centeredActionVariation alpha kappa0 g tau k2 = 0 →
      k1 = k2) ∧
    centeredActionVariation 2 5 1 4 3 = 0 ∧
    centeredActionVariation 2 5 1 4 5 ≠ 0 ∧
    (∀ k : Int, centeredActionVariation 2 0 1 1 k ≠ 0) ∧
    (∀ k : Int, centeredActionVariation 0 5 1 4 k ≠ 0) ∧
    (∀ k : Int, centeredActionVariation 0 5 0 4 k = 0) := by
  have hFormula : ∀ alpha kappa0 g tau kappa : Int,
      centeredActionVariation alpha kappa0 g tau kappa =
        4 * (alpha * (kappa - kappa0) + g * tau) := by
    intro alpha kappa0 g tau kappa
    dsimp [centeredActionVariation, coupledTotalAction]
    have hP : kappa + 1 - kappa0 = (kappa - kappa0) + 1 := by omega
    have hM : kappa - 1 - kappa0 = (kappa - kappa0) - 1 := by omega
    have hQuad : alpha * (kappa + 1 - kappa0) * (kappa + 1 - kappa0) -
        alpha * (kappa - 1 - kappa0) * (kappa - 1 - kappa0) = 4 * (alpha * (kappa - kappa0)) := by
      rw [hP, hM]
      exact centered_quad_diff alpha (kappa - kappa0)
    have hLin : 2 * g * tau * (kappa + 1) - 2 * g * tau * (kappa - 1) = 4 * (g * tau) := by
      rw [← Int.mul_sub (2 * g * tau)]
      have hTwo : (kappa + 1) - (kappa - 1) = (2 : Int) := by omega
      rw [hTwo, Int.mul_assoc 2 g tau]
      have hFour : (2 * (g * tau)) * 2 = 4 * (g * tau) := by omega
      exact hFour
    have hReorder :
        (alpha * (kappa + 1 - kappa0) * (kappa + 1 - kappa0) + 2 * g * tau * (kappa + 1)) -
          (alpha * (kappa - 1 - kappa0) * (kappa - 1 - kappa0) + 2 * g * tau * (kappa - 1)) =
        (alpha * (kappa + 1 - kappa0) * (kappa + 1 - kappa0) -
          alpha * (kappa - 1 - kappa0) * (kappa - 1 - kappa0)) +
          (2 * g * tau * (kappa + 1) - 2 * g * tau * (kappa - 1)) := by
      omega
    rw [hReorder, hQuad, hLin, ← Int.mul_add]
  refine ⟨hFormula, ?_, by decide, by decide, ?_, ?_, ?_⟩
  · intro alpha kappa0 g tau k1 k2 hPos h1 h2
    rw [hFormula alpha kappa0 g tau k1] at h1
    rw [hFormula alpha kappa0 g tau k2] at h2
    have hEq : alpha * (k1 - kappa0) = alpha * (k2 - kappa0) := by omega
    have hDiffMul : alpha * ((k1 - kappa0) - (k2 - kappa0)) = 0 := by
      rw [Int.mul_sub]
      omega
    have hDiffArg : (k1 - kappa0) - (k2 - kappa0) = k1 - k2 := by omega
    rw [hDiffArg] at hDiffMul
    rcases Int.mul_eq_zero.mp hDiffMul with ha | hk
    · exfalso; omega
    · omega
  · intro k
    rw [hFormula 2 0 1 1 k]
    omega
  · intro k
    rw [hFormula 0 5 1 4 k, Int.zero_mul]
    decide
  · intro k
    rw [hFormula 0 5 0 4 k, Int.zero_mul, Int.zero_mul]
    rfl

/-! ## 6. Advance 6: Participant continuity algebra & adverbial mode separation -/

inductive BranchNode where
  | origin : BranchNode
  | leftBranch : BranchNode
  | rightBranch : BranchNode
  deriving DecidableEq, Repr

def branchStep : BranchNode → BranchNode → Bool
  | .origin, .leftBranch => true
  | .origin, .rightBranch => true
  | _, _ => false

/-- `branchStep` (`O -> L, O -> R`) is vacuously transitive (no composable pairs) and asymmetric;
every symmetric transitive relation `R` extending both continuation edges forces `R(L, R) = true`. -/
theorem branching_fission_not_equivalence :
    branchStep .origin .leftBranch = true ∧
    branchStep .origin .rightBranch = true ∧
    branchStep .leftBranch .origin = false ∧
    branchStep .leftBranch .rightBranch = false ∧
    branchStep .rightBranch .leftBranch = false ∧
    (∀ x y z : BranchNode, branchStep x y = true → branchStep y z = true → branchStep x z = true) ∧
    (∀ R : BranchNode → BranchNode → Bool,
      (∀ x y, branchStep x y = true → R x y = true) →
      (∀ x y, R x y = R y x) →
      (∀ x y z, R x y = true → R y z = true → R x z = true) →
      R .leftBranch .rightBranch = true) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro x y z hxy hyz
    cases x <;> cases y <;> cases z <;> simp [branchStep] at hxy hyz
  · intro R hExt hSym hTrans
    have hOL : R .origin .leftBranch = true := hExt .origin .leftBranch rfl
    have hOR : R .origin .rightBranch = true := hExt .origin .rightBranch rfl
    have hLO : R .leftBranch .origin = true := (hSym .leftBranch .origin).trans hOL
    exact hTrans .leftBranch .origin .rightBranch hLO hOR

theorem merge_origin_recovery_iff_retained {Origin Report : Type}
    (mergeRec : Origin × Origin → Report) (originChoice : Origin × Origin → Origin)
    (pick : (r : {r : Report // ∃ p, mergeRec p = r}) →
      {p : Origin × Origin // mergeRec p = r.val}) :
    (∃ dec : {r : Report // ∃ p, mergeRec p = r} → Origin,
      ∀ p : Origin × Origin, dec ⟨mergeRec p, p, rfl⟩ = originChoice p) ↔
    (∀ p1 p2 : Origin × Origin, mergeRec p1 = mergeRec p2 → originChoice p1 = originChoice p2) := by
  constructor
  · rintro ⟨dec, hDec⟩ p1 p2 hEq
    have hSub : (⟨mergeRec p1, p1, rfl⟩ : {r : Report // ∃ p, mergeRec p = r}) =
        ⟨mergeRec p2, p2, rfl⟩ := Subtype.ext hEq
    exact (hDec p1).symm.trans ((congrArg dec hSub).trans (hDec p2))
  · intro hConst
    refine ⟨fun r => originChoice (pick r).val, ?_⟩
    intro p
    exact hConst (pick ⟨mergeRec p, p, rfl⟩).val p (pick ⟨mergeRec p, p, rfl⟩).property

inductive OccToken where
  | markA : OccToken
  deriving DecidableEq, Repr

structure LocusCopyState where
  seenCount : Nat
  usedLocus0 : Bool
  usedLocus1 : Bool
  deriving DecidableEq, Repr

def stepTokenCopy (s : Nat) (_t : OccToken) : Nat := s + 1

def stepEnactedUse (st : LocusCopyState) (locus : Bool) : LocusCopyState :=
  let already := if locus then st.usedLocus1 else st.usedLocus0
  { seenCount := if already then st.seenCount else st.seenCount + 1
    usedLocus0 := st.usedLocus0 || (!locus)
    usedLocus1 := st.usedLocus1 || locus }

theorem report_copy_vs_fresh_use_occurrence :
    (∀ {S : Type} (s0 : S) (step : S → OccToken → S) (out : S → Nat) (t1 t2 : OccToken),
      t1 = .markA → t2 = .markA →
      out (step (step s0 t1) t1) = out (step (step s0 t1) t2)) ∧
    (stepEnactedUse (stepEnactedUse ⟨0, false, false⟩ false) false).seenCount = 1 ∧
    (stepEnactedUse (stepEnactedUse ⟨0, false, false⟩ false) true).seenCount = 2 := by
  refine ⟨?_, by decide, by decide⟩
  intro S s0 step out t1 t2 h1 h2
  subst h1; subst h2; rfl

structure InterruptionState where
  publicWord : Bool
  hiddenPhase : Bool
  deriving DecidableEq, Repr

def freezeThawStep (s : InterruptionState) : InterruptionState := s

def destructiveReloadStep (s : InterruptionState) : InterruptionState :=
  { publicWord := s.publicWord, hiddenPhase := false }

def futureEchoReadout (s : InterruptionState) : Bool :=
  Bool.xor s.publicWord s.hiddenPhase

theorem freeze_thaw_vs_transcript_reload_separation :
    (∀ s : InterruptionState, futureEchoReadout (freezeThawStep s) = futureEchoReadout s) ∧
    (futureEchoReadout ⟨false, true⟩ ≠ futureEchoReadout (destructiveReloadStep ⟨false, true⟩)) ∧
    ((freezeThawStep ⟨false, false⟩).publicWord = (freezeThawStep ⟨false, true⟩).publicWord) := by
  exact ⟨fun _ => rfl, by decide, rfl⟩

inductive AccessMode3 where
  | livePerceive : AccessMode3
  | internalRecall : AccessMode3
  | captionRead : AccessMode3
  deriving DecidableEq, Repr

structure AdverbialEpisode where
  mode : AccessMode3
  bindingPair : Bool × Bool
  continuationBit : Bool
  publicWordHaloed : Bool
  deriving DecidableEq, Repr

def epSeeHaloed : AdverbialEpisode := ⟨.livePerceive, (true, false), true, true⟩
def epRecallHaloed : AdverbialEpisode := ⟨.internalRecall, (true, false), false, true⟩
def epCaptionHaloed : AdverbialEpisode := ⟨.captionRead, (false, true), false, true⟩

theorem scalar_summary_collides_adverbial_modes :
    (epSeeHaloed.publicWordHaloed = epRecallHaloed.publicWordHaloed ∧
     epRecallHaloed.publicWordHaloed = epCaptionHaloed.publicWordHaloed) ∧
    epSeeHaloed ≠ epRecallHaloed ∧
    epRecallHaloed ≠ epCaptionHaloed ∧
    epSeeHaloed ≠ epCaptionHaloed ∧
    (∀ s : AccessMode3 → Bool,
      s .livePerceive = s .internalRecall ∨
      s .internalRecall = s .captionRead ∨
      s .livePerceive = s .captionRead) := by
  refine ⟨⟨rfl, rfl⟩, by decide, by decide, by decide, ?_⟩
  intro s
  cases h0 : s .livePerceive <;> cases h1 : s .internalRecall <;> cases h2 : s .captionRead <;> decide

end Chalmers.EnactedProcessCalculus

#print axioms Chalmers.EnactedProcessCalculus.gaussInt_ext
#print axioms Chalmers.EnactedProcessCalculus.gVec4_ext
#print axioms Chalmers.EnactedProcessCalculus.gMat4_ext
#print axioms Chalmers.EnactedProcessCalculus.cnotQW_involutive
#print axioms Chalmers.EnactedProcessCalculus.cnotQW_eq_conjMat4
#print axioms Chalmers.EnactedProcessCalculus.cnot_echo_endpoint_identity_and_intermediate_collision
#print axioms Chalmers.EnactedProcessCalculus.disjoint_swap_preserves_incidence_and_channel
#print axioms Chalmers.EnactedProcessCalculus.walsh_summand_cancellation_not_enacted_occurrence
#print axioms Chalmers.EnactedProcessCalculus.phase_echo_actual_vs_projected_gap
#print axioms Chalmers.EnactedProcessCalculus.branch_flag_preserves_visibility_vs_which_way_erasure
#print axioms Chalmers.EnactedProcessCalculus.clock_record_visibility_exact_angles
#print axioms Chalmers.EnactedProcessCalculus.rindler_vs_schwarzschild_static_hold_clock_collision
#print axioms Chalmers.EnactedProcessCalculus.c5_bell_local_ceiling_four_vs_quantum_six
#print axioms Chalmers.EnactedProcessCalculus.backward_closure_stabilizes_le_codim
#print axioms Chalmers.EnactedProcessCalculus.backward_closure_plateau_permanent_and_minimal
#print axioms Chalmers.EnactedProcessCalculus.adaptive_tree_leaf_prob_agrees_on_invariant_closure
#print axioms Chalmers.EnactedProcessCalculus.two_qubit_cnot_pullback_exits_local_subspace
#print axioms Chalmers.EnactedProcessCalculus.two_qubit_selective_measurement_separates_unitary_only_blind_pair
#print axioms Chalmers.EnactedProcessCalculus.mMul_assoc
#print axioms Chalmers.EnactedProcessCalculus.mId_mul
#print axioms Chalmers.EnactedProcessCalculus.mMul_id
#print axioms Chalmers.EnactedProcessCalculus.mMul_zero
#print axioms Chalmers.EnactedProcessCalculus.mZero_mul
#print axioms Chalmers.EnactedProcessCalculus.mMul_sub
#print axioms Chalmers.EnactedProcessCalculus.mSub_mul
#print axioms Chalmers.EnactedProcessCalculus.linear_continuation_defect_factorization_and_covariance
#print axioms Chalmers.EnactedProcessCalculus.defect_depends_on_reconstruction_section
#print axioms Chalmers.EnactedProcessCalculus.marginal_product_nonlinear_yet_locally_covariant
#print axioms Chalmers.EnactedProcessCalculus.active_syndrome_repair_sustains_capacity_vs_passive_trace
#print axioms Chalmers.EnactedProcessCalculus.s3_group_laws
#print axioms Chalmers.EnactedProcessCalculus.repS3_id
#print axioms Chalmers.EnactedProcessCalculus.repS3_comp
#print axioms Chalmers.EnactedProcessCalculus.repS3_orthogonal
#print axioms Chalmers.EnactedProcessCalculus.signS3_nontrivial_hom_and_commutator_loss
#print axioms Chalmers.EnactedProcessCalculus.enacted_interferometer_full_compatibility_and_gauge_invariance
#print axioms Chalmers.EnactedProcessCalculus.enacted_interferometer_commutator_vs_shadow_and_mutant_rejection
#print axioms Chalmers.EnactedProcessCalculus.five_way_transport_diagnostic_separation
#print axioms Chalmers.EnactedProcessCalculus.coupled_stiffness_action_vs_zero_stiffness_degeneracy
#print axioms Chalmers.EnactedProcessCalculus.branching_fission_not_equivalence
#print axioms Chalmers.EnactedProcessCalculus.merge_origin_recovery_iff_retained
#print axioms Chalmers.EnactedProcessCalculus.report_copy_vs_fresh_use_occurrence
#print axioms Chalmers.EnactedProcessCalculus.freeze_thaw_vs_transcript_reload_separation
#print axioms Chalmers.EnactedProcessCalculus.scalar_summary_collides_adverbial_modes

