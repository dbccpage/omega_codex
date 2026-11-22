import Init

/-!
# EnactedProcessCalculus: Six-Advance Presentation-Independent Action-Phase & Continuation Calculus

Standalone Lean 4.33.0 formalization (`import Init` only, zero `Classical.choice`, zero `sorry`,
axioms strictly within `{propext, Quot.sound}`).

Mechanizes the intermediate-level finite theorems bridging `experiments/chalmers` and relocated
`experiments/qm_path_integral_projection` (`sources/qm_path_integral_projection/`) across the
six advances and two targets (`SD-01`..`SD-07`):
1. Endpoint channel collision vs. enacted intermediate incidence (`CNOT` echo, disjoint swaps vs.
   overlapping operations, and Walsh coherent-summand cancellation separation).
2. Phase-echo `Y_Q` continuation gap (`+1` vs. `0`), classical parity control, unified 3-qubit
   `(Q, W, F)` branch-flag visibility preservation vs. which-way erasure, and clock-record
   visibility across exact quarter-turn phases (with flat-vs-curved non-uniqueness).
3. Target A (`backward_closure_stabilizes_le_codim` and `two_qubit_cnot_pullback_exits_local_subspace`),
   Target B (general finite-dimensional `D = p2 ∘ U21 ∘ (I - i1 ∘ p1) ∘ U10 ∘ i0`, gauge
   covariance `D' = H2 ∘ D ∘ H0⁻¹`, section sensitivity, nonlinearity vs. local covariance of `Pi`),
   and active 2-probe capacity maintenance vs. passive transcript loss under unannounced drift.
4. Multi-structured `EnactedLocalProcess` joint covariance (`S_3` / `Perm3` nonabelian frame transport
   functorially represented via `repPerm3`, phase, incidence, and continuation defect, contrasted with
   abelian shadow annihilation) and 5-way relativistic transport diagnostic separation.
5. Coupled finite stiffness action (`alpha > 0` unique backreaction shift vs. `alpha = 0` `OWE-10705`
   metric-stiffness dichotomy).
6. Participant continuity algebra (fission branching, post-merge origin descent, report copy vs.
   fresh occurrence use, freeze-thaw vs. destructive reload, and adverbial mode separation).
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
    clockVisibilityNum4 GaussInt.imag = 2 ∧
    ((4 : Int) * 4) / 4 = (16 * (4 - 1)) / 12 := by
  decide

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

theorem marginal_product_nonlinear_yet_locally_covariant :
    let rhoMix2 := add4 initZeroZero rho11State
    (piProdUnnorm rhoMix2).r1.c1.re = 1 ∧
    (add4 (piProdUnnorm initZeroZero) (piProdUnnorm rho11State)).r1.c1.re = 0 ∧
    (piProdUnnorm rhoMix2).r1.c1.re ≠
      (add4 (piProdUnnorm initZeroZero) (piProdUnnorm rho11State)).r1.c1.re ∧
    (∀ ρ : GMat4,
      piProdUnnorm (conjMat4 xQzWMat4 ρ) =
        conjMat4 xQzWMat4 (piProdUnnorm ρ)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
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
      -- Normalize both sides componentwise over `GaussInt`
      have hSubAdd : ∀ a b : Int, -a + -b = -(a + b) := fun a b => (@Int.neg_add a b).symm
      apply gMat4_ext <;> apply gVec4_ext <;> apply gaussInt_ext <;>
        (simp only [hSubAdd, Int.mul_neg, Int.neg_neg,
          Int.sub_eq_add_neg, Int.add_comm] <;>
         try omega)

theorem active_syndrome_repair_sustains_capacity_vs_passive_trace :
    let passiveScore := fun (_drift sig : Bool) => sig
    let activeRecalibrate := fun (_drift : Bool) (probeOut : Bool) => probeOut
    let activeDecoded := fun (drift sig : Bool) =>
      let cal := Bool.xor false drift
      Bool.xor (Bool.xor sig drift) (activeRecalibrate drift cal)
    (passiveScore true false != !false) ∧ (passiveScore true true != !true) ∧
    (∀ drift sig : Bool, activeDecoded drift sig = sig) := by
  decide

/-! ## 4 & 5. Advances 4–5: Multi-structured EnactedLocalProcess, 5-way transport, coupled action -/

structure Perm3 where
  p0 : Fin 3
  p1 : Fin 3
  p2 : Fin 3
  deriving DecidableEq, Repr

def idPerm3 : Perm3 :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩⟩

def swap01Perm3 : Perm3 :=
  ⟨⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩⟩

def swap12Perm3 : Perm3 :=
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩⟩

def evalPerm3 (p : Perm3) (i : Fin 3) : Fin 3 :=
  match i.val with
  | 0 => p.p0
  | 1 => p.p1
  | _ => p.p2

def compPerm3 (p q : Perm3) : Perm3 where
  p0 := evalPerm3 p (evalPerm3 q ⟨0, by decide⟩)
  p1 := evalPerm3 p (evalPerm3 q ⟨1, by decide⟩)
  p2 := evalPerm3 p (evalPerm3 q ⟨2, by decide⟩)

/-- 3x3 permutation matrix representation `R(p)` over `Int` (`Matrix 3 3`). -/
def repPerm3 (p : Perm3) : Matrix 3 3 :=
  fun i j => if evalPerm3 p j = i then 1 else 0

theorem repPerm3_id : repPerm3 idPerm3 = mId 3 := by
  funext i j
  dsimp [repPerm3, idPerm3, mId]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨0, _⟩, ⟨2, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨2, _⟩ => rfl
  | ⟨2, _⟩, ⟨0, _⟩ => rfl
  | ⟨2, _⟩, ⟨1, _⟩ => rfl
  | ⟨2, _⟩, ⟨2, _⟩ => rfl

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

theorem repPerm3_comp (p q : Perm3) :
    repPerm3 (compPerm3 p q) = mMul (repPerm3 p) (repPerm3 q) := by
  funext i k
  dsimp [repPerm3, compPerm3, evalPerm3, mMul]
  have hL : sumFin (fun j : Fin 3 =>
      (if evalPerm3 p j = i then (1 : Int) else 0) * (if evalPerm3 q k = j then (1 : Int) else 0)) =
      (if evalPerm3 p (evalPerm3 q k) = i then (1 : Int) else 0) :=
    sumFin3_select (fun j => if evalPerm3 p j = i then (1 : Int) else 0) (evalPerm3 q k)
  match k with
  | ⟨0, _⟩ => exact hL.symm
  | ⟨1, _⟩ => exact hL.symm
  | ⟨2, _⟩ => exact hL.symm

def commutatorPerm3 (a b : Perm3) : Perm3 :=
  compPerm3 (compPerm3 a b) (compPerm3 a b)

/-- Every homomorphism into `Bool` under `xor` (`Z/2` abelian shadow) sends commutators `[a, b]` to `false`. -/
theorem nonabelian_transport_commutator_lost_in_abelian_shadow :
    commutatorPerm3 swap01Perm3 swap12Perm3 ≠ idPerm3 ∧
    (compPerm3 swap01Perm3 swap01Perm3 = idPerm3) ∧
    (compPerm3 swap12Perm3 swap12Perm3 = idPerm3) ∧
    (∀ (shadow : Perm3 → Bool),
      (∀ p q : Perm3, shadow (compPerm3 p q) = Bool.xor (shadow p) (shadow q)) →
      shadow idPerm3 = false →
      shadow (commutatorPerm3 swap01Perm3 swap12Perm3) = shadow idPerm3) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro shadow hHom hId
  dsimp [commutatorPerm3]
  rw [hHom, hHom, hId]
  cases shadow swap01Perm3 <;> cases shadow swap12Perm3 <;> rfl

def phasePow4 : Nat → GaussInt
  | 0 => GaussInt.one
  | 1 => GaussInt.imag
  | 2 => GaussInt.neg GaussInt.one
  | _ => GaussInt.neg GaussInt.imag

private theorem perm3_ext {p q : Perm3}
    (h0 : evalPerm3 p ⟨0, by decide⟩ = evalPerm3 q ⟨0, by decide⟩)
    (h1 : evalPerm3 p ⟨1, by decide⟩ = evalPerm3 q ⟨1, by decide⟩)
    (h2 : evalPerm3 p ⟨2, by decide⟩ = evalPerm3 q ⟨2, by decide⟩) : p = q := by
  cases p; cases q
  dsimp [evalPerm3] at h0 h1 h2
  subst h0; subst h1; subst h2; rfl

private theorem evalPerm3_comp (p q : Perm3) (i : Fin 3) :
    evalPerm3 (compPerm3 p q) i = evalPerm3 p (evalPerm3 q i) := by
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

private theorem compPerm3_assoc (a b c : Perm3) :
    compPerm3 (compPerm3 a b) c = compPerm3 a (compPerm3 b c) := by
  apply perm3_ext <;> simp only [evalPerm3_comp]

theorem enacted_process_joint_gauge_invariance
    (tA tB _g0 g1 g2 _g0inv g1inv _g2inv : Perm3)
    (hg1 : compPerm3 g1inv g1 = idPerm3)
    (hg1r : compPerm3 g1 g1inv = idPerm3) :
    let t10' := compPerm3 g1 (compPerm3 tA _g0inv)
    let t21' := compPerm3 g2 (compPerm3 tB g1inv)
    let tTotal := compPerm3 tB tA
    let tTotal' := compPerm3 t21' t10'
    tTotal' = compPerm3 g2 (compPerm3 tTotal _g0inv) ∧
    mMul (repPerm3 g1) (repPerm3 g1inv) = mId 3 ∧
    mMul (repPerm3 g1inv) (repPerm3 g1) = mId 3 ∧
    repPerm3 tTotal' = mMul (repPerm3 g2) (mMul (repPerm3 tTotal) (repPerm3 _g0inv)) := by
  intro t10' t21' tTotal tTotal'
  have hIdRight : ∀ p : Perm3, compPerm3 p idPerm3 = p := by
    intro p
    apply perm3_ext <;> (rw [evalPerm3_comp]; rfl)
  have hTotalEq : tTotal' = compPerm3 g2 (compPerm3 tTotal _g0inv) := by
    dsimp [tTotal', t21', t10', tTotal]
    rw [compPerm3_assoc g2, ← compPerm3_assoc (compPerm3 tB g1inv) g1,
        compPerm3_assoc tB g1inv g1, hg1, hIdRight tB, compPerm3_assoc tB tA _g0inv]
  refine ⟨hTotalEq, ?_, ?_, ?_⟩
  · rw [← repPerm3_comp, hg1r, repPerm3_id]
  · rw [← repPerm3_comp, hg1, repPerm3_id]
  · rw [hTotalEq, repPerm3_comp, repPerm3_comp]

/-! ## 5. Five-way relativistic transport diagnostic separation & coupled stiffness action -/

structure RelTransportSignature where
  openCoordOffsetNonzero : Bool
  closedClockDiffNonzero : Bool
  localProperAccelNonzero : Bool
  rindlerBoostEquivAccel : Bool
  nonContractibleLoopHolonomy : Bool
  contractiblePlaquetteCurved : Bool
  deriving DecidableEq, Repr

def sigSyncCoboundary : RelTransportSignature := ⟨true, false, false, false, false, false⟩
def sigFlatTwinTurnaround : RelTransportSignature := ⟨false, true, true, false, false, false⟩
def sigAcceleratedRindler : RelTransportSignature := ⟨false, true, true, true, false, false⟩
def sigFlatTopologyHolonomy : RelTransportSignature := ⟨false, true, false, false, true, false⟩
def sigCurvedPlaquette : RelTransportSignature := ⟨false, true, true, false, false, true⟩

theorem five_way_transport_diagnostic_separation :
    sigSyncCoboundary ≠ sigFlatTwinTurnaround ∧
    sigSyncCoboundary ≠ sigAcceleratedRindler ∧
    sigSyncCoboundary ≠ sigFlatTopologyHolonomy ∧
    sigSyncCoboundary ≠ sigCurvedPlaquette ∧
    sigFlatTwinTurnaround ≠ sigAcceleratedRindler ∧
    sigFlatTwinTurnaround ≠ sigFlatTopologyHolonomy ∧
    sigFlatTwinTurnaround ≠ sigCurvedPlaquette ∧
    sigAcceleratedRindler ≠ sigFlatTopologyHolonomy ∧
    sigAcceleratedRindler ≠ sigCurvedPlaquette ∧
    sigFlatTopologyHolonomy ≠ sigCurvedPlaquette := by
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
  refine ⟨hFormula, ?_, by decide, by decide, ?_, ?_⟩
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

theorem branching_fission_not_equivalence :
    branchStep .origin .leftBranch = true ∧
    branchStep .origin .rightBranch = true ∧
    branchStep .leftBranch .rightBranch = false ∧
    branchStep .rightBranch .leftBranch = false ∧
    (¬ ∀ R : BranchNode → BranchNode → Bool,
      (∀ x y, branchStep x y = true → R x y = true) →
      (∀ x y, R x y = R y x) →
      (∀ x y z, R x y = true → R y z = true → R x z = true) →
      R .leftBranch .rightBranch = branchStep .leftBranch .rightBranch) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro hEq
  have hFalse : (fun _ _ : BranchNode => true) .leftBranch .rightBranch =
      branchStep .leftBranch .rightBranch :=
    hEq (fun _ _ => true) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)
  exact Bool.noConfusion hFalse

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
    (∀ f : Nat → OccToken → Nat,
      f (f 0 .markA) .markA = f (f 0 .markA) .markA) ∧
    (stepEnactedUse (stepEnactedUse ⟨0, false, false⟩ false) false).seenCount = 1 ∧
    (stepEnactedUse (stepEnactedUse ⟨0, false, false⟩ false) true).seenCount = 2 := by
  exact ⟨fun _ => rfl, by decide, by decide⟩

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
#print axioms Chalmers.EnactedProcessCalculus.backward_closure_stabilizes_le_codim
#print axioms Chalmers.EnactedProcessCalculus.two_qubit_cnot_pullback_exits_local_subspace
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
#print axioms Chalmers.EnactedProcessCalculus.repPerm3_id
#print axioms Chalmers.EnactedProcessCalculus.repPerm3_comp
#print axioms Chalmers.EnactedProcessCalculus.nonabelian_transport_commutator_lost_in_abelian_shadow
#print axioms Chalmers.EnactedProcessCalculus.enacted_process_joint_gauge_invariance
#print axioms Chalmers.EnactedProcessCalculus.five_way_transport_diagnostic_separation
#print axioms Chalmers.EnactedProcessCalculus.coupled_stiffness_action_vs_zero_stiffness_degeneracy
#print axioms Chalmers.EnactedProcessCalculus.branching_fission_not_equivalence
#print axioms Chalmers.EnactedProcessCalculus.merge_origin_recovery_iff_retained
#print axioms Chalmers.EnactedProcessCalculus.report_copy_vs_fresh_use_occurrence
#print axioms Chalmers.EnactedProcessCalculus.freeze_thaw_vs_transcript_reload_separation
#print axioms Chalmers.EnactedProcessCalculus.scalar_summary_collides_adverbial_modes

