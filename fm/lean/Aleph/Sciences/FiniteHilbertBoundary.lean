







import HWKernel
import Aleph.Sciences.Quantum.Majorana.Core
import ReversibilityGate
import FreeLinearization
import InnerProductAdmission
import PermutationUnitary
import HilbertWalkPhaseBlindPresentation
import PhaseFiber
import InterferenceNonDescent
import AlephExternal.Sciences.Physics.Quantum.BornPairingBoundary
import TensorCompositionBoundary
import IrreversibleFork
import ContinuousDynamicsFork

/-!
# AlephExternal.Sciences.Physics.Quantum.FiniteHilbertBoundary

Moved verbatim from `fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean` (pin `abc966fa`) when the
`fm/lean/Sciences` folder was eliminated (no shims). Route: aleph-external-unresolved-bare-imports.
AuthorityEffect: None. Original sha256: 1b1b4d1524dfbd66dc8b509f589469ba4ca6529b579e62935fb25f09187597b5
-/

namespace HilbertWalk.FiniteHilbertBoundary

open ProjectionFiber.Core (ZeroRel)
open HilbertWalk.HWKernel
open HilbertWalk.ReversibilityGate
open HilbertWalk.FreeLinearization
open HilbertWalk.InnerProductAdmission
open HilbertWalk.PermutationUnitary
open HilbertWalk.PhaseBlindPresentation
open HilbertWalk.PhaseFiber
open HilbertWalk.InterferenceNonDescent
open HilbertWalk.BornPairingBoundary
open HilbertWalk.TensorCompositionBoundary
open HilbertWalk.IrreversibleFork
open HilbertWalk.ContinuousDynamicsFork

structure ImportLedger where
  permutation_isometry_envelope_flag : Bool
  phase_fiber_nonempty : Bool
  interference_non_descent : Bool
  complex_phase_selected : Bool
  born_uniqueness : Bool
  tensor_composition_forced : Bool
  channels_canonical : Bool
  continuum_dynamics : Bool

def walkLedger : ImportLedger where
  permutation_isometry_envelope_flag := true
  phase_fiber_nonempty := true
  interference_non_descent := true
  complex_phase_selected := false
  born_uniqueness := false
  tensor_composition_forced := false
  channels_canonical := false
  continuum_dynamics := false

def AllDischarged (L : ImportLedger) : Bool :=
  L.permutation_isometry_envelope_flag && L.phase_fiber_nonempty &&
    L.interference_non_descent && L.complex_phase_selected &&
    L.born_uniqueness && L.tensor_composition_forced &&
    L.channels_canonical && L.continuum_dynamics

theorem import_ledger_gate :
    AllDischarged walkLedger = false ∧
      (walkLedger.permutation_isometry_envelope_flag &&
        walkLedger.phase_fiber_nonempty &&
        walkLedger.interference_non_descent) = true :=
  ⟨rfl, rfl⟩

#print axioms import_ledger_gate

theorem finite_hilbert_boundary :
    (∀ {K Q : Type} (P : StarRingPack K) [DecidableEq Q]
      (E : Enum Q) {τ : Q → Q} (R : Reversible τ) (u v : Vec K Q),
      sesq P E (permU P R u) (permU P R v) = sesq P E u v) ∧
    (ZeroRel (phasePD Bool) psi1 psi2 ∧ psi1 ≠ psi2) ∧
    (¬(∀ q : Bool, readout psi1 q = readout psi2 q)) ∧
    (¬ ∃ f : (Bool → Int) → (Bool → Int),
      ∀ v : Vec GaussInt Bool, readout v = f (phaseBlind v)) ∧
    (¬ ∃ f : (Bool → Int) → (Bool → Int),
      ∀ v : Vec Int Bool, iReadout v = f (iWeights v)) ∧
    (∀ q : Bool, 0 ≤ quartic psi21 q) ∧
    (¬(∀ q : Bool, phaseBlind psi21 q = quartic psi21 q)) ∧
    (¬ ∃ u v : Bool → Int,
      ∀ p : Bool × Bool, bell p = tensor u v p) ∧
    (∀ w : Sum Bool Bool → Int, sumJoin (sumSplit w) = w) ∧
    (¬ ∃ U : Vec Int Bool → Vec Int Bool,
      (∀ u v : Vec Int Bool,
        sesq intPack enumBool (U u) (U v) =
          sesq intPack enumBool u v) ∧
      U (delta intPack false) = delta intPack false ∧
      U (delta intPack true) = delta intPack false) ∧
    ((∀ a b : Bool, (dil1 (a, b)).1 = (dil2 (a, b)).1) ∧
      ¬(∀ a b : Bool, dil1 (a, b) = dil2 (a, b))) ∧
    (¬ ∃ σ : Bool → Bool, ∀ q : Bool, σ (σ q) = toggle q) ∧
    (∀ (v : Vec GaussInt Bool) (q : Bool),
      sqrtSwap (sqrtSwap v) q = scale4 (ampSwap v) q) ∧
    (¬(∀ v : Vec GaussInt Bool, ∀ q : Bool,
      sqrtSwap v q = sqrtSwapNeg v q)) := by
  refine ⟨?_, relative_phase_in_fiber, mix_separates,
    no_descent_through_fiber, int_no_descent, quartic_rival.1,
    quartic_rival.2.2.2, bell_not_product,
    sum_component_embedding_surjective,
    collapse_no_isometry, ⟨same_reduction, dilations_distinct⟩,
    no_report_half_step,
    fun v q => sqrtSwap_squares_to_scaled_swap v q,
    interpolant_not_unique⟩
  intro K Q P inst E τ R u v
  exact permutation_isometry P E R u v

#print axioms finite_hilbert_boundary

end HilbertWalk.FiniteHilbertBoundary

private def l5aProvenance : String :=
  "Origin: lean4/FiniteHilbertBoundary.lean Claim: import_ledger_gate AuthorityEffect: None Scope Fence: this file does not claim unproved continuum physics and does not inherit authority beyond its proved statements Level: L5"

namespace HilbertWalk.FiniteHilbertBoundary

open HilbertWalk.HWKernel
open HilbertWalk.FreeLinearization
open HilbertWalk.InnerProductAdmission (gauss_self_real int_sq_nonneg)
open HilbertWalk.PhaseBlindPresentation

-- ============================================================================
-- Stage 09 (`TFQ-0310`): `qm_122` Theorem 3.2 Row-Monomial Intensity Descent,
-- Two-Nonzero-Entry Cross-Term Obstruction, and `n = 3` Projective Non-Descent
-- ============================================================================

/-- Norm-squared weight `|z|^2 = Re(conj(z) * z)` on `GaussInt`. -/
def gWeight (z : GaussInt) : Int :=
  (GaussInt.gmul (GaussInt.gconj z) z).re

theorem gconj_gmul_self_prod (a b : GaussInt) :
    GaussInt.gmul (GaussInt.gconj (GaussInt.gmul a b)) (GaussInt.gmul a b) =
      GaussInt.gmul (GaussInt.gmul (GaussInt.gconj a) a)
        (GaussInt.gmul (GaussInt.gconj b) b) := by
  rw [GaussInt.gconj_mul, GaussInt.gmul_assoc,
    ← GaussInt.gmul_assoc (GaussInt.gconj b) a b,
    GaussInt.gmul_comm (GaussInt.gconj b) a,
    GaussInt.gmul_assoc a (GaussInt.gconj b) b,
    ← GaussInt.gmul_assoc]

theorem gWeight_mul (a b : GaussInt) :
    gWeight (GaussInt.gmul a b) = gWeight a * gWeight b := by
  unfold gWeight
  rw [gconj_gmul_self_prod]
  have hmul_re (x y : GaussInt) : (GaussInt.gmul x y).re = x.re * y.re - x.im * y.im := rfl
  rw [hmul_re]
  have ha : (GaussInt.gmul (GaussInt.gconj a) a).im = 0 := (gauss_self_real a).1
  have hb : (GaussInt.gmul (GaussInt.gconj b) b).im = 0 := (gauss_self_real b).1
  rw [ha, hb]
  omega

theorem gWeight_conj (a : GaussInt) :
    gWeight (GaussInt.gconj a) = gWeight a := by
  unfold gWeight
  rw [GaussInt.gconj_conj, GaussInt.gmul_comm]

/-- `qm_122` Theorem 3.2 Forward Direction (`TFQ-0310`): Every row-monomial operator
`(U v)_q = c_q * v_{σ(q)}` (at most one nonzero entry per row) descends through the phase-blind
intensity map `phaseBlind v q = |v_q|^2` as `|(U v)_q|^2 = |c_q|^2 * |v_{σ(q)}|^2`. -/
theorem row_monomial_intensity_descent {Q : Type}
    (c : Q → GaussInt) (σ : Q → Q) (v : Vec GaussInt Q) (q : Q) :
    phaseBlind (fun x => GaussInt.gmul (c x) (v (σ x))) q =
      gWeight (c q) * phaseBlind v (σ q) :=
  gWeight_mul (c q) (v (σ q))

theorem gadd_mul (a b c : GaussInt) :
    GaussInt.gmul (GaussInt.gadd a b) c =
      GaussInt.gadd (GaussInt.gmul a c) (GaussInt.gmul b c) :=
  gaussPack.add_mul a b c

theorem gWeight_add_expand (a b : GaussInt) :
    gWeight (GaussInt.gadd a b) =
      gWeight a + gWeight b + 2 * (GaussInt.gmul (GaussInt.gconj a) b).re := by
  have hexp :
      GaussInt.gmul (GaussInt.gconj (GaussInt.gadd a b)) (GaussInt.gadd a b) =
        GaussInt.gadd
          (GaussInt.gadd (GaussInt.gmul (GaussInt.gconj a) a) (GaussInt.gmul (GaussInt.gconj a) b))
          (GaussInt.gadd (GaussInt.gmul (GaussInt.gconj b) a) (GaussInt.gmul (GaussInt.gconj b) b)) := by
    rw [GaussInt.gconj_add, gadd_mul, GaussInt.gmul_add, GaussInt.gmul_add]
  have hsymm :
      (GaussInt.gmul (GaussInt.gconj b) a).re = (GaussInt.gmul (GaussInt.gconj a) b).re := by
    have hconj :
        GaussInt.gconj (GaussInt.gmul (GaussInt.gconj a) b) =
          GaussInt.gmul (GaussInt.gconj b) a := by
      rw [GaussInt.gconj_mul, GaussInt.gconj_conj, GaussInt.gmul_comm]
    have hre := congrArg GaussInt.re hconj
    exact hre.symm
  unfold gWeight
  have hre_exp := congrArg GaussInt.re hexp
  have hadd_re (x y : GaussInt) : (GaussInt.gadd x y).re = x.re + y.re := rfl
  rw [hadd_re, hadd_re, hadd_re, hsymm] at hre_exp
  omega

theorem gmul_gneg_right (x y : GaussInt) :
    GaussInt.gmul x (GaussInt.gneg y) = GaussInt.gneg (GaussInt.gmul x y) := by
  cases x with
  | mk xr xi =>
    cases y with
    | mk yr yi =>
      simp only [GaussInt.gmul, GaussInt.gneg, Int.mul_neg,
        Int.sub_eq_add_neg, Int.neg_add, Int.neg_neg]

theorem gWeight_neg (b : GaussInt) :
    gWeight (GaussInt.gneg b) = gWeight b := by
  have hneg : GaussInt.gneg b = GaussInt.gmul (GaussInt.gneg GaussInt.gone) b := by
    cases b
    simp [GaussInt.gneg, GaussInt.gmul, GaussInt.gone]
  rw [hneg, gWeight_mul]
  have hone : gWeight (GaussInt.gneg GaussInt.gone) = 1 := by decide
  rw [hone, Int.one_mul]

theorem gmul_gi_re (z : GaussInt) :
    (GaussInt.gmul z GaussInt.gi).re = -z.im := by
  cases z
  simp [GaussInt.gmul, GaussInt.gi]

/-- `qm_122` Theorem 3.2 Converse (`TFQ-0310`): For any two row entries `a, b : GaussInt`, the
cross-term differences across the same-intensity phase fibers `(1, ±1)` and `(1, ±i)` equal
`4 * Re(conj(a) b)` and `-4 * Im(conj(a) b)`; if both cross terms vanish so that row intensity
is constant across those fibers, then `|a|^2 * |b|^2 = 0` (at least one entry has zero norm). -/
theorem row_two_nonzero_cross_term_obstruction (a b : GaussInt) :
    gWeight (GaussInt.gadd a b) - gWeight (GaussInt.gadd a (GaussInt.gneg b)) =
      4 * (GaussInt.gmul (GaussInt.gconj a) b).re ∧
    gWeight (GaussInt.gadd a (GaussInt.gmul b GaussInt.gi)) -
        gWeight (GaussInt.gadd a (GaussInt.gneg (GaussInt.gmul b GaussInt.gi))) =
      -4 * (GaussInt.gmul (GaussInt.gconj a) b).im ∧
    (gWeight (GaussInt.gadd a b) = gWeight (GaussInt.gadd a (GaussInt.gneg b)) →
     gWeight (GaussInt.gadd a (GaussInt.gmul b GaussInt.gi)) =
       gWeight (GaussInt.gadd a (GaussInt.gneg (GaussInt.gmul b GaussInt.gi))) →
     gWeight a * gWeight b = 0) := by
  have hneg_re (x : GaussInt) : (GaussInt.gneg x).re = -x.re := rfl
  have hdiff1 :
      gWeight (GaussInt.gadd a b) - gWeight (GaussInt.gadd a (GaussInt.gneg b)) =
        4 * (GaussInt.gmul (GaussInt.gconj a) b).re := by
    rw [gWeight_add_expand a b, gWeight_add_expand a (GaussInt.gneg b),
      gWeight_neg b, gmul_gneg_right, hneg_re]
    omega
  have hdiff2 :
      gWeight (GaussInt.gadd a (GaussInt.gmul b GaussInt.gi)) -
          gWeight (GaussInt.gadd a (GaussInt.gneg (GaussInt.gmul b GaussInt.gi))) =
        -4 * (GaussInt.gmul (GaussInt.gconj a) b).im := by
    rw [gWeight_add_expand a (GaussInt.gmul b GaussInt.gi),
      gWeight_add_expand a (GaussInt.gneg (GaussInt.gmul b GaussInt.gi)),
      gWeight_neg (GaussInt.gmul b GaussInt.gi), gmul_gneg_right, hneg_re]
    have hassoc :
        GaussInt.gmul (GaussInt.gconj a) (GaussInt.gmul b GaussInt.gi) =
          GaussInt.gmul (GaussInt.gmul (GaussInt.gconj a) b) GaussInt.gi := by
      rw [← GaussInt.gmul_assoc]
    rw [hassoc, gmul_gi_re]
    omega
  refine ⟨hdiff1, hdiff2, ?_⟩
  intro heq1 heq2
  have hre0 : (GaussInt.gmul (GaussInt.gconj a) b).re = 0 := by omega
  have him0 : (GaussInt.gmul (GaussInt.gconj a) b).im = 0 := by omega
  have hprod_zero : GaussInt.gmul (GaussInt.gconj a) b = GaussInt.gzero := by
    cases h : GaussInt.gmul (GaussInt.gconj a) b with
    | mk r i =>
      rw [h] at hre0 him0
      dsimp at hre0 him0
      subst hre0; subst him0
      rfl
  have hw_zero : gWeight (GaussInt.gmul (GaussInt.gconj a) b) = 0 := by
    rw [hprod_zero]
    decide
  rw [gWeight_mul, gWeight_conj] at hw_zero
  exact hw_zero

/-- 3-state vectors over `GaussInt` (`Z[i]^3`) for the `n = 3` projective quotient check (`TFQ-0310`). -/
def psi3Plus : Fin 3 → GaussInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨1, 0⟩
  | ⟨2, _⟩ => ⟨1, 0⟩

def psi3Minus : Fin 3 → GaussInt
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨-1, 0⟩
  | ⟨2, _⟩ => ⟨1, 0⟩

/-- 3-state norm-doubling interferometer step `mix3` on `Z[i]^3`. -/
def mix3 (v : Fin 3 → GaussInt) : Fin 3 → GaussInt
  | ⟨0, _⟩ => GaussInt.gadd (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)
  | ⟨1, _⟩ => GaussInt.gadd (v ⟨0, by decide⟩) (GaussInt.gneg (v ⟨1, by decide⟩))
  | ⟨2, _⟩ => GaussInt.gmul ⟨1, 1⟩ (v ⟨2, by decide⟩)

/-- Total norm-squared on `Fin 3 → GaussInt`. -/
def totalWeight3 (v : Fin 3 → GaussInt) : Int :=
  gWeight (v ⟨0, by decide⟩) + gWeight (v ⟨1, by decide⟩) + gWeight (v ⟨2, by decide⟩)

/-- Projective normalized Born-share readout `p_k(v) = |v_k|^2 / ∑_j |v_j|^2` on `Fin 3 → GaussInt`. -/
def projectiveBorn3 (v : Fin 3 → GaussInt) (k : Fin 3) : Rat :=
  Rat.divInt (gWeight (v k)) (totalWeight3 v)

/-- `n = 3` Projective Readout Non-Descent (`TFQ-0310`): `psi3Plus = (1, 1, 1)` and
`psi3Minus = (1, -1, 1)` share the identical normalized Born-share distribution `(1/3, 1/3, 1/3)`,
yet `mix3` maps them to distinct normalized Born-share distributions `(2/3, 0, 1/3)` vs
`(0, 2/3, 1/3)`, so no function `f` on projective Born-share distributions can intertwine `mix3`. -/
theorem dim3_projective_readout_non_descent
    (f : (Fin 3 → Rat) → (Fin 3 → Rat)) :
    projectiveBorn3 psi3Plus = projectiveBorn3 psi3Minus ∧
    projectiveBorn3 (mix3 psi3Plus) ⟨0, by decide⟩ ≠
      projectiveBorn3 (mix3 psi3Minus) ⟨0, by decide⟩ ∧
    ¬(∀ v : Fin 3 → GaussInt, projectiveBorn3 (mix3 v) = f (projectiveBorn3 v)) := by
  have hsame : projectiveBorn3 psi3Plus = projectiveBorn3 psi3Minus := by
    funext k
    rcases k with ⟨val, hlt⟩
    match val with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  have hsep :
      projectiveBorn3 (mix3 psi3Plus) ⟨0, by decide⟩ ≠
        projectiveBorn3 (mix3 psi3Minus) ⟨0, by decide⟩ := by
    decide
  refine ⟨hsame, hsep, ?_⟩
  intro hf
  have h1 := hf psi3Plus
  have h2 := hf psi3Minus
  rw [hsame] at h1
  have heq := congrFun (h1.trans h2.symm) ⟨0, by decide⟩
  exact hsep heq

#print axioms row_monomial_intensity_descent
#print axioms row_two_nonzero_cross_term_obstruction
#print axioms dim3_projective_readout_non_descent

end HilbertWalk.FiniteHilbertBoundary

