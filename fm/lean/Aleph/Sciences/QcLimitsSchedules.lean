/-
Recomposed into Aleph (Slice C, AuthorityEffect: None; not pushed).
Origin: fm/lean/Sciences/Physics/Quantum/Majorana/QcLimitsSchedules.lean at dbccpage/omega_codex pin 5eb6fab6adefea30ec142e2a336baf157911a226.
Mechanical changes only: this banner and import rewriting to Aleph.Sciences.* where applicable.
-/
/-
  QcLimitsSchedules.lean

  Init-only arithmetic for the H1/H2/H3a prompt schedules.
  AuthorityEffect: None.
  A `sufficientStop` predicate is one sufficient comparison on the declared
  integer carriers. It is not a necessary condition, not a device law, and
  not a complexity theorem.
  No Mathlib. No `sorry`. No `admit`. No custom axiom. No `Classical.choice`.
  No `native_decide`.
-/

namespace QcLimitsSchedules

/-- Declared integer carriers for one length schedule.
    `gammaNum/gammaDen` and `tauNum/tauDen` are the factors of the parity-switch
    product. `snrNum/snrDen` is the loop-readout ratio. The line `1` below is a
    term of this schedule, not a measured device threshold. -/
structure H1Schedule where
  delta0 : Nat
  sigmaV : Nat
  gammaNum : Nat
  gammaDen : Nat
  tauNum : Nat
  tauDen : Nat
  snrNum : Nat
  snrDen : Nat
  length : Nat

def residualGap (s : H1Schedule) : Int := (s.delta0 : Int) - (s.sigmaV : Int)

def expNum (s : H1Schedule) : Int := residualGap s ^ s.length

def exposureNum (s : H1Schedule) : Nat := s.gammaNum * s.tauNum

def exposureDen (s : H1Schedule) : Nat := s.gammaDen * s.tauDen

/-- `(Δ₀ - σ_V)^L * (γ_den * τ_den)`. -/
def leftCleared (s : H1Schedule) : Int :=
  expNum s * (exposureDen s : Int)

/-- `(γ_num * τ_num) * Δ₀^L`. -/
def rightCleared (s : H1Schedule) : Int :=
  (exposureNum s : Int) * ((s.delta0 : Int) ^ s.length)

def noPositiveResidual (s : H1Schedule) : Bool :=
  decide (s.delta0 = 0 ∨ residualGap s ≤ 0)

/-- Sufficient on a positive residual gap and a positive exposure denominator.
    Not the same predicate as `noPositiveResidual`. -/
def expDominatedByExposure (s : H1Schedule) : Bool :=
  decide (
    residualGap s > 0 ∧
    s.delta0 > 0 ∧
    exposureDen s > 0 ∧
    leftCleared s ≤ rightCleared s)

/-- Undefined denominator, or ratio ≤ 1, on this schedule's declared line. -/
def snrNotAboveDeclaredLine (s : H1Schedule) : Bool :=
  decide (s.snrDen = 0 ∨ s.snrNum ≤ s.snrDen)

def h1SufficientStop (s : H1Schedule) : Bool :=
  noPositiveResidual s || expDominatedByExposure s || snrNotAboveDeclaredLine s

def quarter : H1Schedule :=
  { delta0 := 2, sigmaV := 1, gammaNum := 1, gammaDen := 1
    tauNum := 1, tauDen := 4, snrNum := 3, snrDen := 1, length := 3 }

def sixteenth : H1Schedule :=
  { delta0 := 2, sigmaV := 1, gammaNum := 1, gammaDen := 1
    tauNum := 1, tauDen := 16, snrNum := 3, snrDen := 1, length := 3 }

def lowSnr : H1Schedule :=
  { delta0 := 2, sigmaV := 1, gammaNum := 1, gammaDen := 1
    tauNum := 1, tauDen := 16, snrNum := 1, snrDen := 2, length := 3 }

def closedGap : H1Schedule :=
  { delta0 := 2, sigmaV := 2, gammaNum := 1, gammaDen := 1
    tauNum := 1, tauDen := 4, snrNum := 3, snrDen := 1, length := 3 }

def zeroGamma : H1Schedule := { quarter with gammaDen := 0 }

def zeroTau : H1Schedule := { quarter with tauDen := 0 }

def zeroSnr : H1Schedule := { quarter with snrDen := 0 }

def lengthZero : H1Schedule := { quarter with length := 0 }

theorem quarter_gap_meets_exposure :
    residualGap quarter > 0 ∧ leftCleared quarter ≤ rightCleared quarter := by
  decide

theorem sixteenth_gap_misses_exposure :
    residualGap sixteenth > 0 ∧ ¬ (leftCleared sixteenth ≤ rightCleared sixteenth) := by
  decide

theorem quarter_is_exposure_dominated :
    expDominatedByExposure quarter = true := by
  decide

theorem sixteenth_is_not_exposure_dominated :
    expDominatedByExposure sixteenth = false := by
  decide

theorem quarter_stop_holds :
    h1SufficientStop quarter = true := by
  decide

theorem sixteenth_stop_fails :
    h1SufficientStop sixteenth = false := by
  decide

theorem low_snr_hits_the_declared_line :
    snrNotAboveDeclaredLine lowSnr = true ∧
      residualGap lowSnr > 0 ∧ lowSnr.delta0 > 0 ∧ exposureDen lowSnr > 0 := by
  decide

theorem low_snr_is_not_exposure_domination :
    expDominatedByExposure lowSnr = false := by
  decide

theorem closed_gap_has_no_positive_residual :
    noPositiveResidual closedGap = true := by
  decide

theorem closed_gap_is_not_exposure_domination :
    expDominatedByExposure closedGap = false := by
  decide

theorem closed_gap_snr_line_is_false :
    snrNotAboveDeclaredLine closedGap = false := by
  decide

theorem closed_gap_stops_on_the_residual_arm :
    h1SufficientStop closedGap = true := by
  decide

theorem low_snr_residual_is_positive :
    noPositiveResidual lowSnr = false := by
  decide

theorem low_snr_stops_on_the_line :
    h1SufficientStop lowSnr = true := by
  decide

theorem zero_gamma_den_blocks_domination :
    exposureDen zeroGamma = 0 ∧ expDominatedByExposure zeroGamma = false := by
  decide

theorem zero_tau_den_blocks_domination :
    zeroTau.tauDen = 0 ∧ expDominatedByExposure zeroTau = false := by
  decide

theorem zero_snr_den_trips_the_line :
    zeroSnr.snrDen = 0 ∧ snrNotAboveDeclaredLine zeroSnr = true := by
  decide

theorem length_zero_misses_exposure :
    lengthZero.length = 0 ∧ expDominatedByExposure lengthZero = false := by
  decide

/-- Decoder/cooling account. `repairSlots` is `(d - 1) / 2` on `Nat`, the same
    shape as `repair_capacity_bound` in `repair_limit.rs`. This file does not
    restate a distance theorem. -/
structure H2Account where
  n : Nat
  d : Nat
  bDec : Nat
  lambdaBurst : Nat
  depth : Nat
  pCool : Nat

def repairSlots (a : H2Account) : Nat := (a.d - 1) / 2

def decoderMargin (a : H2Account) : Int :=
  (a.bDec : Int) * (repairSlots a : Int)
    - ((a.n * a.d) : Int) * ((a.lambdaBurst * a.depth) : Int)

def coolingMargin (a : H2Account) : Int :=
  (a.pCool : Int) - ((a.n * a.depth) : Int)

def h2SufficientStop (a : H2Account) : Bool :=
  decide (decoderMargin a < 0 ∨ coolingMargin a < 0)

def d2Burst : H2Account :=
  { n := 4, d := 2, bDec := 8, lambdaBurst := 1, depth := 1, pCool := 100 }

def d2Idle : H2Account :=
  { n := 4, d := 2, bDec := 8, lambdaBurst := 0, depth := 1, pCool := 100 }

def d31Idle : H2Account :=
  { n := 4, d := 31, bDec := 8, lambdaBurst := 0, depth := 1, pCool := 100 }

def d7Heavy : H2Account :=
  { n := 8, d := 7, bDec := 1, lambdaBurst := 2, depth := 4, pCool := 1000 }

def coolShort : H2Account :=
  { n := 4, d := 31, bDec := 100, lambdaBurst := 0, depth := 5, pCool := 1 }

theorem repair_slots_on_distance_two :
    repairSlots d2Burst = 0 := by
  decide

theorem repair_slots_on_idle_d31 :
    repairSlots d31Idle = 15 := by
  decide

theorem decoder_margin_on_distance_two_burst :
    decoderMargin d2Burst = -8 := by
  decide

theorem decoder_margin_on_distance_two_idle :
    decoderMargin d2Idle = 0 := by
  decide

theorem idle_distance_two_does_not_stop :
    h2SufficientStop d2Idle = false := by
  decide

theorem idle_d31_does_not_stop :
    h2SufficientStop d31Idle = false := by
  decide

theorem heavy_d7_stops :
    h2SufficientStop d7Heavy = true := by
  decide

theorem cooling_short_stops_on_cooling :
    coolingMargin coolShort < 0 ∧ ¬ (decoderMargin coolShort < 0) ∧
      h2SufficientStop coolShort = true := by
  decide

def bit (b : Bool) : Nat := if b then 1 else 0

def weight3 (a b c : Bool) : Nat := bit a + bit b + bit c

def parity3 (a b c : Bool) : Bool := xor (xor a b) c

/-- Recomputes weight and parity. The claimed pair is an input, not a stored verdict. -/
def certificateHolds (claimedWeight : Nat) (claimedOdd : Bool) (a b c : Bool) : Bool :=
  weight3 a b c == claimedWeight && parity3 a b c == claimedOdd

theorem this_plant_accepts_the_unflipped_certificate :
    certificateHolds 1 true true false false = true := by
  decide

theorem this_plant_rejects_the_stale_certificate_after_one_flip :
    certificateHolds 1 true false false false = false := by
  decide

theorem weight_match_with_parity_mismatch_fails :
    certificateHolds 1 false true false false = false := by
  decide

theorem parity_match_with_weight_mismatch_fails :
    certificateHolds 1 false true true false = false := by
  decide

def evenWeight (a b : Bool) : Bool := (bit a + bit b) % 2 == 0

theorem even_weight_on_both_false :
    evenWeight false false = true := by
  decide

theorem even_weight_on_both_true :
    evenWeight true true = true := by
  decide

theorem even_weight_on_one_true :
    evenWeight true false = false := by
  decide

end QcLimitsSchedules
