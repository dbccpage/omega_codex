/-
QC-H1-03 finite formal core: disorder-ABS indistinguishability,
correlated quasiparticle poisoning, M-R6.

AuthorityEffect: None. Staged only; not pushed.

Evidence class: kernel-checked finite statements on declared Terms.
Exact Int arithmetic only. Lean core / Init only; no imports.

Priced Terms (ASSUMED here, not derived in this file):
  * `localConductanceBin` collides on the two declared device states.
    The bin value is a declared discretization of a local conductance
    report; no device Hamiltonian, disorder distribution, bath model,
    Hilbert space, Born rule, tensor structure, or continuum limit
    enters any statement below.
  * `parityTarget` labels the two declared states with opposite Bool
    values, and `twistCorrelator` labels them with opposite Int signs.
    Whether a physical boundary-twist readout realizes that sign split
    on a given device is an empirical Term, OPEN.
  * The two-island flip weights are a declared symmetric family with
    marginal flip weight 4/16 per island and correlation shift t/16.
    No poisoning rate, braid duration, or bath spectral density enters.

What this file does not establish: any empirical device claim, any
threshold on sigma_V / Delta_0 or gamma_qp * tau_braid, and any
statement about a physical tetron. QC-H1-03 stays OPEN.
-/

namespace QcH103

/-! ## 1. Collision obstruction (general form) -/

/-- If a report collides on two inputs whose targets differ, no decoder
factoring through that report recovers the target on both inputs.
Domain: any types `α β γ`, any functions. Codomain: the stated
negation. Boundary check: if `target a = target b`, the hypothesis
`htar` fails and the statement is vacuous. -/
theorem no_decoder_of_collision {α β γ : Type} {report : α → β}
    {target : α → γ} {a b : α}
    (hrep : report a = report b) (htar : target a ≠ target b)
    (dec : β → γ) :
    ¬ ∀ s, dec (report s) = target s := by
  intro h
  apply htar
  rw [← h a, ← h b, hrep]

/-! ## 2. Declared device states: local report vs twist correlator -/

/-- Two declared device states. Labels only; no Hamiltonian is attached. -/
inductive DeviceState where
  | topoABS
  | disorderABS
deriving DecidableEq, Repr

/-- Declared parity target: opposite Bool values on the two states. -/
def parityTarget : DeviceState → Bool
  | .topoABS => true
  | .disorderABS => false

/-- Declared local conductance bin. ASSUMED Term: the same bin value on
both states. This is the indistinguishability input, not a derived
device result. -/
def localConductanceBin : DeviceState → Nat
  | _ => 1

/-- Declared boundary-twist parity correlator sign. ASSUMED Term:
opposite signs on the two states. Empirical realization is OPEN. -/
def twistCorrelator : DeviceState → Int
  | .topoABS => 1
  | .disorderABS => -1

/-- Joint report: local bin paired with the twist sign. -/
def jointReport (s : DeviceState) : Nat × Int :=
  (localConductanceBin s, twistCorrelator s)

theorem local_collision :
    localConductanceBin .topoABS = localConductanceBin .disorderABS := rfl

theorem parity_separates :
    parityTarget .topoABS ≠ parityTarget .disorderABS := by decide

theorem twist_separates :
    twistCorrelator .topoABS ≠ twistCorrelator .disorderABS := by decide

/-- Residual statement: no decoder factoring through the local bin
recovers the parity target on both declared states. -/
theorem no_local_decoder (dec : Nat → Bool) :
    ¬ ∀ s, dec (localConductanceBin s) = parityTarget s :=
  no_decoder_of_collision (a := .topoABS) (b := .disorderABS)
    rfl parity_separates dec

/-- Boundary check, threshold form: a threshold decoder on the local
bin is a special case of `no_local_decoder`, for every threshold. -/
def thresholdDecoder (c x : Nat) : Bool := decide (c ≤ x)

theorem no_threshold_decoder (c : Nat) :
    ¬ ∀ s, thresholdDecoder c (localConductanceBin s) = parityTarget s :=
  no_local_decoder (thresholdDecoder c)

/-- Refinement decoder adjoining the twist sign. -/
def twistDecoder (x : Int) : Bool := decide (0 < x)

theorem twist_decoder_recovers :
    ∀ s, twistDecoder (twistCorrelator s) = parityTarget s := by
  intro s
  cases s <;> decide

def jointDecoder (r : Nat × Int) : Bool := twistDecoder r.2

theorem joint_decoder_recovers :
    ∀ s, jointDecoder (jointReport s) = parityTarget s := by
  intro s
  cases s <;> decide

/-- The twist sign alone separates the two declared states. -/
theorem twist_injective :
    ∀ a b : DeviceState, twistCorrelator a = twistCorrelator b → a = b := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

/-! ## 3. Correlated two-island parity-flip weights

Declared symmetric family, weights in sixteenths, indexed by an exact
Int correlation shift `t`. `wXY` is the weight for flip pattern
(X flips?, Y flips?) with 1 = flip, 0 = no flip. Marginal flip weight
per island is held at 4/16 while `t` moves weight between the
single-flip cells and the no-flip / both-flip cells. -/

def w00 (t : Int) : Int := 9 + t
def w01 (t : Int) : Int := 3 - t
def w10 (t : Int) : Int := 3 - t
def w11 (t : Int) : Int := 1 + t

def totalWeight (t : Int) : Int := w00 t + w01 t + w10 t + w11 t
def marginalXFlip (t : Int) : Int := w10 t + w11 t
def marginalYFlip (t : Int) : Int := w01 t + w11 t
def bothFlip (t : Int) : Int := w11 t
def xorFlip (t : Int) : Int := w01 t + w10 t

/-- Nonnegativity of all four declared weights. -/
def Admissible (t : Int) : Prop :=
  0 ≤ w00 t ∧ 0 ≤ w01 t ∧ 0 ≤ w10 t ∧ 0 ≤ w11 t

/-- Cross-multiplied factorization of the both-flip cell:
`w11/16 = (marginalX/16) * (marginalY/16)` with denominators cleared.
Exact Int form; no division occurs. -/
def Factorizes (t : Int) : Prop :=
  16 * w11 t = marginalXFlip t * marginalYFlip t

/-- Scaled covariance numerator: `16 * w11 - marginalX * marginalY`.
Dividing by 256 gives `P(both) - P(X) * P(Y)` in the declared family;
the division is stated in prose only and never computed here. -/
def covarianceNumerator (t : Int) : Int :=
  16 * w11 t - marginalXFlip t * marginalYFlip t

theorem total_eq (t : Int) : totalWeight t = 16 := by
  unfold totalWeight w00 w01 w10 w11
  omega

theorem marginalX_eq (t : Int) : marginalXFlip t = 4 := by
  unfold marginalXFlip w10 w11
  omega

theorem marginalY_eq (t : Int) : marginalYFlip t = 4 := by
  unfold marginalYFlip w01 w11
  omega

/-- Marginals do not move with `t`: a marginal-only report cannot see
the correlation shift. -/
theorem marginals_constant (t : Int) :
    marginalXFlip t = marginalXFlip 0 ∧ marginalYFlip t = marginalYFlip 0 := by
  rw [marginalX_eq, marginalY_eq, marginalX_eq, marginalY_eq]
  exact ⟨rfl, rfl⟩

theorem xorFlip_eq (t : Int) : xorFlip t = 6 - 2 * t := by
  unfold xorFlip w01 w10
  omega

/-- Exact excess of the both-flip weight over its `t = 0` value. -/
theorem bothFlip_excess (t : Int) : bothFlip t - 1 = t := by
  unfold bothFlip w11
  omega

theorem covarianceNumerator_eq (t : Int) : covarianceNumerator t = 16 * t := by
  unfold covarianceNumerator
  rw [marginalX_eq, marginalY_eq]
  unfold w11
  omega

/-- Factorization holds exactly at the boundary `t = 0`. Negative
control is built in: every `t ≠ 0` is a non-factorizing case with the
same marginals. -/
theorem factorizes_iff (t : Int) : Factorizes t ↔ t = 0 := by
  unfold Factorizes
  rw [marginalX_eq, marginalY_eq]
  unfold w11
  constructor <;> intro h <;> omega

theorem admissible_iff (t : Int) : Admissible t ↔ -1 ≤ t ∧ t ≤ 3 := by
  unfold Admissible w00 w01 w10 w11
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Boundary check, independent case `t = 0`: weights are
(9, 3, 3, 1) sixteenths and the both-flip cell factorizes. -/
theorem independent_case :
    w00 0 = 9 ∧ w01 0 = 3 ∧ w10 0 = 3 ∧ w11 0 = 1 ∧ Factorizes 0 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  rw [factorizes_iff]

/-- Correlated case `t = 2`: same marginals (4, 4), both-flip weight
3/16 in place of 1/16, xor-flip weight 2/16 in place of 6/16, and
factorization fails. -/
theorem correlated_case :
    Admissible 2 ∧ marginalXFlip 2 = 4 ∧ marginalYFlip 2 = 4 ∧
    bothFlip 2 = 3 ∧ xorFlip 2 = 2 ∧ ¬ Factorizes 2 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [admissible_iff]; exact ⟨by omega, by omega⟩
  · rw [factorizes_iff]; omega

/-- Negative control, anticorrelated endpoint `t = -1`: admissible,
both-flip weight 0, xor-flip weight 8/16, factorization fails. Sign of
`t` matters; non-factorization is not tied to one sign. -/
theorem anticorrelated_case :
    Admissible (-1) ∧ bothFlip (-1) = 0 ∧ xorFlip (-1) = 8 ∧
    ¬ Factorizes (-1) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · rw [admissible_iff]; exact ⟨by omega, by omega⟩
  · rw [factorizes_iff]; omega

/-- Outside the admissible band a declared weight goes negative:
`t = 4` and `t = -2` are refused by `Admissible`. -/
theorem inadmissible_outside :
    ¬ Admissible 4 ∧ ¬ Admissible (-2) := by
  constructor <;> rw [admissible_iff] <;> omega

/-- Positive correlation shift: the independent-case both-flip weight
1 undercounts the declared both-flip weight. Exact gap is `t`
sixteenths, by `bothFlip_excess`. -/
theorem undercount_of_pos {t : Int} (ht : 0 < t) : 1 < bothFlip t := by
  have h := bothFlip_excess t
  omega

theorem no_undercount_of_nonpos {t : Int} (ht : t ≤ 0) : bothFlip t ≤ 1 := by
  have h := bothFlip_excess t
  omega

/-- Declared budget form: a bound `t ≤ T` on the correlation shift
bounds the both-flip weight by `1 + T` sixteenths. This is a statement
about the declared family only; no device rate enters `T`. -/
theorem bothFlip_le_of_le {t T : Int} (h : t ≤ T) : bothFlip t ≤ 1 + T := by
  have hex := bothFlip_excess t
  omega

/-! ## 4. Marginal report collision, joint refinement

Same obstruction shape as §2, second instance: the marginal pair
collides between `t = 0` and `t = 2` while the both-flip weight
differs, so no decoder factoring through the marginal pair recovers
the both-flip weight. Adjoining the joint weight tuple does. -/

def marginalReport (t : Int) : Int × Int :=
  (marginalXFlip t, marginalYFlip t)

def jointWeights (t : Int) : Int × Int × Int × Int :=
  (w00 t, w01 t, w10 t, w11 t)

theorem marginal_collision : marginalReport 0 = marginalReport 2 := rfl

theorem bothFlip_separates : bothFlip 0 ≠ bothFlip 2 := by decide

theorem no_marginal_decoder (dec : Int × Int → Int) :
    ¬ ∀ t, dec (marginalReport t) = bothFlip t :=
  no_decoder_of_collision (a := (0 : Int)) (b := (2 : Int))
    marginal_collision bothFlip_separates dec

def jointWeightsDecoder (r : Int × Int × Int × Int) : Int := r.2.2.2

theorem joint_weights_decoder_recovers :
    ∀ t, jointWeightsDecoder (jointWeights t) = bothFlip t := by
  intro t
  rfl

end QcH103
