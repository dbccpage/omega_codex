## 1. Existing result reused

**A clock measurement and an interference measurement answer different questions.** To tell two calibrated histories apart using the clock alone, test whether the returned clock is in the state predicted for the shorter history. To measure interference, leave the clock unread, recombine the paths, and count the two output ports while changing a reference phase. For a pure clock, the same overlap determines both predictions. For a mixed clock, loss of fringe contrast need not leave any path information accessible in the clock.

The repository already supplies the transport part of this result. The proposed addition is the map from that transport to a prepared clock and two specified measurements.

| Source | Result reused | Evidence · Role |
|---|---|---|
| `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/PathAction.lean` — `pathPhase_eq_pow_action`, `phase_of_action_mod`, `phase_forgets_action` | A supplied generator turns an additive count into a product of phases. The phase need not retain the count. | CHECKED against supplied source · STRUCTURAL RESULT |
| Same SHA, `lean4/WitnessedDifference/QuadraticPathSum.lean` — `gauss`, `gi_turn`, `iph`, `iph_add`; `lean4/WitnessedDifference/QuadraticPathHolonomy.lean` — `walkPhase`, `relative_phase_eq_loop_tally` | Gaussian integer pairs support exact quarter-turns. On two common-ended walks, the phase of the second is the loop multiplier times the phase of the first, with the loop taken as second followed by formal reverse of first. | CHECKED · STRUCTURAL RESULT |
| Same SHA, `lean4/BornObserver/DiagonalRetraction.lean` — `ones_id_same_population`, `adH_ones_population`, `adH_id_population`, `hadamard_dynamics_not_descend` | Equal input diagonals can give different output diagonals after recombination. Below, the identical- and orthogonal-record controls realize exactly the module’s two matrices, up to normalization. The module does not assign Born probabilities. | CHECKED · STRUCTURAL RESULT |
| Same SHA, `lean4/SideRecordMinimum.lean` — `side_bits_iff`, `tableDecoder` | Once classical records exist, this prices exact profile recovery on a finite list, among deterministic fixed-width side encoders with a shared unpriced table. It does not assign an inner product to the records. | CHECKED · STRUCTURAL RESULT |

G01 supplies the scoped duration and signal calculation. G07’s review of `40baab7b09c37182eba90b447afddadae48c2daa:lean4/Reasoning/WalkHolonomy.lean`, especially `reunion_tallies`, distinguishes the \(40,2\) integer fixture from physical calibration. These are supplied review texts, not fresh inspections of that revision. The physical overlap law is established work: see [Zych, Costa, Pikovski and Brukner, *Quantum interferometric visibility as a witness of general relativistic proper time*](https://arxiv.org/abs/1105.4531). The proposed contribution is an Omega interface and its controls, not a new visibility law.

## 2. Precise missing connection

`walkPhase` returns one carrier element. A readable two-level clock needs a **relative phase between populated energy levels**, a reference against which to measure it, and a law assigning outcome probabilities. Putting a nontrivial walk phase on the only occupied level changes no clock-only outcome. It can still shift a path fringe.

The proposed connection uses `walkPhase` as the excited-level entry of a diagonal unitary, not as the clock reading or the visibility. It takes the inner product *after* evolving the chosen state. The decoder receives measurement outcomes, not the walk identifier.

**Which durations enter.** The following uses G01’s stationary spacetime and light path as **ASSUMED · PHYSICAL BENCHMARK** terms, not as a foundation for occurring. Write \(\tau_i(t)=N_it+\beta_i\), \(i=P,M\). The woman dwells on the planet; the man stays aboard Ship 1.

| Case | Planet dwell | Corresponding stationary ship duration | Full reunion readings, planet traveller; ship man |
|---|---:|---:|---|
| V, \(R=N_M/N_P=175{,}320\) | \(2\) h | \(40\) Julian years \(=350{,}640\) h | \(2\,\mathrm h+T_P;\quad350{,}640\,\mathrm h+T_M\) |
| H, \(R=20\) | \(2\) h | \(40\) h | \(2\,\mathrm h+T_P;\quad40\,\mathrm h+T_M\) |

For reception on \([t_a,t_b]\) and steady propagation delay \(\mathcal T\), the ship emission interval is \([\tau_M(t_a-\mathcal T),\tau_M(t_b-\mathcal T)]\). Its length uses \(R\); its placement uses the offset \(\beta_M-R\beta_P-N_M\mathcal T\). It is not the interval of an interferometer by virtue of appearing on camera.

The finite clock example below uses **H’s dwell durations** in an ideal coherent analogue: internal evolution is active only in the two dwell windows, with travel and control phases separately accounted for. For an always-running clock at reunion, the difference to insert is \(38\,\mathrm h+T_M-T_P\) in H, or \(350{,}638\,\mathrm h+T_M-T_P\) in V. Two transported people are not the arms of a prepared coherent system.

## 3. Exact statement and inputs, with explicit `Terms`

| Terms | Status and contribution |
|---|---|
| Duration calibration | **CHOSEN:** active intervals, proper-time unit, and in the finite model a scale \(q=2\,\mathrm h\) per tally unit. **FORCED_FROM(scale, selected walk weights):** active durations \(q\) and \(20q\). Calibration on other histories is **OWED**. A formal reverse subtracts a tally; it is not backward aging. |
| Clock and energy scale | **CHOSEN:** clock space \(\mathbb C^2\), orthonormal levels \(|g\rangle,|e\rangle\), \(\hbar>0\), constant \(H=\Delta E\,|e\rangle\langle e|\), \(\Delta E>0\). The energy zero is a separate choice from the gap that controls ticking. |
| Preparation and records | **CHOSEN:** balanced coherent paths, initial clock density matrix \(\rho\) independent of path, no other uncontrolled marker or loss. For the four controls, \(\rho=|s\rangle\langle s|\), with \(|s\rangle=(|g\rangle+|e\rangle)/\sqrt2\) or \(|s\rangle=|e\rangle\). The evolved clock itself is the record. |
| Offsets, phases, boundary terms | **CHOSEN:** independent path reference \(\phi\), including calibrated propagation and pulse contributions. Clock origins do not set \(\phi\). An added common endpoint difference \(b(v)-b(u)\) cancels in the difference of common-ended tallies; it supplies neither a gap nor a rate law. Adding \(E_0I\) to \(H\) shifts the clock contribution to fringe phase by \(-E_0\Delta\tau/\hbar\), not its visibility. |
| Measurement and weighting | **CHOSEN:** the projectors below, Born weighting, and separate preparations for the different settings. **FORCED_FROM(state, evolution, projectors, Born weighting):** the outcome distributions. Exact probabilities in the calculations are not measured frequencies. |
| Classical delivery | **CHOSEN** if a port result is sent: retain port sign and trial setting; use a shared setting schedule and codebook \(+\mapsto0,-\mapsto1\), with an in-order inverse decoder. A throughput bound \(\mathcal B\) is in usable bits per receiving-clock second, e.g. planet proper seconds. A task requiring \(L\) transmitted bits needs \(T\ge L/\mathcal B\) on those terms, counting informative timing, endings, silence and other side channels or fixing them independently. Source age sets neither \(L\) nor \(\mathcal B\). |
| Phenomenal identification | **OWED:** a link from a present exercise of distinguishing to its particular manner. No such link is in the state, Hamiltonian, or decoder. |

**Readout theorem — PROVED on paper · STRUCTURAL RESULT; application conditional · PHYSICAL BENCHMARK.** Let \(\Delta\tau=\tau_2-\tau_1\), with both \(\tau_j\) active proper durations. Put
\[
 U_j=U(\tau_j)=e^{-iH\tau_j/\hbar}
   =|g\rangle\langle g|+e^{-i\Delta E\tau_j/\hbar}|e\rangle\langle e|,
 \qquad
 \gamma=\operatorname{Tr}(\rho U_1^\dagger U_2).
\]
Apply \(U_j\) conditional on path \(j\), put \(e^{i\phi}\) on path 2, and measure the path in \(|\pm\rangle=(|1\rangle\pm|2\rangle)/\sqrt2\). Then
\[
 P_\pm(\phi)=\tfrac12[1\pm\operatorname{Re}(e^{i\phi}\gamma)],
 \qquad V=\frac{P_{+,\max}-P_{+,\min}}{P_{+,\max}+P_{+,\min}}=|\gamma|
\]
for a scan of \(\phi\). For pure input put \(|r_j\rangle=U_j|s\rangle\). The clock-only measurement
\[
 M_1=|r_1\rangle\langle r_1|,\qquad M_\perp=I-M_1
\]
returns “matches history 1” with probabilities **\(1\) on history 1 and \(V^2\) on history 2**. This compares alternative preparations without handing the decoder a path tag. In a coherent run it is not evidence that one particular arm was taken.

## 4. Proof or counterexample

For pure input the joint state just before path readout is
\[
 |\Psi\rangle=(|1\rangle|r_1\rangle+e^{i\phi}|2\rangle|r_2\rangle)/\sqrt2 .
\]
Projection onto a port leaves the unnormalized clock vector \((|r_1\rangle\pm e^{i\phi}|r_2\rangle)/2\). Its squared norm gives \(P_\pm\) with \(\gamma=\langle r_1|r_2\rangle\). Linearity in \(\rho\) gives the trace expression. Scanning the reference phase gives extrema \((1\pm|\gamma|)/2\); projecting the clock onto \(r_1\) gives the stated clock test. For balanced energy preparation,
\[
 \gamma=\frac{1+e^{-i\Delta E\Delta\tau/\hbar}}2,\qquad
 \boxed{V=\left|\cos\!\left(\frac{\Delta E\Delta\tau}{2\hbar}\right)\right|}.
\]

Thus orthogonal pure clock states can be distinguished in one trial; intermediate overlap gives statistical discrimination; states on the same ray give identical clock-only distributions for every measurement. More precisely, with equal priors, among all two-outcome clock measurements the best correct-label probability is \((1+\sqrt{1-V^2})/2\). Indeed, for \(\sigma_j=|r_j\rangle\langle r_j|\) and effect \(0\le F\le I\) reporting label 1, success is \([1+\operatorname{Tr}F(\sigma_1-\sigma_2)]/2\). On the span of two linearly independent states the difference has trace zero and determinant \(-(1-V^2)\); project onto its positive eigenspace. For coincident rays the difference vanishes.

### Worked example: the same two durations, four controls

Take the H pair \((\tau_1,\tau_2)=(q,20q)\). Choose a gap by \(\Delta E q/\hbar=k\pi/2\). The excited-level phase per tick is \(z_k=(-i)^k\); on an integer walk of tally \(n\) its phase is `iph` with generator \(z_k\), turn length four and exponent \(n\). Four is a turn length, not necessarily the least one. By `relative_phase_eq_loop_tally`, the multiplier is \(p=z_k^{20-1}\). For balanced input \(\gamma=(1+p)/2\); for excited input \(\gamma=p\).

**Exact paper receipt — CHECKED arithmetic · STRUCTURAL RESULT.** The last column is for the clock projector \(M_1\), not a path port.

| Control | \(k\) | \(p\) | \(\gamma\) | \(P_+(0)\) | \(P_+(\pi/2)\) | \(V\) | \(\Pr(M_1\mid 2)\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Identical clock records, balanced input | 4 | \(1\) | \(1\) | \(1\) | \(1/2\) | \(1\) | \(1\) |
| Orthogonal clock records, balanced input | 2 | \(-1\) | \(0\) | \(1/2\) | \(1/2\) | \(0\) | \(0\) |
| Intermediate overlap, balanced input | 1 | \(i\) | \((1+i)/2\) | \(3/4\) | \(1/4\) | \(1/\sqrt2\) | \(1/2\) |
| Energy eigenstate \(|e\rangle\) | 1 | \(i\) | \(i\) | \(1/2\) | \(0\) | \(1\) | \(1\) |

For instance, \((-i)^{19}=i\). In the intermediate row the clock accepts history 1 on all trials prepared on arm 1, but also on half the trials prepared on arm 2. In the eigenstate row the *same* phase \(i\) shifts the fringe without recording the arm in the clock. Thus a non-unit phase is insufficient for a readable clock **even on the two-route codebook**.

There are two useful checks on what is retained:

* At \(\phi=0\), twice the reduced path density is `onesG` in the identical row and `idG` in the orthogonal row. The repository’s integer Hadamard gives diagonals \((4,0)\) and \((2,2)\); dividing by four accounts for both density and beam-splitter normalization and gives the stated ports.
* Reporting \(P_+(0)\) alone merges the orthogonal and eigenstate rows. Reporting both calibrated quadratures permits the decoder
  \[
  V^2=(2P_+(0)-1)^2+(1-2P_+(\pi/2))^2.
  \]
  This recovers squared visibility from **two probability values**, not from two single-trial bits. The failure of the first report is relative to that report; copying a tally is likewise not copying a full record.

**Strongest specific objection — REFUTED · PHYSICAL BENCHMARK:** zero visibility need not mean that a reader can learn the arm from the accessible clock. Keep the half-turn of the orthogonal row but prepare \(\rho=I/2\). Then \(\gamma=(1-1)/2=0\), yet \(U_1\rho U_1^\dagger=U_2\rho U_2^\dagger=I/2\). Every clock-only measurement has identical statistics on the two histories. The purity and access terms do real work. A classical bit count answers neither readout question.

## 5. Actual verification evidence

Below is proposed Lean 4.33 code using a pinned core-only repository import, with no Mathlib import. The candidate checks compute the two ports from **sums of evolved amplitudes**, separately from computing the overlap. No preassigned visibility, target answer or route label is supplied to a port calculation.

```lean
import WitnessedDifference.QuadraticPathHolonomy

namespace T04Clock

open OmegaCodex.Reasoning
open WitnessedDifference.QuadraticPathSum (gauss iph)
open WitnessedDifference.QuadraticPathHolonomy (walkPhase relative_phase_eq_loop_tally)

abbrev GI := Int × Int
abbrev Vec := GI × GI

-- One tally unit is two active hours on these selected arms.
def G : WalkHolonomy.Graph 2 2 where
  src := fun _ => 0
  tgt := fun _ => 1
  w := fun e => if e.val = 0 then 1 else 20

def arm (e : Fin 2) : WalkHolonomy.Walk G 0 1 :=
  WalkHolonomy.Walk.fwd (G := G) e (WalkHolonomy.Walk.nil 1)

def tickPhase (k : Nat) : GI := gauss.pow (0, -1) k

def armPhase (k : Nat) (e : Fin 2) : GI :=
  walkPhase gauss.toPhaseCarrier (tickPhase k) 4 G (arm e)

theorem turns :
    gauss.pow (tickPhase 4) 4 = gauss.one ∧
    gauss.pow (tickPhase 2) 4 = gauss.one ∧
    gauss.pow (tickPhase 1) 4 = gauss.one := by decide

theorem transport (k : Nat) (ht : gauss.pow (tickPhase k) 4 = gauss.one) :
    armPhase k 1 =
      gauss.mul (iph gauss.toPhaseCarrier (tickPhase k) 4 19) (armPhase k 0) := by
  have h := relative_phase_eq_loop_tally gauss.toPhaseCarrier (tickPhase k) 4
    (by decide) ht G (arm 1) (arm 0)
  have hd : WalkHolonomy.Walk.tally
      (WalkHolonomy.Walk.append (arm 1) (WalkHolonomy.Walk.reverse (arm 0))) = 19 := by
    rw [WalkHolonomy.Walk.tally_append, WalkHolonomy.Walk.tally_reverse] <;> decide
  rw [hd] at h
  exact h

structure Terms where
  quarterTurns : Nat
  excitedOnly : Bool

-- Unnormalized vectors: their squared norms N are kept in the receipt.
def state (t : Terms) (e : Fin 2) : Vec :=
  (if t.excitedOnly then (0, 0) else (1, 0), armPhase t.quarterTurns e)

def starGI (a : GI) : GI := (a.1, -a.2)
def absSq (a : GI) : Int := a.1 * a.1 + a.2 * a.2

def dotGI (a b : Vec) : GI :=
  gauss.add (gauss.mul (starGI a.1) b.1) (gauss.mul (starGI a.2) b.2)

-- Direct port numerator for phase u; use -u for the minus port.
def port (a b : Vec) (u : GI) : Int :=
  absSq (gauss.add a.1 (gauss.mul u b.1)) +
  absSq (gauss.add a.2 (gauss.mul u b.2))

-- N, N Re γ, N Im γ, N² V², then four port numerators over 4N.
def row (t : Terms) : List Int :=
  let a := state t 0
  let b := state t 1
  let s := dotGI a b
  [(dotGI a a).1, s.1, s.2, absSq s,
   port a b (1, 0), port a b (-1, 0), port a b (0, 1), port a b (0, -1)]

theorem four_controls :
    row ⟨4, false⟩ = [2, 2, 0, 4, 8, 0, 4, 4] ∧
    row ⟨2, false⟩ = [2, 0, 0, 0, 4, 4, 4, 4] ∧
    row ⟨1, false⟩ = [2, 1, 1, 2, 6, 2, 2, 6] ∧
    row ⟨1, true⟩  = [1, 0, 1, 1, 2, 2, 0, 4] := by decide

#print axioms transport
#print axioms four_controls

end T04Clock
```

**Receipt boundary.** CHECKED: the supplied `AGENTS.md`, the cited module excerpts, and the displayed paper arithmetic. PROVED on paper: the conditional measurement identities. The listing targets the finite transport and four rows, not the continuous matrix exponential or a physical apparatus. `CONTRIBUTING.md`, other applicable files outside the supplied text, and the live checkout: **NOT_INSPECTED**. Lean/kernel, Rust, shell commands, dependency prints and branch tests: **NOT RUN**. There is no new build output, checker hash or kernel dependency receipt. Repository integration: **NOT_IMPLEMENTED in this call**. No edits, pilot, delegation or repair calls. Spend, elapsed time and runtime configuration: unavailable.

## 6. Remaining interpretive obligation

Jeremy’s target is naming **as the occurring distinguishing, including how it is present**, not labeling a supplied world. His example of sitting and being Jeremy is a **FIRST-PERSON ANCHOR · CHECKED as attributed**, not evidence for the Born weighting. His objection to AGI/ASI as undefined absolutes concerns the notions themselves; it is his position, not a theorem here. The “two ledgers” formulation was an assistant proposal; historical Track P was unattributed. Commentary attributed to Claude Fable 5.2 is not a repository receipt.

* **Main route P — ASSUMED · PHENOMENAL STARTING TERM.** In actually reading a port indication, take *this distinguishing, thus* as the starting term. A handle can refer back to that exercise; renaming it does not create another occurrence. Reading “the clock took arm 2” can occur without its assertion being accurate. One unit here means an undecomposed exercise in the stated model, not a numerical amount of presence.
* **Serious alternative U — CONJECTURE · BRIDGE CLAIM.** Give occurring distinction priority **in the order of specification**, not priority in physical time. Specify a change of operation first: retain the clock test but replace the phase reference, or retain the inscription but change the act from reading to recalling. The physical rule constrains the first replacement quantitatively. For U to improve on P here, a rule of replacement would also have to constrain an independently identifiable respect of the second exercise’s manner. That connection is **NOT_PROVED**.
* **Route D** would identify such a manner from terms not already given experiential meaning. A wholly unconstrained phenomenal predicate is **NOT_DERIVABLE_UNDER_STATED_TERMS** from these port statistics: changing its interpretation leaves every row intact. That formal observation is not evidence of actual philosophical zombies.

A presented absence, absence of a specified click in a monitored window, a missing receipt, and a proposed absence of experience are four different claims. Neither clock continuity nor joint-state coherence settles participation, particular character, or felt unity. Even gluing existence, unique reconstruction, connectedness and indecomposability require different structural terms.

**Stopping verdict:** the finite-model completion criterion is met on paper. The verification gate remains open; do not use the listing as a checked dependency. **One bounded next action:** at a separately authorized verification gate, check this single leaf against the pinned import and contribution rules, preserving its exact text and hash, toolchain, build output, dependency printouts and relevant test status. No change to Neon’s work is needed.

### Executive handoff

Jeremy, the useful measurement is a test against the clock state expected after the shorter history. With an orthogonal returned state it distinguishes the two histories in one trial. With intermediate overlap it gives evidence across trials. An energy eigenstate gives no clock-only evidence at all, even when its phase shifts the interference fringe.

The four controls use the same two active durations, two and forty hours. What changes is the energy gap or the preparation. Omega supplies the walk phases; the proposed adapter uses them to evolve the occupied levels and computes both ports from the resulting amplitudes. That is the connection worth checking. A flat fringe by itself is not a readable record: a mixed clock can give that fringe while being in the same state on both arms.

The paper calculation is complete; the Lean listing has not been run. Reading an outcome now is also distinct from participating in an earlier passage. Nothing in the clock test yet identifies the particular manner of that reading.