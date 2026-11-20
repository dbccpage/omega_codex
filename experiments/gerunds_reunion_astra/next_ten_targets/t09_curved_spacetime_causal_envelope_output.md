## 1. Existing result reused

**Conclusion.** In one specified Case V schedule, both stations finish choosing their settings too late for either choice to influence the remote outcome by a causal signal. The smaller certified margin is **more than 573 femtoseconds on the lower clock**. Advance only the planet choice by 3 picoseconds, and a signal from that choice *can* reach the ship outcome. Both statements concern the specified Schwarzschild model, not a performed experiment.

| Source | Reuse and limit | Evidence; role |
|---|---|---|
| `c2459e8700cea40e0d9287dcf48fd0f267dbc50c:lean4/WitnessedDifference/ClockComparison.lean`, `EventMatch.equalized_iff`, `origin_shift_of_readouts` | Corrections equalize a declared pair of readings; changing an origin changes the correction. Neither the match nor its offset supplies a lapse or a light route. | CHECKED on supplied text; STRUCTURAL RESULT |
| Same SHA, `lean4/Reasoning/WalkHolonomy.lean`, `Walk.tally_reverse`, `reunion_scream` | A formal reverse negates a tally; the fixture difference is 38 common units. Neither is a physical clock calibration or backward aging. | CHECKED on supplied text; STRUCTURAL RESULT |
| Supplied `experiments/gerunds_reunion_astra/G01_output.md` §2, §4 and `G05_output.md` §3–5 | Reuse the static clock map, radial null integral, preassigned slot, and local binary deadline latch. G05 supplies a flat-space example and states the curved-space obligation. | CHECKED on supplied documents; PHYSICAL BENCHMARK |
| Supplied `experiments/gerunds_reunion_astra/FINAL_TEAM_REPORT.md` §2.2, F-08 | Supplies the symmetric efficiency law used below. No separate target 8 packet was supplied; any additional terms in it are `NOT_INSPECTED`. | CHECKED as a reported model; PHYSICAL BENCHMARK |

The G01/G05 documents identify their repository baseline as `40baab7b09c37182eba90b447afddadae48c2daa`; that is not a content hash for the local documents. The **new** result is the joint timing and loss calculation for the slot below, including a control with a timelike pair. No new clock algebra is needed.

## 2. Precise missing connection

A rate ratio converts a local duration. It does not locate either end of that duration relative to a remote setting or latch. The missing connection is a comparison between **two lengths in the same clock units**:

1. the largest time difference between any events in the two calibrated windows being compared;
2. the least signal travel time between their allowed positions.

For intervals \(I=[a,b]\), \(J=[d,e]\) in one calibrated time coordinate, the first length is
\[
D(I,J)=\max(b-d,e-a).
\]
For widths \(w_1,w_2\) this is \(\max(w_1,w_2)\) at a common start, but \((w_1+w_2)/2\) at a common centre. Neither shortcut applies to a choice followed by a differently scheduled remote gate. Below, strict inequality \(D<\text{least travel time}\) excludes causal contact in **both** time directions. Failure of that sufficient test alone would not exhibit contact; the control supplies a causal route.

## 3. Exact statement and inputs (with explicit `Terms`)

**Statement — PROVED on the following terms; PHYSICAL BENCHMARK.** In the passing slot, every \(C_P,O_M\) pair and every \(C_M,O_P\) pair is spacelike separated, including a no-click registration at its deadline. In the early-choice control, every allowed \(C_P\) lies in the timelike past of every allowed \(O_M\). With the stated loss law and \(\eta=9/10\), the passing slot has expected all-attempt CHSH score greater than 2. This last statement is about the four setting-conditioned distributions, not a statistic measured in one slot.

| Terms | Status and contribution | Evidence; role |
|---|---|---|
| Schwarzschild exterior, static stations \(P,M\) on one radial ray, SI units | CHOSEN: supplies the physical calibration for this calculation only. \(P\) is lower. No orbital motion. | ASSUMED; PHYSICAL BENCHMARK |
| \(R=175320,\ L=10\,\mathrm m,\ N_M=10^{-3},\ N_P=N_M/R\) | CHOSEN: rate ratio, proper radial gap, and one absolute lapse. FORCED_FROM(these terms, metric): the radii, mass parameter and null budget below. | ASSUMED inputs; PHYSICAL BENCHMARK |
| Station reference clocks, offset tolerances, setting and latch windows, spatial bounds | CHOSEN: distinguish an origin correction, a rate scale, a slot timing origin, and a finite device region. The reference clock tags the device; a displaced detector need not have the reference clock’s lapse. | ASSUMED; PHYSICAL BENCHMARK |
| One keyed pair attempt, source at radial optical midpoint, fresh local settings, ideal singlet readout with the G05 axes | CHOSEN: defines one scheduled trial and its ideal probability table. The slot key fixes neither setting. | ASSUMED; PHYSICAL BENCHMARK |
| Independent in-gate erasures, \(+1\) local default | CHOSEN weighting law on all scheduled attempts. It is not obtained from a null delay. No additional phase or action boundary term enters the timing test. | ASSUMED; PHYSICAL BENCHMARK |
| Actual device containment, clock comparison and loss calibration | OWED: needed to apply the calculation to apparatus. A timestamp or a declared efficiency is not this receipt. | NOT_PROVED; PHYSICAL BENCHMARK |
| Identification with the manner of an occurring distinction | OWED: no clock, latch or probability term supplies it. | NOT_PROVED; BRIDGE CLAIM |

**Geometry.** Write \(N(r)=\sqrt{1-r_s/r}\), \(d\ell=dr/N\) on a static slice, and \(f(n)=(1-n^2)^{-2}\). Specify the geometry exactly by
\[
r_s=\frac{L}{2\int_{N_P}^{N_M} f(n)\,dn},\qquad
r_j=\frac{r_s}{1-N_j^2}.
\]
Indeed \(d\ell=2r_s f(N)\,dN\), so the proper gap is exactly 10 m, not a rounded coordinate gap. Allow events in the closed strips \([\ell_P,\ell_P+1\,\mu\mathrm m]\) and \([\ell_M-1\,\mu\mathrm m,\ell_M]\). Angular uncertainty is zero in this radial protocol.

**Clock and slot specification.** Choose \(t_\star\) inside separated dwell and write \(u=N_P(t-t_\star)\). One second of \(u\) is one proper second on the static lower reference clock. The reference readings are \(\tau_j=\beta_j+k_j u\), with \(k_P=1,\ k_M=R\). Use nominal origins \(\hat\beta_P=3600\,\mathrm s,\ \hat\beta_M=R(3600\,\mathrm s)+7\,\mathrm s\). Program each edge \(v\) below as the local reading \(\hat\beta_j+k_jv\); the table is in **femtoseconds of \(u\)**, not femtoseconds on both clocks.

| Wing | Nominal choice | Nominal outcome gate through latch | Origin error \(\lvert\beta_j-\hat\beta_j\rvert/k_j\) | Other edge error in \(u\) | Outer choice; outer outcome |
|---|---:|---:|---:|---:|---|
| \(P\) | [200, 400] | [900, 1500] | ≤20 | ≤30 | [150, 450]; [850, 1550] |
| \(M\) | [300, 500] | [950, 1600] | ≤30 | ≤40 | [230, 570]; [880, 1670] |

The choice window starts at the earliest physical availability of the bit, not the time its log is written. The outcome window covers the gate through irreversible sign registration. The other edge error includes local triggering, clock transfer to the active element, switching and latch timing. These are outer bounds without cancellation between errors. A single scheduled emission at \(u=0\) sends radial systems toward both stations. Use the sole valid click’s sign; for no click, double click or ambiguous readout use \(+1\) by the local deadline. Do not discard a slot for a failed emission, late report or missing click.

## 4. Proof or counterexample

### The light budget, with an exact bound

For any future causal curve in the exterior, the metric gives \(c\,dt\ge |dr|/N^2\); angular motion cannot shorten the radial bound. Integrating, the least coordinate travel time from one reference station to the other, among causal paths with those spatial endpoints, is attained by the monotone radial null ray:
\[
\mathcal T_{PM}
=\frac1c\left[r_M-r_P+r_s\ln\frac{r_M-r_s}{r_P-r_s}\right].
\]
Consequently the reference-to-reference budget in lower-clock seconds is
\[
B=N_P\mathcal T_{PM}
=\frac{L}{c}\frac{N_P\int_{N_P}^{N_M} f(n)\,dn/n}
                         {\int_{N_P}^{N_M} f(n)\,dn}.
\]
Put \(F=1001/1000\). On the entire integration interval \(1\le f<F\). Hence \(B_0/F<B<FB_0\), where
\[
B_0=\frac{L\ln R}{c(R-1)}.
\]
This derives G01’s near-horizon extension: at fixed \(L,R\), when **both** lapses are small, \(B_0\) is the leading budget, about **2.30 ps** here. The mass cancels at leading order, not from the exact geometry. The pass decision does not use that rounded value.

For an exact enclosure, \(2^{17}<R<2^{18}\), and \(2/3<\ln 2<3/4\) by the midpoint and trapezoid bounds for \(\int_1^2 dx/x\). Thus \(34/3<\ln R<27/2\). Substitution with \(c=299792458\,\mathrm{m/s}\) gives **\(2100<B/\mathrm{fs}<2600\)**; the integer comparisons are given in §5. Moving the two endpoints into their strips removes at most \(2\,\mu\mathrm m/c<7\,\mathrm{fs}\) in \(u\), since \(N_P/N\le1\) there. Every allowed cross-wing light time therefore lies strictly between **2093 and 2600 fs**.

The source is placed halfway in *null travel time*, not halfway in proper distance. Flight from it to either reference station takes \(B/2\) in \(u\). The inward strip removes less than 4 fs per wing. Thus arrival is between 1046 and 1300 fs, after even the latest gate opening (1020 fs) and before even the earliest deadline (1450 fs). This checks the source schedule separately from cross-wing isolation.

### Worked slot and failing control

| Passing comparison | Largest \(\lvert\Delta u\rvert\), fs | Result |
|---|---:|---|
| \(C_P\) versus \(O_M\) | \(1670-150=1520\) | spacelike; margin \(>573\) fs |
| \(C_M\) versus \(O_P\) | \(1550-230=1320\) | spacelike; margin \(>773\) fs |
| \(C_P\) versus \(C_M\) | 420 | spacelike |
| \(O_P\) versus \(O_M\) | 820 | spacelike |

**Failing control — REFUTED for the claim of cross-wing isolation; PHYSICAL BENCHMARK.** Advance only \(P\)’s choice by 3000 fs on its own clock. Its outer interval becomes \([-2850,-2550]\) fs. Even the earliest \(M\) outcome follows the latest \(P\) choice by \(880-(-2550)=3430\) fs. This exceeds the **upper** light-time bound, 2600 fs. There is time to travel radially at less than \(c\) between the two events. This is a timelike pair, not an inconclusive overlap of error bars; it does not assert that anyone sent a signal.

### Couple the passing slot to the loss law

Take independent per-wing erasure masks, independent of settings and ideal signs, with symmetric survival \(\eta\) **through the stated gates and deadlines**. For the G05 singlet table each ideal single-wing sign has mean zero. Two surviving signs contribute the ideal correlation, one surviving sign contributes zero in expectation, and two defaults contribute product \(+1\). The CHSH coefficients sum to 2. Thus, on all attempts,
\[
S_{\rm latch}=\eta^2\,2\sqrt2+2(1-\eta)^2.
\]
At \(\eta=9/10\), this is \((81\sqrt2+1)/50>2\), since \(2\cdot81^2=13122>99^2=9801\). More generally the strict threshold on these terms is \(\eta>2(\sqrt2-1)\). **PROVED from the specified law; PHYSICAL BENCHMARK.** Spacelike separation does not supply independent erasures, setting independence, or a measured violation. For example, a common source failure can correlate the erasures even if the two measured single-wing efficiencies agree.

**Record contract.** Join by the preassigned run/slot key in the common future. The shared codebook must specify station, setting bit, sign mapping, default flag, gate edges, local timestamp units, origins and calibration version. The decoder recovers the keyed pair and its timing audit, not the earlier acts themselves. A missing packet is not a \(+1\) latch; if the necessary row cannot be recovered, the analysis is incomplete. For a transfer requiring \(m\) bits under this codebook, count usable bandwidth per receiving proper second, \(\int\mathcal B\,d\tau_{\rm rec}\ge m\), including information-bearing arrival times, end markers and other side channels or disabling them.

This slot does not change the reunion accounting. V is 40 Julian years versus 2 planet-hours; H is 40 hours versus 2 planet-hours, \(R=20\), not a second slot tested here. The round-trip readings are \(R(2\,\mathrm h)+T_M\) and \(2\,\mathrm h+T_P\), with separate travel contributions. A steady ship-to-planet video received over \([t_1,t_2]\) represents the ship interval \([\tau_M(t_1-\mathcal T_{PM}),\tau_M(t_2-\mathcal T_{PM})]\). Its duration does not set a receiving-time floor for a specified file.

## 5. Actual verification evidence

**Paper receipt.** The metric inequality, integral enclosure, four endpoint comparisons, timelike control and loss inequality above are paper derivations. The following Lean 4.33 core-only text expresses their *integer arithmetic portion*. It does not discretize the physical events: the continuous-window assertion follows on paper from the endpoint bound. It does not formalize the metric or logarithm.

```lean
import Lean

namespace CurvedSlot

def rate : Nat := 175320
def light : Nat := 299792458
def den : Nat := light * (rate - 1)

theorem opticalArithmetic :
    2^17 < rate ∧ rate < 2^18 ∧
    1000 * (10^6)^2 < 1001 * (10^6 - 1)^2 ∧
    2100 * den * 3 * 1001 < 10^16 * 34 * 1000 ∧
    10^16 * 27 * 1001 < 2600 * den * 2 * 1000 ∧
    2 * 10^9 < 7 * light := by decide

structure Window where
  lo : Int
  hi : Int

def outer (a b origin edge : Int) : Window :=
  ⟨a - origin - edge, b + origin + edge⟩

def cp (shift : Int) := outer (200 + shift) (400 + shift) 20 30
def cm := outer 300 500 30 40
def op := outer 900 1500 20 30
def om := outer 950 1600 30 40

def cap (a b : Window) : Int := max (a.hi - b.lo) (b.hi - a.lo)

theorem endpointArithmetic :
    cap (cp 0) om = 1520 ∧ cap cm op = 1320 ∧
    cap (cp 0) cm = 420 ∧ cap op om = 820 ∧
    om.lo - (cp (-3000)).hi = 3430 := by decide

-- For survival k/n, 0 ≤ k ≤ n, n > 0, square the nonnegative
-- sides of sqrt(2) * k^2 > n^2 - (n-k)^2.
def thresholdSq (k n : Nat) := (n^2 - (n-k)^2)^2
def signalSq (k : Nat) := 2 * (k^2)^2

theorem slotArithmetic :
    cap (cp 0) om < 2093 ∧ cap cm op < 2093 ∧
    thresholdSq 9 10 < signalSq 9 ∧
    2600 < om.lo - (cp (-3000)).hi := by decide

#print axioms opticalArithmetic
#print axioms endpointArithmetic
#print axioms slotArithmetic

end CurvedSlot
```

**Execution receipt:** Lean, Rust, shell commands and dependency prints: **NOT RUN**. No kernel dependency output observed. Supplied `AGENTS.md` and the two repository excerpts: **CHECKED** as text. Full `CONTRIBUTING.md`, checkout and local N3 branch: **NOT_INSPECTED**. Historical builds in the team report are not builds of this text. Repository implementation: **NOT_IMPLEMENTED**. No edits, pilot, delegated calls or external tool runs. Spend, elapsed time and runtime configuration: unavailable.

## 6. Remaining interpretive obligation

**Strongest specific objection.** The passing margin belongs to the *earliest accessible setting and latest physical latch*, not to two neat log entries. A lower-wing setting exposed on an upstream line 3 ps before its logged window realizes the failing control even if the log and all CHSH cells are unchanged. Achieving the stipulated in-gate efficiency under the same timing and hover terms is also unestablished. Enlarging the hole is not a timing remedy at fixed near-horizon \(L,R\). Orbiting devices would need moving worldlines, their own proper-time maps and null intersections with moving regions; the static pass does not transfer.

Jeremy’s **FIRST-PERSON ANCHOR** is naming as an occurring distinction, including its particular manner of being present. G01’s main route P takes that manner as a CHOSEN, ASSUMED **PHENOMENAL STARTING TERM**: reading a latch now, if exercised, is not participating in the earlier choice. The serious alternative U gives occurring distinction priority *in the order of specification* before physical and phenomenal readings; a law constraining both remains a CONJECTURE, **BRIDGE CLAIM**. Route D owes an identification from terms without experiential starting meaning. Such identification is **NOT_DERIVABLE_UNDER_STATED_TERMS** here. A presented absence, no click in this gate, a missing receipt, and a proposed absence of experience remain distinct. Neither a renamed slot nor a decoded report establishes occurrence, particular character, felt unity, participation or continuity. Jeremy’s AGI/ASI objection concerns those notions as undefined absolutes; it is his stated position, not a theorem of this benchmark. The schedule is this packet’s proposal, not a claim attributed to Jeremy, Claude Fable 5.2, or the unattributed Track P note.

**Stopping verdict:** Conditional design pass and timelike control; stop at this protocol. **One bounded next action:** request a two-wing calibration sheet for this exact slot that traces first setting availability through final latch, including cables, defaults and clock transfer. If it cannot support the outer windows, withhold the apparatus interpretation rather than removing a row.

**Executive handoff.** Use 2093 fs as the conservative lower-clock light budget for this slot, not the rounded 2.30 ps estimate as a hard cutoff. The two choice-to-remote-outcome separations cost at most 1520 and 1320 fs. Advancing the planet choice by 3000 fs gives a timelike control without changing the codebook or discarding losses. The independent-erasure \(+1\)-latch model at 90% efficiency also passes the expected-score test. What is established is compatibility of the timing and loss terms in one static design. No instrument run, kernel build, orbital result or experiential identification is claimed.