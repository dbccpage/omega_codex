# Unified Four-Stage Experimental Protocol: Relativistic Clocks, Nonclassical Subsystems, Dyadic Crossover, and the Phenomenal Boundary

**AuthorityEffect:** None. This document specifies a unified conditional mathematical and experimental protocol on declared terms. No human-participant data or spaceflight hardware deployments are reported here as performed observations; executable checks verify exact algebraic and finite models on their stated terms.

---

## 1. Main End-to-End Experiment & Companion Trial Arms

This specification organizes the consolidated `experiments/chalmers/` estate around **one primary end-to-end causal experiment** on a single prepared quantum pair per trial, accompanied by **companion studies** logged on the same five-phase record schema without postselection:

### 1.1 Main End-to-End Causal Experiment (`M-ORB-PAD`: Orbital Clock Pair $\to$ Quantum Phase $\to$ Matched-Movie Pad $\to$ Pre-Push Prediction, Ballot & Sealed Account)

1. **Differential proper time shifts an entangled quantum phase (§2.3):** Two spin-clock memories $(Q_A, Q_B)$ on thrust-free equatorial circular Schwarzschild geodesics ($r_A = 16m, r_B = 8m > r_{\mathrm{ISCO}} = 6m$, referenced to polar beacon $O$ at $r_0 = 10^5 m$) accumulate differential proper time $\Delta\tau = T G$ across one common beacon gate $T$, imprinting relative spin phase $\delta = \omega T G$ (`G > G_N > F`).
2. **Pairwise spacelike spin latches (§4.1):** Fresh independent analyzer settings $(x, y) \in \{0, 1\}^2$ at $(Q_A, Q_B)$ latch spacelike outcomes $(k_A, k_B) \in \{\pm 1\}^2$ (with predeclared fallback sign `+1` on missed clicks so every issued slot stays in the denominator).
3. **Active push-pull colour pad & Matched-Movie Pre-Push Prediction at future interlock $O$ (§4.1):** Buffered packets $(k_A, k_B)$ meet independent fair switches $(\ell_i, h_i) \in \{\pm 1\}^2$ in two isolated booths at $O$ to set pad type $z_i = \ell_i k_i$ and chromatic slope $b_i = h_i z_i$ on spring-centered pads $c_i(u) = h_i H + b_i L u$. Under counterphase trajectories $(b, u = (0,+1,0,-1,0))$ versus $(-b, -u = (0,-1,0,+1,0))$ at $h = +1$ (`H = 3, L = 1`), both encounters display the **identical five-frame visual sequence** `(3, 4, 3, 2, 3)`. Before executing a fresh positive push $u = +1$, the participant **predicts the resulting colour (`4` versus `2`)**—testing what was learned through action (`1` active sensorimotor accuracy versus `1/2` passive visual ceiling)—then locks private estimate $r_i \in \{\pm 1\}$, exchanges only $(r_A, r_B)$ to cast one binding `SAME`/`DIFFERENT` ballot $D \in \{\pm 1\}$, and records a **separate sealed pre-review first-person account** of what the encounter felt like (`DER-16571`).

### 1.2 Companion Studies & Explicit Copy-Lineage Accounting

Destructive quantum measurements and independent stimulus randomizations cannot share a single physical copy across incompatible arms. In particular, on the three-qubit chain $A\text{--}B\text{--}C$ at $\tau = 4$, measuring setting $(x, y) = (0, 0)$ (`Z_A, Z_B, X_C`) produces identical outcome probabilities (`1/4` on each of `000, 001, 110, 111`) and **identical normalized post-measurement density matrices** for both $s = 0$ and $s = 1$ ([`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean) `ghz_zzx_setting_erases_cue_sign`, [`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py) `verify_tau4_zzx_postmeasurement_erasure`), leaving zero cue bias (`1/2` ceiling) for any later $\tau \in \{5, 7\}$ decoder on that copy. Every trial row in the common ledger therefore declares its **trial arm ID, freshly prepared physical/stimulus copy, upstream input, and terminal readout**:

| Trial Arm ID | Role | Freshly Prepared Copy per Trial | Upstream Input Driving Action | Terminal Readouts & Why Copies Stay Separate |
| --- | --- | --- | --- | --- |
| **`M-ORB-PAD` (Main)** | End-to-end GR $\to$ QM $\to$ Action/Pad | One entangled orbital spin pair $(Q_A, Q_B)$ at $(16m, 8m)$ | Beacon gate $T$, spacelike $(x, y)$, switches $(\ell_i, h_i)$ | Spacelike $(k_A, k_B)$ drive pads $c_i(u)$, pre-push prediction (`4` vs `2`), locked $(r_A, r_B)$, ballot $D$ ($C_D \approx 2.351246$), and sealed testimony. |
| **`C-CHAIN-GHZ` (Companion)** | $\tau = 4$ GHZ non-Clifford test (§3.2) | Fresh $A\text{--}B\text{--}C$ chain swapped with $|\psi_s\rangle$ at $\tau = 0$, halted at $\tau = 4$ | Outer emission gap $\Delta\tau_{\mathrm{out}} = 6$, spacelike $(x, y)$; $s$ routed only to $O$ | Destructive spacelike $(Z, D)_A \times (Z, X)_B \times X_C$ latches $(a, b, c)$ ($P_Q = (5+\sqrt{2})/8 > 3/4$); $(0,0)$ collapses post-states Cue-blind, so copy terminates at $\tau = 4$. |
| **`C-CHAIN-CUT` (Companion)** | $\tau \in \{5, 7\}$ hidden-cut decoding (§2.4) | Fresh $A\text{--}B\text{--}C$ chain evolved unmeasured past $\tau = 4$, paused at $\tau \in \{5, 7\}$ | Fair cue $s$, probe bit $q$, cut $t \in \{5, 7\}$ (revealed vs hidden) | Decodes $s \oplus q$ on $B$ (`3/4 < (2+\sqrt{2})/4 < 1`, $I(t; s) = 0$) using unmeasured chain evolution through $\tau = 5$ or $\tau = 7$. |
| **`C-LOOP-RING` (Companion)** | Clock-loop & 5-spin benchmarks (§3.4) | Fresh $6$- or $12$-qubit loop state ($H_0$ vs $H_\pi$) or $5$-qubit Ising ring $\rho$ | Loop phase $\Phi \in \{0, \pi\}$ or Ising duration $t_* = \pi/(4|J|)$ | Local number-conserving POVMs ($5/8$ at $1$ copy; $(9+3\sqrt{2})/16$ across $19$ sectors at $2$ copies) or $15$-observable expectations ($K_j = -1$, $r^3+r=1$). |
| **`C-REUNION` (Companion)** | Case M, Living Decision & `P1/L7` (§4.2) | Fresh $|\Phi^+\rangle$ pair (with/without $\delta \in \{0,1\}$ offset) or $8$-packet $(p, g, c)$ | Crew/Bob cues, pretrial offset pulses, reset menu $\mathcal{M}$ | Case M win rate $17/20 > 3/4$, minimax floors ($11/16, 13/18, 203/288, 23/32$), $P(D=J) = 43/50$, and `L7` retention $(2, 4, 8)$. |
| **`C-RIM-FRESH` (Companion)** | Pink-rim word revision & freshness (§5.1) | Independently randomized two-look rim display & $[o_0, o_0]$ vs $[o_0, o_1]$ schedule | Randomized second rim, caption, live vs occluded access, boundary gap | Lexical revision (`"glowed"` $\mapsto$ `"haloed"`), ordered rim ratings $v(c) < v(O)$ (`SM` vs `WM`), occurrence count (`1` vs `2`), and sealed first-person account. |

### Shared Five-Phase Record Schema

Every arm logs its active fields in the same five causal phases without postselection:

| Phase | Site and causal constraint | Recorded fields on agreed terms |
| --- | --- | --- |
| **0. Calibration & freeze** | Pre-trial survey across apparatus sites and interlock $O$ | Trial arm ID, metric/worldline parameters, pretrial clock-offset pulses (`DER-16570`), accelerometer bounds, analyzer axes, held-out paired report calibration, fallback conventions, and scoring rules. |
| **1. Preparation & evolution** | Designated copy for the active arm (`Q_A, Q_B` or `A--B--C` or stimulus rig) | Copy UUID, marker emission/reception timestamps in declared charts, local proper-time increments $\Delta\tau_i$, cue/herald flags, and scheduled gate boundary. |
| **2. Spacelike readout** | Pairwise spacelike local windows on quantum arms (`M-ORB-PAD`, `C-CHAIN-GHZ`, `C-REUNION`) | Fresh independent local settings $(x, y)$, latched apparatus outcomes $(k_A, k_B)$ or $(a, b, c)$ with predeclared fallback bits, and local timestamps certifying spacelike isolation. |
| **3. Active probing & sealed report** | Common future station $O \in \bigcap_i J^+(\text{latch}_i)$ | Delivered upstream inputs (e.g. $(k_A, k_B)$ on `M-ORB-PAD` or randomized rim on `C-RIM-FRESH`), switches $(\ell_i, h_i)$, active pad traces $u(t)$, **pre-push prediction (`4` vs `2`)**, locked $(r_A, r_B)$, ballot $D$, word-revision tokens, and **separate sealed pre-review testimony** (`DER-16571`). |
| **4. Unsealing & held-out audit** | Post-commitment audit at $O$ | Full arm-scoped join, apparatus Bell diagnostic, demodulated pad contrast $C_D$ with held-out paired-error covariance check, reset/fault transfer checks, and confirmed testimony readback. |

---

## 2. Stage I: Relativistic Proper-Time Schedule & Hidden-Cut Clock Decoding

### 2.1 Three-Qubit Chain Schedule & Static Schwarzschild Lapse Ratio $2/3$

Initialize persistent qubits $A, B, C$ in $|000\rangle$. At network proper tick $\tau = 0$, an incoming cue in state $|\psi_s\rangle = (|0\rangle + (-1)^s|1\rangle)/\sqrt{2}$ ($s \in \{0, 1\}$ fair) swaps into $A$ and departs in $|0\rangle$. Counting $|\psi_s\rangle$ in the computational $Z$ basis yields $(1/2, 1/2)$ for both $s$, whereas applying a Hadamard $H$ before counting yields $(1, 0)$ for $s = 0$ and $(0, 1)$ for $s = 1$ (`QM-020`; [`correction_carriers.md`](correction_carriers.md)).

Let $F = \mathrm{CNOT}_{B \to A}\mathrm{CNOT}_{B \to C}$ denote the commuting nearest-neighbour fanout controlled by $B$. The chain executes one fixed proper-time pulse schedule on every trial ([`correction_carriers.py`](../code/python/correction_carriers.py)):

| Network proper tick $\tau$ | $1$ | $3$ | $5$ | $7$ | $9$ | $11$ |
| --- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Scheduled local unitary** | $\mathrm{SWAP}_{AB}$ | $F$ | $F$ | $H_B$ | $F$ | $H_A H_B H_C$ |
| **Chain state after gate** | $|0\rangle|\psi_s\rangle|0\rangle$ | $\frac{|000\rangle + (-1)^s|111\rangle}{\sqrt{2}}$ | $|0\rangle|\psi_s\rangle|0\rangle$ | $|0\rangle|s\rangle|0\rangle$ | $|s, s, s\rangle$ | $|\psi_s\rangle^{\otimes 3}$ |

Supply a static Schwarzschild exterior of Schwarzschild radius $r_s = 2GM/c^2 = L$ ($c = L = 1$) as an explicit physical term ([`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §4). Hold the compact shielded chain at static areal radius $r_{\mathrm{in}} = 4L/3$ and the pulse emitter at static areal radius $r_{\mathrm{out}} = 16L/7$:

$$
N(r) = \sqrt{1 - \frac{L}{r}}, \qquad
N_{\mathrm{in}} = \sqrt{1 - \frac{3}{4}} = \frac{1}{2}, \qquad
N_{\mathrm{out}} = \sqrt{1 - \frac{7}{16}} = \frac{3}{4}, \qquad
\frac{N_{\mathrm{in}}}{N_{\mathrm{out}}} = \frac{2}{3}.
$$

Over fixed inward radial null routes, equal static coordinate intervals $\Delta t$ separate successive emissions and receptions, so an outer proper emission interval $\Delta\tau_{\mathrm{out}}$ produces inner proper interval $\Delta\tau_{\mathrm{in}} = \frac{2}{3}\Delta\tau_{\mathrm{out}}$:

| Outer proper gap $\Delta\tau_{\mathrm{out}}$ | Metric term ($r_s/L$) | Inner proper gap $\tau$ | Smallest carrier at readout | Smallest fixed carrier across cuts $\le \tau$ | Smallest reset set forcing $1/2$ |
| ---: | :---: | ---: | :---: | :---: | :---: |
| $3$ | $1$ (curved) | $2$ | $B$ | $AB$ | $B$ |
| $6$ | $1$ (curved) | $4$ | $ABC$ | $ABC$ | $A$ or $B$ or $C$ |
| $18$ | $1$ (curved) | $12$ | $A$ or $B$ or $C$ | $ABC$ | $ABC$ |
| $6$ | $0$ (flat Minkowski control) | $6$ | $B$ | $ABC$ | $B$ |
| $12$ | $1$ (curved) | $8$ | $B$ | $ABC$ | $B$ |

**Lower-bound specification (carrier cardinality):** For the **task** of recovering the parity $s \oplus q$ with probability $1$ across all four fair input pairs $(s, q) \in \{0, 1\}^2$, within the **comparison class** of subsets $M \subseteq \{A, B, C\}$ accessed either via $X$- or $Z$-basis CNOT ports onto a fresh probe $|\psi_q\rangle$ (with optional output bit flip) or via arbitrary quantum trace-out reductions $\rho_M(s)$, priced by **cost measure** register count $|M|$, the exact minima at $\tau \in \{2, 4, 12\}$ are $(1, 3, 1)$ at readout and $(2, 3, 3)$ when one fixed subset $M$ is required to retain orthogonal supports at every intervening pulse boundary from $\tau = 0$ through readout.

In the complementary static optical benchmark `B1` ([`laboratory_and_space_tests.md`](../sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) `#b1`), hovering platforms at $r_U = 100r_s/19$ ($N_U = 9/10$) and $r_L = 16r_s/7$ ($N_L = 3/4$) yield clock ratio $N_L/N_U = 5/6$ and upward wavelength ratio $\lambda_U/\lambda_L = N_U/N_L = 6/5$, shifting $540\,\mathrm{nm}$ (emitted green) to $648\,\mathrm{nm}$ (received redward) without altering the decoded source bit. For the **task** of realizing a stationary lapse ratio $R = N_{\mathrm{out}}/N_{\mathrm{in}} > 1$ in a Schwarzschild exterior, within the **comparison class** of static radial station pairs whose outward supporting proper acceleration satisfies $a(\ell) \le a_{\max}$ throughout the intervening radial segment, priced by **cost measure** outward proper radial slice separation $D_1 = \int_{r_{\mathrm{in}}}^{r_{\mathrm{out}}} dr / N(r)$, integrating $d\ln N / d\ell = a(\ell)/c^2$ yields $D_1 \ge c^2 \ln(R)/a_{\max}$ ([`derivations.md`](../sources/gerunds_reunion_astra/docs/derivations.md)).

### 2.2 Coordinate Chart Invariance: Static $t$ versus Rescaled $u = (r/L)t$

Re-express the same events in the rescaled coordinate $u = (r/L)t$ while holding the metric, worldlines, and areal radii fixed ([`correction_carriers.py`](../code/python/correction_carriers.py)). The local clock rate per unit $u$ is $N(r)/(r/L)$, and a fixed radial null trajectory scales reception intervals by $r_{\mathrm{in}}/r_{\mathrm{out}} = (4/3)/(16/7) = 7/12$ relative to emission intervals:

- At outer proper gap $\Delta\tau_{\mathrm{out}} = 6$ in the curved exterior ($r_s = L$): the $t$-chart assigns $(\Delta t_{\mathrm{emit}}, \Delta t_{\mathrm{recv}}) = (8, 8)$, whereas the $u$-chart assigns $(\Delta u_{\mathrm{emit}}, \Delta u_{\mathrm{recv}}) = (128/7, 32/3)$.
- Multiplying each reception coordinate interval by its chart clock rate ($1/2$ in $t$; $(1/2)/(4/3) = 3/8$ in $u$) yields the identical inner proper duration $\tau = 4$, the identical prior gate list $(0, 1, 3)$, and the identical three-register carrier $ABC$.

Dragging metric, worldlines, and boundary events together under a diffeomorphism preserves every proper-time reading; omitting the metric from an apparatus-only projection merges $\tau = 4$ (curved) and $\tau = 6$ (flat) into one fiber despite opposite single-site readouts at $B$. Classical coordinate-chart reparametrization ($t$ versus $u$) is a smooth gauge relabelling and is not equated here with quantum operator non-commutativity ($[X_B, Z_B] \ne 0$). Likewise, each participant's local biology and carried clock evolve at unit rate in local proper time; differential lapse alters cross-worldline comparisons, deadlines, and arrival windows rather than inducing intrinsic local neural sluggishness or urgency.

### 2.3 Circular-Orbit Geodesic Variant & Calibrated Rival Clock Models

Static hovering requires thrust support ($N(r) = \sqrt{1 - 2m/r}$, $m = GM/c^2$). To avoid thrust along the sensing worldlines and separate full general-relativistic proper time from both special-relativistic kinematics and leading Newtonian-potential lapse models, Stage I includes the **equatorial circular geodesic configuration** ([`task2_answer.md`](../sources/qualia_qm_gr_probe/task2_answer.md), [`switched_pad.py`](../sources/gerunds_reunion_astra/code/python/switched_pad.py)):

- Place spin-clock memories $Q_A, Q_B$ on stable circular equatorial Schwarzschild geodesics at $r_A = 16m$ and $r_B = 8m$ (both strictly outside the innermost stable circular timelike orbit $r_{\mathrm{ISCO}} = 6m$ and the null photon sphere $3m$), with a static polar-axis beacon $O$ at $r_0 = 10^5 m$ ($f(r) = 1 - 2m/r$).
- Relative to local static frames, $\Omega_i^2 = GM/r_i^3$ gives $v_i^2/c^2 = m/(r_i - 2m)$, so $v_A^2/c^2 = 1/14$ ($q_A = \sqrt{1 - v_A^2/c^2} = \sqrt{13/14}$) and $v_B^2/c^2 = 1/6$ ($q_B = \sqrt{5/6}$).
- Combining gravitational lapse and orbital kinematics yields $g_i = d\tau_i/dt = \sqrt{f(r_i)}\,q_i = \sqrt{1 - 3m/r_i}$, so $g_A = \sqrt{13/16} = \sqrt{13}/4$ and $g_B = \sqrt{5/8} = \sqrt{10}/4$, with beacon factor $\sqrt{f(r_0)} = \sqrt{49999/50000}$.
- Two axial marker pulses separated by $T$ on $O$'s clock bound equal coordinate gate intervals $T/\sqrt{f(r_0)}$ at both orbits (constant axial flight offsets cancel on subtraction). Comparing three differential clock-rate laws (proper seconds per beacon second):

| Clock-rate model | Exact algebraic expression | Certified rational enclosure ($10^{-10}$ scale) | Differential phase at $\omega/(2\pi) = 100\,\mathrm{Hz}$, $\omega T(G - F) = 25\pi/2$ |
| --- | --- | ---: | --- |
| **Full Schwarzschild geodesic $G$** | $\dfrac{\sqrt{13/16} - \sqrt{5/8}}{\sqrt{49999/50000}}$ | $\approx 0.110820$ (`0.1108195120`) | Design reference $\delta_G = \delta_* = \omega T G$ ($T \approx 1.040516384\,\mathrm{s}$, $T G \approx 0.115309518\,\mathrm{s}$) |
| **Calibrated flat kinematics $F$** | $\sqrt{13/14} - \sqrt{5/6}$ | $\approx 0.050753$ (`0.0507531825`) | Phase shift $\delta_F - \delta_* = -25\pi/2 \equiv -\pi/2 \pmod{2\pi}$ ($\cos(\delta_F - \delta_*) = 0$) |
| **Potential-lapse rival $G_N$** | $\dfrac{\frac{15}{16}\sqrt{13/14} - \frac{7}{8}\sqrt{5/6}}{99999/100000}$ | $\approx 0.104637$ (`0.1046365880`) | Residual mismatch $\omega T(G - G_N) \approx 4.042246\,\mathrm{rad}$ ($\cos(\delta_N - \delta_*) \approx -0.6211$) |

### 2.4 Hidden-Cut Clock Decoding Between $\tau = 5$ and $\tau = 7$

Pause the three-qubit chain with equal probability $1/2$ immediately after pulse $\tau = 5$ or pulse $\tau = 7$, independently of fair $s, q \in \{0, 1\}$ ([`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py), [`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean)):

- At $\tau = 5$, $A$ and $C$ are in $|0\rangle$ and $B$ holds $|s_X\rangle = (|0\rangle + (-1)^s|1\rangle)/\sqrt{2}$, with density operator $\rho_s^{(5)} = \frac{1}{2}(I + (-1)^s X)$.
- At $\tau = 7$, $H_B$ has rotated $B$ to $|s_Z\rangle = |s\rangle$, with density operator $\rho_s^{(7)} = \frac{1}{2}(I + (-1)^s Z)$ while $A, C$ remain in $|0\rangle$.

For the single-trial task of outputting $s \oplus q$ given $B$ and fresh probe $|\psi_q\rangle$:

1. **Fixed $X$ or $Z$ port ($P_{\mathrm{ports}}^* = 3/4$):** Measuring $X_B \otimes X_P$ succeeds with probability $1$ at $\tau = 5$ and $1/2$ at $\tau = 7$ (average $3/4$). Measuring $Z_B \otimes X_P$ succeeds with probability $1/2$ at $\tau = 5$ and $1$ at $\tau = 7$ (average $3/4$). Cut-independent randomization between $X$ and $Z$ ports preserves the linear mean $3/4$.
2. **Optimal arbitrary fixed joint POVM ($P_{\mathrm{fixed\ POVM}}^* = (2 + \sqrt{2})/4$):** Granting the decoder $q$ for free reduces any joint measurement on $ABC P$ to discriminating the cut-averaged states $\bar{\rho}_s = \frac{1}{2}\rho_s^{(5)} + \frac{1}{2}\rho_s^{(7)} = \frac{1}{2}I + \frac{(-1)^s}{4}(X + Z)$ on $B$. Their difference $\Delta = \bar{\rho}_0 - \bar{\rho}_1 = \frac{1}{2}(X + Z)$ satisfies $\Delta^2 = \frac{1}{2}I$, with eigenvalues $\pm 1/\sqrt{2}$ and trace norm $\|\Delta\|_1 = \sqrt{2}$. The equal-prior Helstrom upper bound is
   $$
   P_{\mathrm{fixed\ POVM}}^* = \frac{1}{2} + \frac{1}{4}\|\Delta\|_1 = \frac{2 + \sqrt{2}}{4} = \cos^2\!\left(\frac{\pi}{8}\right) \approx 0.853553.
   $$
   Measuring the Breidbart halfway observable $N_B = (X_B + Z_B)/\sqrt{2}$ on $B$ and $X_P$ on the probe (returning $r \oplus q$) attains $(2 + \sqrt{2})/4$ **at each cut individually**, because $\langle s_X | N_B | s_X \rangle = \langle s_Z | N_B | s_Z \rangle = (-1)^s/\sqrt{2}$.
3. **Revealed cut ($P_{\mathrm{cut\ known}}^* = 1$):** Revealing $t \in \{5, 7\}$ before measurement selection lets the decoder choose $X_B \otimes X_P$ at $\tau = 5$ and $Z_B \otimes X_P$ at $\tau = 7$, succeeding with probability $1$. Because $t$ is independent of $s$ ($I(t; s) = 0$), the clock record supplies zero information about the cue bit; it identifies which basis recovers the distinction (`forall t exists D_t`, whereas a single clock-blind decoder `exists D forall t` is capped at $(2 + \sqrt{2})/4 < 1$).

### 2.5 Legwise Clock Calibration (`DER-16570`) & Accelerometer Rival Separation

Stage I enforces two calibration gates from the Reunion estate:

- **Legwise passage calibration (`DER-16570`, [`EncounterClocks.lean`](../../../lean4/Reasoning/EncounterClocks.lean), [`tally_and_experience.md`](../sources/gerunds_reunion_astra/docs/tally_and_experience.md)):** For rational clock unit $h > 0$, `calibrated_iff_forward_elapsed` establishes that exact agreement $C_i(b) - C_i(a) = h\,w(e) > 0$ on every single forward leg $e$ is equivalent to positive leg weights and agreement across every composed `Forward` itinerary (whereas formal algebraic edge reversal `.bwd` negates prior tallies and does not model physical return travel). On identical twin signal-counter pairs `home = [(5,5),(5,5)]` and `traveler = [(2,8),(8,2)]` (`twin_same_signals`), uncalibrated symmetric combinators that agree on balanced legs $(k,k)$ yield three conflicting total orderings (`twin_three_orderings`): `(10, 4)` under `min`, `(10, 10)` under arithmetic mean, and `(10, 16)` under `max`, while supplying the Lorentzian product rule $(\Delta\tau/h)^2 = u v$ leg by leg selects `(10, 8)` (`twin_product_choice`). Under the supplied static Schwarzschild rate (`twin_supplied_rate`), $10\,\mathrm{s}$ coordinate legs yield $5\,\mathrm{s}$ static and $4\,\mathrm{s}$ at speed $3c/5$ at $r = 4r_s/3$, and $8\,\mathrm{s}$ static at $r = 25r_s/9$.
- **Local accelerometer separation against accelerated-flat optical mimics ([`paper.md`](../sources/gerunds_reunion_astra/paper.md) §5, [`derivations.md`](../sources/gerunds_reunion_astra/docs/derivations.md) §2):** On the supported three-station radial line $u_C = 100K, u_L = 200K, u_R = 400K$ ($K = r_s/c = 10{,}000\,\mathrm{s}$), one accelerated flat-spacetime Rindler configuration matches all six directed optical clock transfers and frequency ratios of the stationary Schwarzschild model. For the **task** of distinguishing the stationary Schwarzschild $C\text{--}L$ clock-transfer geometry from flat-spacetime stationary boost mimics, within the **comparison class** of stationary common-boost flat worldline pairs matching the $C\text{--}L$ lapse ratio $N_L/N_C = \sqrt{199/200}/\sqrt{99/100} = \sqrt{199/198}$ and round-trip optical flight time $2T_0 N_L d_{CL}$, priced by **cost measure** local proper acceleration $a_L$ at station $L$ (and maximum tolerated absolute accelerometer error $\epsilon$), the flat boost class requires $a_L \ge a_{\min} = c \ln(N_L/N_C)/(T_0 N_L d_{CL}) > 0.74\,\mathrm{m/s^2}$ whereas stationary Schwarzschild hover requires $a_S = c/(2T_0 u_L^2 N_L / K^2) \approx 0.375681\,\mathrm{m/s^2} < 0.376\,\mathrm{m/s^2}$. Closed uncertainty intervals around $a_S$ and $[a_{\min}, \infty)$ are disjoint whenever $2\epsilon < a_{\min} - a_S$ ($\epsilon < 0.188056\,\mathrm{m/s^2}$), so a calibrated crew accelerometer with absolute error $\epsilon \le 0.18\,\mathrm{m/s^2}$ and decision threshold $0.56\,\mathrm{m/s^2}$ separates the curved schedule from that common-boost rival class. Also, when Bob's cutoff display $300.5$ carries an unknown clock-zero offset $\delta \in \{0, 1\}$ (`Living Decision` §5), for the **task** of exact recovery of Bob's branch $\in \{\text{communicate}, \text{measure}\}$ across the two offset histories at fixed crew cue and local latch, within the **comparison class** of deterministic local decoders supplemented by a finite pretrial calibration alphabet, priced by **cost measure** distinguishable calibration symbols $k$, report-fiber collision forces $k \ge 2$ ($1$ retained pretrial pulse bit at display $-102$, or two distinct pulses when affine clock rate $805/807$ versus $1$ is also uncalibrated).

---

## 3. Stage II: Nonclassical Quantum Separation & Travelling-Probe Audit

### 3.1 The 3,584-Distribution Classical Stabilizer Equivalence

In [`classical_control.py`](../code/python/classical_control.py), each register $i \in \{A, B, C\}$ carries two classical bits $(x_i, z_i) \in \{0, 1\}^2$ initialized with $(x_A, x_B, x_C) = (s, \text{fair}, \text{fair})$ and $(z_A, z_B, z_C) = (\text{fair}, 0, 0)$ ($8$ equiprobable trajectories per cue $s$). Hadamard swaps $x_i \leftrightarrow z_i$, $\mathrm{CNOT}_{B \to T}$ sets $x_B \leftarrow x_B \oplus x_T$ and $z_T \leftarrow z_T \oplus z_B$, and erasure replaces erased bits with fresh uniform bits. Across both cue signs ($2$), all seven pulse boundaries $\tau \in \{0, 1, 3, 5, 7, 9, 11\}$ ($7$), all eight erasure masks ($8$), all eight port subsets ($8$), both Pauli readout bases $\{X, Z\}$ ($2$), and both fresh probe bits $q \in \{0, 1\}$ ($2$), this local classical model reproduces all

$$
2 \times 7 \times 8 \times 8 \times 2 \times 2 = 3{,}584
$$

quantum probe outcome laws identically. Pauli $X/Z$ port checks locate subsystem carrier capacity within the stabilizer subtheory without separating quantum evolution from a local hidden-state model.

### 3.2 Closing the Gap at $\tau = 4$ with One Diagonal Axis $D = (Z - X)/\sqrt{2}$

Select inner network proper time $\tau = 4$ (realized in Stage I at outer proper gap $6$ in the curved Schwarzschild exterior), where the chain holds $|\mathrm{GHZ}_s\rangle = (|000\rangle + (-1)^s|111\rangle)/\sqrt{2}$. Introduce **one non-Clifford diagonal projective observable** at $A$ ([`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py), [`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean)):

- **Station $A$** receives fresh fair setting $x \in \{0, 1\}$ and measures $A_0 = Z$ or $A_1 = D = \dfrac{Z - X}{\sqrt{2}}$, recording bit $a \in \{0, 1\}$ for eigenvalue $(-1)^a$.
- **Station $B$** receives fresh fair setting $y \in \{0, 1\}$ and measures $B_0 = Z$ or $B_1 = X$, recording bit $b \in \{0, 1\}$ for eigenvalue $(-1)^b$.
- **Station $C$** receives no setting input and always measures $C_0 = X$, recording bit $c \in \{0, 1\}$ for eigenvalue $(-1)^c$.
- **Zero postselection:** Every issued trial receives a binary score in $\{0, 1\}$; any detector loss or timeout is mapped locally to a predeclared deterministic fallback bit (`0`) and retained in the trial denominator.

On $|\mathrm{GHZ}_s\rangle$, the Pauli correlators are $\langle Z_A Z_B \rangle = +1$, $\langle Z_A X_B X_C \rangle = 0$, $\langle X_A Z_B \rangle = 0$, and $\langle X_A X_B X_C \rangle = (-1)^s$, whence $\langle D_A Z_B \rangle = +1/\sqrt{2}$ and $\langle D_A X_B X_C \rangle = -(-1)^s/\sqrt{2}$. All single-site marginals are $1/2$, and all two-party marginals obey no-signaling across wings. Scoring each $(x, y) \in \{0, 1\}^2$ by the parity rule below yields exact per-input win probabilities in $\mathbb{Q}(\sqrt{2})$:

| Input $(x, y)$ | Observables $(A_x, B_y, C_0)$ | Winning parity condition (general $s \in \{0,1\}$) | Specialization at $s = 0$ | Exact quantum win probability $P_Q(x, y)$ |
| :---: | :---: | :---: | :---: | :---: |
| $(0, 0)$ | $(Z_A, Z_B, X_C)$ | $a \oplus b = 0$ | $a \oplus b = 0$ | $1$ |
| $(0, 1)$ | $(Z_A, X_B, X_C)$ | $a \oplus b \oplus c = s$ | $a \oplus b \oplus c = 0$ | $\dfrac{1}{2}$ |
| $(1, 0)$ | $(D_A, Z_B, X_C)$ | $a \oplus b = 0$ | $a \oplus b = 0$ | $\dfrac{2 + \sqrt{2}}{4} = \cos^2\!\left(\frac{\pi}{8}\right)$ |
| $(1, 1)$ | $(D_A, X_B, X_C)$ | $a \oplus b \oplus c = 1 \oplus s$ | $a \oplus b \oplus c = 1$ | $\dfrac{2 + \sqrt{2}}{4} = \cos^2\!\left(\frac{\pi}{8}\right)$ |

Averaging over the four equiprobable setting pairs $(x, y)$ gives

$$
P_Q = \frac{1}{4}\left(1 + \frac{1}{2} + \frac{2 + \sqrt{2}}{4} + \frac{2 + \sqrt{2}}{4}\right) = \frac{5 + \sqrt{2}}{8} \approx 0.801777,
$$

corresponding to Bell correlator $S_Q = \langle A_0 B_0 \rangle + (-1)^s \langle A_0 B_1 C_0 \rangle + \langle A_1 B_0 \rangle - (-1)^s \langle A_1 B_1 C_0 \rangle = 1 + 0 + \frac{1}{\sqrt{2}} + \frac{1}{\sqrt{2}} = 1 + \sqrt{2} \approx 2.414214 > 2$ via $P_Q = \frac{1}{2} + \frac{S_Q}{8}$.

**Cue-branch coherence requirement:** An unconditioned uniform mixture over $s \in \{0, 1\}$ collapses $|\mathrm{GHZ}_s\rangle\langle\mathrm{GHZ}_s|$ to the classical diagonal state $\frac{1}{2}(|000\rangle\langle 000| + |111\rangle\langle 111|)$ with zero off-diagonal coherence, reducing fixed-$s$ parity scoring to $(10 + \sqrt{2})/16 < 3/4$. Stage II therefore either fixes $s = 0$ at preparation or logs the independently prepared cue sign $s$ for delivery only to the future interlock $O$ (never to $A, B, C$ before latching) so each trial is scored against its prepared branch $(0, s, 0, 1 \oplus s)$.

**Upper/lower-bound specification (local noncommunicating ceiling):** For the **task** of satisfying the four $(x, y)$ parity conditions above under uniform independent settings $(x, y) \in \{0, 1\}^2$ on all issued trials (equivalently minimizing failure rate $1 - P_{\mathrm{win}}$), within the **comparison class** of setting-independent, noncommunicating local classical shared-randomness strategies $\sum_\lambda p(\lambda)\,\mathbf{1}[\text{win}(a_x(\lambda), b_y(\lambda), c(\lambda))]$, priced by **cost measure** expected winning probability $P_L$ (or failure probability $1 - P_L \ge 1/4$), every deterministic strategy $(a_0, a_1, b_0, b_1, c) \in \{0, 1\}^5$ satisfies

$$
(a_0 \oplus b_0) \oplus (a_0 \oplus b_1 \oplus c) \oplus (a_1 \oplus b_0) \oplus (a_1 \oplus b_1 \oplus c) = 0 \ne 0 \oplus s \oplus 0 \oplus (1 \oplus s) = 1.
$$

At most $3$ of the $4$ equations can hold simultaneously ($16$ of the $32$ deterministic assignments attain $3/4$, and $0$ attain $4/4$). Convex mixing with non-negative weights preserves $P_L \le 3/4$ ($1 - P_L \ge 1/4$). In $\mathbb{Q}(\sqrt{2})$, $4(5 + \sqrt{2}) = 20 + 4\sqrt{2} > 24 = 3 \times 8$ because $(4\sqrt{2})^2 = 32 > 16 = 4^2$, establishing an exact nonclassical gap $P_Q - P_L = (\sqrt{2} - 1)/8 \approx 0.051777$.

### 3.3 Explicit Travelling-Probe Accounting: Sequential Channel versus Spacelike Readouts

In the original carrier protocol ([`correction_carriers.py`](../code/python/correction_carriers.py)), a **single physical probe qubit $P$** passed sequentially across the chain $A \to B \to C$ via CNOT ports. When localized setting inputs $(x, y)$ are introduced in Stage II, the causal topology of the probe determines whether the $P_L \le 3/4$ bound applies:

1. **Architecture II-A — Single Sequential Travelling Probe ($A \to B \to C$) [Signaling Channel Open]:**
   If one probe carrier interacts with $A$ after $x$ is chosen, then travels causally to $B$ before $b$ is latched, and then travels to $C$ before $c$ is latched ($A \prec B \prec C$), the probe itself constitutes a forward communication channel where each station's local rule accepts **strictly the inputs and incoming message arriving at its site** ([`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean) `strict_two_hop_probe_wins_all_four`, [`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py)):
   - *Deterministic win saturation (Charlie receives strictly $m_{BC}$):* Sending $1$ classical bit $m_{AB} = x$ on $A \to B$ and $1$ classical bit $m_{BC} = (m_{AB} \oplus s) \cdot y$ on $B \to C$ with $(a, b, c) = (0, 0, m_{BC})$ (zero direct $x$ or $y$ input at $C$) satisfies **all four** parity equations ($P_{\mathrm{seq,det}} = 1 > P_Q$).
   - *Exact Born-table mimicry over $\mathbb{Q}(\sqrt{2})$ (Charlie receives strictly $(m_{BC}, \lambda, \eta, s)$):* Using three shared fair bits $(\lambda_1, \lambda_2, \lambda_3) \in \{0, 1\}^3$, one local coin $\eta \in \{0, 1\}$ with exact weight $P(\eta = 0) = (2 + \sqrt{2})/4 \in [0, 1]$, and $1$-bit sequential messages $m_{AB} = x$ ($A \to B$) and $m_{BC} = m_{AB} \cdot y$ ($B \to C$), setting $a = \lambda_1$, $b = \lambda_1$ on $(0,0)$, $b = \lambda_1 \oplus \eta$ on $(1,0)$, $b = \lambda_2$ on $y = 1$, and **`c = \lambda_3` whenever `m_{BC} = 0`** versus $c = \lambda_1 \oplus \lambda_2 \oplus 1 \oplus s \oplus \eta$ when $m_{BC} = 1$ reproduces **all $32$ conditional probabilities $P_Q(a, b, c \mid x, y)$ identically** for each cue sign $s \in \{0, 1\}$, while keeping $C$'s output pointwise independent of $y$ at $x = 0$!
2. **Architecture II-B — Spacelike Local Readouts + Delayed Classical Parity Pooling [Bell-Valid]:**
   Stage II therefore splits readout into **three local detectors** (or three independent local ancilla probes $P_A, P_B, P_C$ that never travel between sites) operating in **pairwise spacelike-separated choice-to-latch windows** $[t_i^{\mathrm{in}}, t_i^{\mathrm{latch}}]$ ($i \in \{A, B, C\}$), certified by explicit light-cone inequalities for the background metric (for instance, at $100\,\mathrm{m}$ flat separation, $|\Delta t| < \approx 0.334\,\mu\mathrm{s}$ is required rather than vague "sub-microsecond" phrasing, while curved schedules integrate the radial null coordinate as in Reunion `T09`/Case M). Spacelike separation removes a frame-independent ordering of the separated events rather than erasing recorded local outcomes, and later pooling does not retroactively rewrite earlier outcomes; it removes any causal path from $x$ to $(b, c)$ or from $y$ to $(a, c)$ prior to latching. Only after all three local latches close do classical packets $(x, a)$, $(y, b)$, and $(c)$ propagate to the future interlock $O$, where $(a \oplus b)$ or $(a \oplus b \oplus c)$ is scored. Blocking $m_{AB} = 0$ and $m_{BC} = 0$ on the exact same station functions leaves $B$ pointwise independent of $x$ and $C$ (`c = \lambda_3`) pointwise independent of $(x, y)$, attaining $3/4$ (`blocked_two_hop_probe_reduces_to_local_bound`).

### 3.4 Phase-Reference-Free Clock-Loop Benchmarks & Five-Spin Ring Obstruction

Stage II connects directly to two companion projection obstructions in the `chalmers` estate:

- **Three-lab oriented clock loop without a shared phase reference ($A \to B \to C \to A$):** Each directed edge $e = (i \to j)$ carries clock modes in $(|0_i 1_j\rangle + e^{-i\phi_e}|1_i 0_j\rangle)/\sqrt{2}$, testing $H_0 = (0, 0, 0)$ against $H_\pi = (0, 0, \pi)$ (a degree-one loop holonomy $\Phi = \sum_e \phi_e \equiv \pi \pmod{2\pi}$ realizable either gravitationally or via a flat-spacetime out-and-back leg at $\sqrt{3}c/2$ at lab $C$; [`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §§4.2–4.3). Every local measurement effect at lab $v$ must commute with total local excitation number $N_v$:
  - *One copy per edge ([`verify_paper.py`](../code/python/verify_paper.py)):* Each single lab sees $I_4/4$ under both hypotheses; any two labs achieve at most $1/2$; three labs measuring local number-preserving swap signs $\{|00\rangle, |11\rangle, (|10\rangle \pm |01\rangle)/\sqrt{2}\}$ and pooling classical parity at $O$ attain the dephased Helstrom optimum $1/4 + (3/4)(1/2) = 5/8 = 0.625$.
  - *Two copies per edge ([`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py)):* On $\mathbb{C}^{4096}$ ($12$ qubits), decomposing into all $19$ local-number sectors $(n_A, n_B, n_C)$ yields sector weights `10/64` on `(2,2,2)` (conditional Helstrom optimum `9/10`), `6/64` on each of the six `Perm(1,2,3)` sectors (conditional optimum `1/2 + sqrt(2)/3`), `2/64` on the six `Perm(0,3,3) U Perm(1,1,4)` sectors (`1/2`), and `1/64` on the six `Perm(0,2,4)` sectors (`1/2`). Introducing the **vertex-asymmetric local gauge** $D_A = \mathrm{diag}(1, i), \lambda_A = (1 + i)/\sqrt{2}$ with $D_B = D_C = I_2, \lambda_B = \lambda_C = 1$ yields $18$-outcome rank-1 local POVMs at each lab ($5{,}832$ joint outcomes) that attain the **full joint Helstrom benchmark across all 19 sectors simultaneously**:
    $$
    P_{\mathrm{succ}}^{(2\text{-copy})} = \frac{9}{64} + \frac{18 + 12\sqrt{2}}{64} + \frac{6}{64} + \frac{3}{64} = \frac{9 + 3\sqrt{2}}{16} \approx 0.827665.
    $$
- **Five-spin Ising ring product retraction ([`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §3):** Five qubits initialized in $|+\rangle^{\otimes 5}$ under $H = J\sum_{j=0}^4 Z_j Z_{j+1}$ at $t = \pi/(4|J|)$ reach a five-cycle graph state $\rho$ whose marginal-product retraction $\Pi\rho = I_{32}/32$ agrees with $\rho$ on **all ten two-spin reduced density matrices** ($I_4/4$), while failing every three-spin stabilizer $K_j = Z_{j-1} X_j Z_{j+1}$ ($\langle K_j \rangle_\rho = -1$, $P_\rho(K_j = -1) = 1$ versus $\langle K_j \rangle_{\Pi\rho} = 0$, $P_{\Pi\rho}(K_j = -1) = 1/2$).
  - *Lower-bound specification (vertex gauge residual):* For the **task** of cancelling the five oriented edge-triple discrepancies $(-1, -1, -1, -1, -1)$ around the five-cycle, within the **comparison class** of additive vertex potentials $\alpha \in \mathbb{R}^5$ shifting edge $j \to j+1$ by $\alpha_{j+1} - \alpha_j$, priced by **cost measure** mean absolute residual $\frac{1}{5}\sum_{j=0}^4 |-1 - (\alpha_{j+1} - \alpha_j)|$, the cycle sum $\sum_j (\alpha_{j+1} - \alpha_j) = 0$ forces the triangle-inequality lower bound $\ge 1$.
  - *Lower-bound specification (product-state approximation):* For the **task** of matching the expectations of $\rho$ on the $15$-observable set $\{X_j, Z_j, K_j\}_{j=0}^4$, within the **comparison class** of all five-qubit product states $\sigma = \bigotimes_{j=0}^4 \sigma_j$, priced by **cost measure** maximum expectation error $d = \max_{O \in \mathcal{O}_{15}} |\operatorname{tr}(O\rho) - \operatorname{tr}(O\sigma)|$, single-site bounds $|\langle X_j \rangle_\sigma| \le d$ and $|\langle Z_j \rangle_\sigma| \le d$ imply $|\langle K_j \rangle_\sigma| \le d^3$, forcing $1 \le d + d^3$, i.e. $d \ge r \approx 0.682328$ where $r^3 + r = 1$ (attained at uniform Bloch vector $(-r, 0, r)$ since $2r^2 < 1$).

---

## 4. Stage III: Dyadic Decision, Active Push-Pull Pad Crossover & Testimony

### 4.1 Coupling Calibrated QM + GR Outputs to the Active Push-Pull Colour Pad (`L9`)

At polar-axis station $O$, buffered packets from the circular-orbit spin memories $Q_A, Q_B$ ($r_A = 16m, r_B = 8m$, analyzer settings $\alpha = (0, \pi/2)$ at $Q_A$ and $\beta = (\pi/4 - \delta_*, -\pi/4 - \delta_*)$ at $Q_B$ with $\delta_* = \omega T G$ fixed from pre-run metrology; [`task2_answer.md`](../sources/qualia_qm_gr_probe/task2_answer.md), [`switched_pad.py`](../sources/gerunds_reunion_astra/code/python/switched_pad.py)) supply spacelike outcomes $k_A, k_B \in \{\pm 1\}$ following $P(k_A, k_B \mid x, y) = \frac{1}{4}[1 + k_A k_B V \cos(\alpha_x - \beta_y - \delta)]$.

In two isolated booths at $O$:

- Independent fair polarity switches $\ell_i \in \{\pm 1\}$ and resting tints $h_i \in \{\pm 1\}$ set pad type $z_i = \ell_i k_i$ (`+1` = push deepens starting tint) and chromatic slope $b_i = h_i z_i$, delivering equiluminant stimulus $c_i(u) = h_i H + b_i L u$ ($0 < L < H$, $|u| \le 1$; e.g. $H = 3, L = 1$).
- **Counterphase matched-movie pre-push prediction (`M-ORB-PAD` sharpest single-person trial):** At $h = +1$, probe sequence $u = (0, +1, 0, -1, 0)$ with $b = +1$ and reversed probe sequence $-u = (0, -1, 0, +1, 0)$ with $b = -1$ produce the **identical five-frame visual sequence** $(3, 4, 3, 2, 3)$, while a fresh positive push $u = +1$ yields **`4` in the first encounter and `2` in the second**. Requiring the participant to **predict that next positive push (`4` versus `2`) before executing it** directly tests what was learned through action (`1` active `(u_t, c_t)` prediction accuracy versus `1/2` ceiling across every passive visual-only predictor on the identical five frames; [`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py)). Each participant's account of what the encounter felt like is logged separately as a pre-review sealed first-person record (`DER-16571`).
- Each participant explores for $5\,\mathrm{s}$, locks private pre-push prediction and estimate $r_i \in \{\pm 1\}$ by $7\,\mathrm{s}$ (predeclared standing estimate on timeout), exchanges only $(r_A, r_B)$, and issues one binding dyadic `SAME` ($D = +1$) or `DIFFERENT` ($D = -1$) verdict by $16\,\mathrm{s}$ (balanced pre-designated tie-breaker on persistent disagreement; all issued trials retained).
- **Separation of Bell certification and human communication:** The Bell test applies strictly to the spacelike apparatus outputs $(k_A, k_B)$ (or Arm `C-CHAIN-GHZ`'s $(a, b, c)$); the later communicating human verdict $D$ tests transmission of that correlation through the calibrated perceptual-deliberative bridge (`qm_gr_qualia_scenario_review.md` §2, §3 #9–#11).

On independent blinded calibration trials ([`laboratory_and_space_tests.md`](../sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) §10), fit local report means $e_i(h, b) = \mathbb{E}[r_i \mid h, b]$ and dyadic ballot mean $d(a, b') = \mathbb{E}[D \mid r_A = a, r_B = b']$, and define $p_i = \frac{1}{4}\sum_{h,b} h b\,e_i(h, b)$, $j = \frac{1}{4}\sum_{a,b'} a b'\,d(a, b')$, and $W = j p_A p_B$. Factoring the joint law into the product of the apparatus correlation, $(1 + r_A e_A)/2$, $(1 + r_B e_B)/2$, and $(1 + D d)/2$ **requires two explicit conditional-independence and channel-transfer conditions** (`AB-PHYS-13`):

1. **Conditionally independent local report errors given the stimuli:** $P(r_A, r_B \mid h_A, b_A, h_B, b_B, \ell_A, \ell_B, k_A, k_B, x, y) = P(r_A \mid h_A, b_A)\,P(r_B \mid h_B, b_B)$. *Counterexample when omitted:* if both participants share a hidden fair sign $Z \in \{\pm 1\}$ and report $r_i = Z \ell_i k_i = Z h_i b_i$ with ballot $D = r_A r_B$, separate individual calibrations give $e_i(h, b) = 0 \implies p_A = p_B = 0$ (predicting $W E_{xy} = 0$), yet the shared sign cancels on paired trials ($Z^2 = 1$) and yields $M_{xy} = E_{xy} \ne 0$!
2. **Ballot sufficiency and calibration-to-test invariance:** $P(D \mid r_A, r_B, h_A, b_A, h_B, b_B, \ell_A, \ell_B, k_A, k_B, x, y) = P_{\mathrm{cal}}(D \mid r_A, r_B)$, so the ballot depends only on the two locked reports $(r_A, r_B)$ with zero residual effect of true pad types $(z_A, z_B)$ or settings within report cells, and transfers unchanged from calibration to test.
3. **Held-out paired-trial diagnostic:** Check empirical conditional covariance $\operatorname{Cov}(r_A, r_B \mid h_A, b_A, h_B, b_B) = 0$ across all $16$ `(h_A, b_A, h_B, b_B)` cells (which equals $\pm 1$ on the shared-sign countermodel versus $0$ under conditional independence in `verify_pad_channel_and_matched_movie`) and check within-`(r_A, r_B)`-cell residual dependence of $D$ on $(z_A, z_B)$ on held-out paired trials.

Under those stated conditions, demodulating by $\ell_A \ell_B$ cancels fixed response biases and single-pad main effects:

$$
M_{xy} = \mathbb{E}[\ell_A \ell_B D \mid x, y] = W\, E_{xy}, \qquad
C_D = M_{00} + M_{01} + M_{10} - M_{11} = 2\sqrt{2}\, W V \cos(\delta - \delta_*).
$$

With illustrative rational calibration $p_A = p_B = 47/50 = 0.94$ ($e_i = 0.94 h b + 0.03 h + 0.02 b$), $j = 24/25 = 0.96$ ($d = 0.02 + 0.96 a b'$), and $V = 49/50 = 0.98$, we have $W = \frac{13254}{15625} = 0.848256$ and $W V = \frac{324723}{390625} = 0.83129088$. Notice the distinction between the **general Bell-local ceiling** $|C_D| \le 2|W| = \frac{26508}{15625} = \mathbf{1.696512}$ (attained by sending one common fair sign $\Lambda \in \{\pm 1\}$ to both instruments for every setting so all four $E_{xy} = 1$ and raw $S_k = 2$) and the **specific noisy equatorial rotor** $2 W V = \frac{649446}{390625} \approx \mathbf{1.662582}$ (at $V = 49/50$, raw $S_k = 1.96$):

| Model, bound, or selective replacement | Exact algebraic contrast $C_D$ | Decimal value | Cell pattern $(M_{00}, M_{01}, M_{10}, M_{11})$ and diagnostic |
| --- | --- | ---: | --- |
| **Full protocol (QM + curved clock $G$ + two-role pad)** | $2\sqrt{2}\,W V = \dfrac{649446\sqrt{2}}{390625}$ | `2.351246` | $c_*(+, +, +, -)$ with $c_* = W V / \sqrt{2} \approx 0.587811$; raw $S_k = 2\sqrt{2}V \approx 2.771859 > 2$. |
| **General Bell-local ceiling (noiseless common-sign source)** | $2\,W = \dfrac{26508}{15625}$ | `1.696512` | $(W, W, W, W)$ with $E_{xy} = 1$ and raw $S_k = 2$; bounds every setting-independent local source under the calibrated channel. |
| **Ablation 1 — Specific noisy shared equatorial rotor ($V = 49/50$)** | $2\,W V = \dfrac{649446}{390625}$ | `1.662582` | $(W V / 2)(+, +, +, -)$ with cell magnitude `0.415645`; raw $S_k = 1.96 < 2$. |
| **Ablation 2 — GR curved clock $G$ replaced by flat clock $F$** | $0$ | `0.000000` | $c_*(+, -, -, -)$: non-zero cells cancel in $C_D$ because $\delta_F - \delta_* = -25\pi/2$ (potential-lapse rival $G_N$ gives `-1.460355`). |
| **Ablation 3 — Adjectival (resting-hue) sensitivity removed** | $0$ | `0.000000` | $(0, 0, 0, 0)$: $e_i^M(b)$ averages over $h$, so $p_i = 0$ in **every cell** while raw $S_k \approx 2.771859$ persists; hue-reversal test fails. |
| **Ablation 4 — Adverbial (signed-transfer) sensitivity removed** | $0$ | `0.000000` | $(0, 0, 0, 0)$: $e_i^Q(h)$ averages over $b$, so $p_i = 0$ in **every cell** while raw $S_k \approx 2.771859$ persists; counterphase-movie test fails. |

### 4.2 Protocol Controls `P1`, `L1`–`L8`, and Living Decision Minimax Floors

Stage III embeds the complementary laboratory controls from [`laboratory_and_space_tests.md`](../sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) and [`qm_gr_qualia_scenario_review.md`](../sources/qualia_qm_gr_probe/qm_gr_qualia_scenario_review.md):

- **Pre-readout joint forecast law (`P1` + `L4`):** On the eight-packet binary carrier $(p, g, c) \in \{0, 1\}^3$ (preparation phase $\pi p$ given to $A$, calibrated geometry/storage phase $\pi g$ given to $B$, actuator swap $c$), delayed readout $K \in \{\pm 1\}$ satisfies $\mathbb{E}[K \mid p, g, c] = v(-1)^{p \oplus g}$ with $v = V \cos \epsilon$, scored target $J = (-1)^c K$, and favoured sign $S = (-1)^{p \oplus g \oplus c}$. Under outcome blinding and conditional independence of committed choice $D \in \{\pm 1\}$ and $K$ given $(p, g, c)$:
  $$
  P(D = J) = \frac{1 + v C}{2}, \qquad C = \mathbb{E}[D S].
  $$
  At $V = 9/10, \epsilon = 0$ and choice accuracy $r = P(D = S) = 9/10$ ($C = 2r - 1 = 4/5$), exact rational summation yields $P(D = J) = 43/50 = 0.86$. Complete clock dephasing ($v = 0$) reduces every outcome-blind policy to $1/2$, and omitting any one fair bit from all accessible channels reduces every one of the $16$ deterministic two-bit policies to exact success $1/2$. A tabletop phase shifter calibrates the readout and decision channel without constituting a measurement of gravitational curvature.
- **Retained-presentation minima (`L7`):** Let $q(p, g, c) = p \oplus g \oplus c$ denote the present recommendation. Packets $000$ and $110$ share $q = 0$, yet applying the single-input reset $p := 0$ maps them to $000$ ($q = 0$) and $010$ ($q = 1$).
  - *Lower-bound specification (`L7` retention):* For the **task** of exact deterministic evaluation of $q$ both now and after any sequence of permitted coordinate-reset operations from menu $\mathcal{M}$ with zero fresh external queries, within the **comparison class** of deterministic finite summaries $m : \{0, 1\}^3 \to \Sigma$ equipped with decoder $d : \Sigma \to \{0, 1\}$ and composable updaters $U_a : \Sigma \to \Sigma$, priced by **cost measure** retained alphabet cardinality $|\operatorname{im}(m)|$, exact observation-signature partitioning forces minima of **$2$** for $\mathcal{M} = \varnothing$ (attained by $q$), **$4$** for $\mathcal{M} = \{p := 0\}$ (attained by $(q, g \oplus c)$), and **$8$** for $\mathcal{M} = \{p := 0, g := 0, c := 0\}$ (attained by $(p, g, c)$).
- **Sensorimotor, posture, reciprocity, ledger & transfer controls (`L1`–`L3`, `L5`–`L6`, `L8`):** `L1` logs five distinct colour fields (source code, received spectrum, private appearance match, inferred source code, chosen action); `L2` tests active pad probing against yoked visual replay plus an explicit rule-informed arm; `L3` counterbalances free standing, supported standing, and sitting with matched optics and effort without relabelling posture effects as gravitational qualia (`qm_gr_qualia_scenario_review.md` §3 #6, §6); `L5` compares a live partner against a fixed recording, adaptive software, and a matched one-way factual update; `L6` removes and restores a specific shared-ledger calibration link; and `L8` tests held-out phase/colour mappings.
- **Living Decision branch-uncertainty floors ([`paper.md`](../sources/gerunds_reunion_astra/paper.md) §5, [`replay.py`](../sources/gerunds_reunion_astra/code/python/replay.py)):** When Bob's clock offset $\delta \in \{0, 1\}$ is uncalibrated and no prior over branches is supplied, optimizing the worst-case issued-trial success over all two-outcome qubit POVMs $(I \pm M)/2$ on the crew's half of $|\Phi^+\rangle$ (against $A_0 = Z, A_1 = X$ and Bob's $B_y = (3Z \pm 4X)/5$, which score $17/20$ versus $3/4$ local ceiling on late trials) yields post-cue minimax floors of **$11/16$** at $x = 0$ (mixing constant zero with weight $3/8$ and $Z$ with weight $5/8$) and **$13/18$** at $x = 1$ (mixing constant zero with weight $4/9$ and $X$ with weight $5/9$), giving cue-specific uniform average **$203/288$** across all four cue-to-branch maps versus **$23/32$** against a single common unknown offset before the cue.

### 4.3 Sealed Self-Report Testimony (`DER-16571`)

To evaluate experiential attributions such as *"I felt unsure whether the partner station had the cue at the latch"* without conflating operational ambiguity flags with first-person testimony, Stage III incorporates the four-row protocol of `DER-16571` ([`EncounterTestimony.lean`](../../../lean4/Reasoning/EncounterTestimony.lean), [`tally_and_experience.md`](../sources/gerunds_reunion_astra/docs/tally_and_experience.md)):

- Participant $A$ presses a dedicated uncertainty key and **seals her answer before opening the post-trial review packet**, then confirms speaker identity, target latch event, and readback (`account_controls`; `.cannotTell` and `.noticedLater` remain `none`).
- Across four stipulated histories sharing coarse packet $F$ (green cue, latch timestamp, two marks) and refined by pretrial pulse bit $S \in \{0, 1\}$, adding $S$ resolves delivery ambiguity (`adding_pulse_identifies_delivery`, `flag_changes_on_same_trial`), yet `proxy_disagrees` shows that **every predetermined function of $(F, S)$ disagrees with at least one sealed answer**, whereas appending the sealed answer recovers all four histories (`sharing_answer_recovers`).

---

## 5. Stage IV: Phenomenal Boundary, Pointwise Pullback & Word Revision

### 5.1 Revising the Word `"glowed"` (Not Physical Bodily Withdrawal)

Alongside the colour pad in booth $O$, Stage IV presents the pink-square edge display of [`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §§1, 6 (audited under [`antibody_catalog.md`](antibody_catalog.md) `AB-PHEN-01`):

- On first inspection, the participant utters or selects a descriptive token such as `"The pink squares glowed a little bit."` On renewed visual exploration of the rim contrast, the participant may **withdraw the word `"glowed"`** in favour of `"haloed"` (or select `"keep my first answer"` / `"neither"`).
- **Critical semantic boundary (Fugu Prompt 4 antibody):** `"The pink edge made me withdraw 'glowed'"` denotes **revising a linguistic description tested for fit against an edge appearance**, strictly **not** a physical motor withdrawal of the hand or body from a stimulus.
- **Randomized edge-reprobing control ([`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §6):** Hold the first display fixed, record the initial word, and independently randomize (i) the second rim profile, (ii) the candidate caption, and (iii) live visual access to the edge versus occluded caption replay, retaining every randomized trial without postselecting on the first word. Looking again ($\omega_1$, where boundary contrast and candidate word co-occur) separates operationally from reading back the stored sentence alone ($\omega_2$, where the discarded boundary profile leaves the fit residual undefined; [`chalmers_no_zombie.md`](../sources/chalmers_v1/chalmers_no_zombie.md) §2).

### 5.2 Pointwise Pullback $U \times_X V$, Strict Mirroring (`SM`), and the Presence-Premise Boundary

Let $U$ be the space of complete physical histories on the agreed terms (including the three-qubit chain, relativistic worldlines, spacelike Bell outcomes, pad trajectories, neural dynamics, and spoken revisions), $V$ the space of phenomenal characterizations with independently specified experiential-absence subset $V_0 \subset V$, and $X$ a shared relational stalk with maps $r : U \to X$ and $s : V \to X$ ([`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §5, [`chalmers_no_zombie.md`](../sources/chalmers_v1/chalmers_no_zombie.md) §1):

$$
U \times_X V := \bigl\{(u, v) \in U \times V : r(u) = s(v)\bigr\}.
$$

- **Pointwise exclusion (`Proposition 1`):** At a fixed physical history $u = Q(w)$ whose lived realization $(u, v_1)$ with $v_1 \in V \setminus V_0$ inhabits $U \times_X V$ ($r(u) = s(v_1)$), an experience-free counterpart over $u$ is excluded in $U \times_X V$ if and only if $r(u) \notin s(V_0)$ (equivalently $s^{-1}(r(u)) \cap V_0 = \varnothing$). Across a history class $W$, no physical fiber contains both a present ($Z_1$) and an absent ($Z_0$) occasion if and only if $Q(Z_0) \cap Q(Z_1) = \varnothing$, which is equivalent to the existence of a binary indicator on $\operatorname{im}(Q)$ recovering $E$. Shifting an observable by a constant multiple of the identity ($K_j \mapsto K_j + 2I$) preserves expectation differences while making all values positive, illustrating why experiential absence $V_0$ requires independent specification rather than reading zero off an arbitrary numerical scale.
- **Order-theoretic Strict Mirroring (`SM`) versus weak monotonicity ([`UnifiedPullbackObstruction.lean`](../lean4/UnifiedPullbackObstruction.lean), [`self_awareness_revision_audit.py`](../code/python/self_awareness_revision_audit.py)):** Record a physical rim-brightness rating $v(p)$ on a fixed scale across occasions, and obtain an extra comparison trial $c$ satisfying strict empirical inequality $v(c) < v(O)$ (withdrawing `"glowed"` does not supply $v(c) < v(O)$ on its own, and silent seeing with no recorded rating neither triggers nor violates the antecedent: `no report` $\not\Rightarrow$ `no experience`). Map occasions into a phenomenal order $Q_\bot$ with adjoined least element $\bot$ (no edge appearance). Under **Strict Mirroring**,
  $$
  v(p) < v(q) \implies \phi(p) <_Q \phi(q),
  $$
  the datum $v(c) < v(O)$ implies $\phi(c) <_Q \phi(O)$, which excludes $\phi(O) = \bot$ because nothing lies strictly below $\bot$. Replacing strictness by weak monotonicity ($v(p) \le v(q) \implies \phi(p) \le_Q \phi(q)$) permits the constant-dark assignment $\phi \equiv \bot$.
- **Licensing boundary:** An automatic comparator can also output $v(c) < v(O)$, and a complete physical duplicate $D$ shares every physical and functional organization of $u$. Licensing `SM` at $O$ via `"this correction was present to me"` secures $\phi(O) \ne \bot$ conditional on first-person acquaintance, while duplicating the spoken assertion in $D$ does not by itself derive that bridge from physical measurements alone.

### 5.3 Proposition 2 Dark-Copy Extension $U \times \{0, 1\}$, Bijective Redescription & Non-Collapse (`GR-N2-GATE0`)

- **Dark-copy product model (`Proposition 2`, [`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §7):** For any nonempty physical state/history set $U$ and any family of deterministic or stochastic physical interventions $T$, lift states to $U \times \{0, 1\}$, read all physical observables from the first coordinate, and lift interventions by $(u, e) \mapsto (T(u), e)$. By induction over protocol steps, every joint physical distribution—including Stage I's $(2 + \sqrt{2})/4 \to 1$ clock gain, Stage II's $(5 + \sqrt{2})/8$ GHZ Bell score and $(9 + 3\sqrt{2})/16$ loop discrimination, Stage III's $C_D \approx 2.351246$ crossover, and Stage IV's `"glowed"` $\mapsto$ `"haloed"` revision—is **identical** on the $e = 0$ and $e = 1$ copies. Excluding $(u, 0)$ therefore requires a constitutive or modal bridge constraining $U \times_X V$, not an additional physical detector.
- **Bijective phenomenal redescription (`NT` / [`task2_answer.md`](../sources/qualia_qm_gr_probe/task2_answer.md)) and relational binding (`GR-BIND`):** For any bijection $f$ on episode labels $E' = f(E)$ (minimal non-trivial carrier $|E| = 2$), pushing the episode law forward by $f$ and composing the report/ballot kernel with $f^{-1}$ leaves $P(k_A, k_B, r_A, r_B, D \mid s)$ unchanged. This `NT` bijective relabelling invariance (which permutes private character labels while preserving order and relational tuple incidence such as $\{(\text{red}, \text{circle}), (\text{green}, \text{square})\}$) is distinct from Proposition 2's $U \times \{0, 1\}$ dark-copy extension (which adjoins an experience-absent branch $e = 0$); neither construction derives the other, and unexperienced relational tables also preserve tuple incidence without establishing phenomenal acquaintance. Stage III's two zero-contrast perceptual ablations remove functional sensitivities rather than testing a pure vocabulary relabelling between `"has redness"` and `"senses redly"`, and model exclusion of an extra variable does not establish eliminativist denial of experience.
- **Non-collapse audit (`GR-N2-GATE0`):** Sharing the abstract grammar of perspectival projection obstructions (report-fiber collisions $q(h_1) = q(h_2)$ with $g(h_1) \ne g(h_2)$, non-commuting local contexts, path-dependent holonomies, and strict-order non-collapse) **does not make quantum mechanics, general relativity, dyadic deliberation, and phenomenal experience isomorphic**; discrete classical parity cycles carry neither Riemann curvature nor Bell nonlocality. Each stage requires explicit domain-specific terms: Hilbert amplitudes and the Born rule in Stage II (absent in classical automata), Lorentzian metric lapse laws in Stage I (underdetermined by bare signal counts), compositional memory and authorization protocols in Stage III, and a constitutive or acquaintance-licensed stalk condition on $X$ in Stage IV.

---

## 6. Executable Verification & Artifact Summary

Run the zero-float exact rational and algebraic verifier over `fractions.Fraction`, `QSqrt2`, and `QSqrt2I`:

```powershell
py -3.12 experiments/chalmers/code/python/unified_ghz_bell_probe.py -v
```

- **Executable companion:** [`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py)
- **Machine receipt:** [`unified_ghz_bell_probe_receipt.json`](../evidence/unified_ghz_bell_probe_receipt.json)

### Four-Point Claim Hygiene Summary

1. **What this artifact supports:** Within the declared physical, algebraic, and finite protocol models, one four-stage experimental architecture coherently links Schwarzschild proper-time scheduling and hidden-cut Breidbart decoding ($3/4 < (2 + \sqrt{2})/4 < 1$), nonclassical GHZ parity separation at $\tau = 4$ ($P_Q = (5 + \sqrt{2})/8 > 3/4 = P_L$ under spacelike local readouts, contrasted with exact classical mimicry under a sequential $A \to B \to C$ travelling probe), phase-reference-free two-copy triangle discrimination ($(9 + 3\sqrt{2})/16$), demodulated dyadic colour-pad crossover ($C_D = 2\sqrt{2}\,W V \cos(\delta - \delta_*)$ across four selective replacements), retained-record minima $(2, 4, 8)$, sealed testimony separation (`DER-16571`), and the exact formal boundary between Strict Mirroring (`SM`) and Proposition 2's $U \times \{0, 1\}$ dark-copy lift.
2. **What this artifact does not support:** It does not report performed human-participant trials or relativistic spaceflight measurements, does not derive quantum amplitudes or Lorentzian curvature from bare finite records without supplied physical terms, does not treat communicating human ballots as a loophole-free Bell test, and does not refute Chalmers's modal zombie premise from physical or functional predictions alone without an additional constitutive or necessary bridge on $X$.
3. **Narrowest defensible claim:** On the stated model terms and checked in exact zero-float arithmetic over $\mathbb{Q}$ and $\mathbb{Q}(\sqrt{2}, i)$, adding one diagonal observable $D = (Z - X)/\sqrt{2}$ under spacelike local readouts breaks the 3,584-case X/Z stabilizer classical equivalence at the $\tau = 4$ GHZ cut ($P_Q = (5 + \sqrt{2})/8$ versus $P_L \le 3/4$), while sequential probe signaling, flat-clock or rotor replacements, single-role pad reductions, weak-monotonicity lifts, and $U \times \{0, 1\}$ product extensions each exhibit explicit, testable algebraic signatures or invariance boundaries.
4. **Next test needed:** Execute a calibrated tabletop pilot of Stage II (spacelike three-qubit GHZ readout with zero postselection) coupled to Stage III/IV's buffered two-booth active colour-pad and randomized rim-reprobing protocol (`L2`/`L7`/`L9` + `DER-16571` sealed key) using preregistered parameter tolerances before any weak-field optical-clock (`P1`) integration.
