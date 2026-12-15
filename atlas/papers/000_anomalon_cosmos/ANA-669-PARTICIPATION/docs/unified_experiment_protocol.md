# Unified Four-Stage Experimental Protocol: Relativistic Clocks, Nonclassical Subsystems, Dyadic Crossover, and the Phenomenal Boundary

**AuthorityEffect:** None. This document specifies a unified conditional mathematical and experimental protocol on declared `Terms`. Zero human-participant observations or spaceflight deployments are reported here as performed trials; executable checks verify exact algebraic and finite models on their stated terms.

---

## 1. Main End-to-End Experiment & Companion Trial Arms

This specification organizes `experiments/ana_000_to_chalmers/` around **one primary end-to-end causal experiment** on a single prepared quantum pair per trial, paired with **companion studies** logged on the same five-phase record schema without postselection:

### 1.1 Main End-to-End Causal Experiment (`M-ORB-PAD`: Orbital Clock Pair $\to$ Quantum Phase $\to$ Four-Case Matched-Movie Pad $\to$ Pre-Push Prediction, Ballot & Sealed Account)

1. **Differential proper time shifts an entangled quantum phase (§2.3):** Two spin-clock memories $(Q_A, Q_B)$ on thrust-free equatorial circular Schwarzschild geodesics ($r_A = 16m, r_B = 8m > r_{\mathrm{ISCO}} = 6m$, referenced to polar beacon $O$ at $r_0 = 10^5 m$) accumulate differential proper time $\Delta\tau = T G$ across one common beacon gate $T$, imprinting relative spin phase $\delta = \omega T G$ (`G > G_N > F`).
2. **Pairwise spacelike spin latches with archived independent fair fallback and outcome-independent loss terms (§4.1):** Fresh independent analyzer settings $(x, y) \in \{0, 1\}^2$ at $(Q_A, Q_B)$ latch spacelike outcomes $(k_A, k_B) \in \{\pm 1\}^2$. Restoring `L9` ([`laboratory_and_space_tests.md`](../sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) line 160), a missed heralded click ($I_i = 0$) assigns a **prespecified local independent fair sign** $\xi_i \in \{\pm 1\}$ ($\mathbb{E}[\xi_i] = 0$) and logs the loss so every issued slot stays in the denominator without introducing the $+2(1 - \eta)^2 W$ flat-clock offset of deterministic `+1` fallback (`AB-PHYS-14`), yielding $E_{\mathrm{rec}}^{\mathrm{fair}}(x, y) = \mathbb{E}[I_A I_B K_A K_B \mid x, y] = \eta_A \eta_B E_{\mathrm{ideal}}(x, y)$ when $(I_A, I_B)$ are mutually independent, setting-independent, **and jointly independent of $(K_A, K_B, x, y)$** (`AB-PHYS-15`).
3. **Four-case matched-movie pad exploration, pre-push change prediction, ballot & sealed account at $O$ (§4.1):** Buffered packets $(k_A, k_B)$ meet independent fair switches $(\ell_i, h_i) \in \{\pm 1\}^2$ and an **independently randomized first probe direction** $d_i \in \{\pm 1\}$ (`u^{(d)} = (0, d, 0, -d, 0)`) in two isolated booths at $O$ to set $z_i = \ell_i k_i$ and $b_i = h_i z_i$ on $c_i(u) = h_i H + b_i L u$ (`H = 3, L = 1`). Randomizing $(h_i, b_i, d_i) \in \{\pm 1\}^3$ (`8` cases) retains **both counterphase matched-movie pairs** (`(3h, 3h+1, 3h, 3h-1, 3h)` for $bd = +1$; `(3h, 3h-1, 3h, 3h+1, 3h)` for $bd = -1$) while closing the $b = d$ motor-memory shortcut (`AB-PHYS-14`). Before pushing $u = +1$, the participant predicts $\operatorname{sgn}(c_i(+1) - c_i(0)) = b_i \in \{\pm 1\}$: movement-only scores **`1/2`**, frames-only scores **`1/2`**, and joint $d_i \operatorname{sgn}(c_{i,2} - c_{i,1})$ scores **`1`** (`four_case_matched_movie_separates_joint_from_motor_and_frames`). Participants then lock $r_i \in \{\pm 1\}$, exchange only $(r_A, r_B)$ to cast one binding `SAME`/`DIFFERENT` ballot $D \in \{\pm 1\}$, and record a **separate pre-review sealed first-person account** (`DER-16571`).
4. **Three operational facts and one sealed account separated per `M-ORB-PAD` trial:**
   - **Record 1 — Pre-push acting prediction ($\hat{b}_i$):** Invariant across clock models (`1` joint vs `1/2` motor-only and `1/2` frames-only), since each local spin $k_i$ is fair under $P(k_A, k_B \mid x, y) = \frac{1}{4}[1 + k_A k_B V \cos(\alpha_x - \beta_y - \delta)]$.
   - **Record 2 — Raw ballot vs. ledger-joined contrast ($D$ vs $C_D$):** Under illustrative tables ($e_i = 0.94 h b + 0.03 h + 0.02 b$, $d = 0.02 + 0.96 a b'$), **$P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$ at every gravitational phase $\delta$** (`raw_ballot_same_51_100_hides_phase`) because $(\ell_A, \ell_B)$ hide the correlation ($\mathbb{E}[r_A r_B] = 0$, leaving $d_0 = 1/50$). Joining $D$ to $\ell_A \ell_B$ yields $C_D(\eta_A, \eta_B) = \eta_A \eta_B \cdot 2\sqrt{2}\,W V \cos(\delta - \delta_*)$ (`2.351246 * η_A η_B` on curved $G$, `1.904509 > 2|W| = 1.696512` at $\eta = 9/10$, `-1.460355 * η_A η_B` on $G_N$, **`0`** on flat $F$, vs `<= 2|W|` for all setting-independent Bell-local sources).
   - **Record 3 — Sealed first-person account (`DER-16571`):** Locally invariant in single-booth stimulus distribution across $\delta$ and invariant on public marginals under `Prop. 2` ($U \times \{0, 1\}$) and `NT` bijections (`proxy_disagrees` / `sharing_answer_recovers`).

### 1.2 Companion Studies & Explicit Copy-Lineage Accounting

Incompatible arms never share a physical copy: on $A\text{--}B\text{--}C$ at $\tau = 4$, setting $(x, y) = (0, 0)$ (`Z_A, Z_B, X_C`) produces identical outcome probabilities (`1/4` on `000, 001, 110, 111`) and **identical normalized post-measurement density matrices** across $s \in \{0, 1\}$ ([`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean) `ghz_zzx_setting_erases_cue_sign`, [`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py) `verify_tau4_zzx_postmeasurement_erasure`), leaving zero cue bias (`1/2` ceiling) at $\tau \in \{5, 7\}$:

| Trial Arm ID | Role | Freshly Prepared Copy per Trial | Upstream Input Driving Action | Terminal Readouts & Why Copies Stay Separate |
| --- | --- | --- | --- | --- |
| **`M-ORB-PAD` (Main)** | End-to-end GR $\to$ QM $\to$ Action/Pad | One entangled orbital spin pair $(Q_A, Q_B)$ at $(16m, 8m)$ | Beacon gate $T$, spacelike $(x, y)$, switches $(\ell_i, h_i, d_i)$ | Spacelike $(k_A, k_B)$ (fair fallback $\xi_i$, outcome-indep. loss) drive pads $c_i(u)$, 4-case prediction ($\hat{b}_i$: `1` vs `1/2` motor / `1/2` frames), raw ballot $P(D=\mathrm{SAME}\mid x,y,\delta) = 51/100$, ledger-joined $C_D = \eta_A\eta_B \cdot 2\sqrt{2}WV\cos(\delta-\delta_*)$, and sealed testimony. |
| **`C-CHAIN-GHZ` (Companion)** | $\tau = 4$ GHZ non-Clifford test (§3.2) | Fresh $A\text{--}B\text{--}C$ chain swapped with $|\psi_s\rangle$ at $\tau = 0$, halted at $\tau = 4$ | Outer emission gap $\Delta\tau_{\mathrm{out}} = 6$, spacelike $(x, y)$; $s$ routed only to $O$ | Destructive spacelike $(Z, D)_A \times (Z, X)_B \times X_C$ latches $(a, b, c)$ with bit-`0` fallback (`0 -> +1`; $P_Q(\eta=1) = (5+\sqrt{2})/8 \approx 0.801777 > 3/4$ ideal; $0.739780 < 3/4$ at $\eta = 9/10$, violation above $\eta_* \approx 91.82\%$); $(0,0)$ erases $s$, terminating copy at $\tau = 4$. |
| **`C-CHAIN-CUT` (Companion)** | $\tau \in \{5, 7\}$ hidden-cut decoding (§2.4) | Fresh $A\text{--}B\text{--}C$ chain evolved unmeasured past $\tau = 4$, paused at $\tau \in \{5, 7\}$ | Fair cue $s$, probe bit $q$, cut $t \in \{5, 7\}$ (revealed vs hidden) | Decodes $s \oplus q$ on $B$ (`3/4 < (2+\sqrt{2})/4 < 1`, $I(t; s) = 0$) using unmeasured chain evolution through $\tau = 5$ or $\tau = 7$. |
| **`C-LOOP-RING` (Companion)** | Clock-loop & 5-spin benchmarks (§3.4) | Fresh $6$- or $12$-qubit loop state ($H_0$ vs $H_\pi$) or $5$-qubit Ising ring $\rho$ | Loop phase $\Phi \in \{0, \pi\}$ or Ising duration $t_* = \pi/(4|J|)$ | Local number-conserving POVMs ($5/8$ at $1$ copy; $(9+3\sqrt{2})/16$ across $19$ sectors at $2$ copies) or $15$-observable expectations ($K_j = -1$, $r^3+r=1$). |
| **`C-REUNION` (Companion)** | Case M, Living Decision & `P1/L7` (§4.2) | Fresh $|\Phi^+\rangle$ pair (with/without $\delta \in \{0,1\}$ offset) or $8$-packet $(p, g, c)$ | Crew/Bob cues, pretrial offset pulses, reset menu $\mathcal{M}$ | Case M win rate $17/20 > 3/4$, minimax floors ($11/16, 13/18, 203/288, 23/32$), $P(D=J) = 43/50$, and `L7` retention $(2, 4, 8)$. |
| **`C-RIM-FRESH` (Companion)** | Pink-rim word revision & freshness (§5.1) | Independently randomized two-look rim display & $[o_0, o_0]$ vs $[o_0, o_1]$ schedule | Randomized second rim, caption, live vs occluded access, boundary gap | Lexical revision (`"glowed"` $\mapsto$ `"haloed"`), ordered rim ratings $v(c) < v(O)$ (`SM` vs `WM`), occurrence count (`1` vs `2`), and sealed first-person account. |

### Shared Five-Phase Record Schema

| Phase | Site and causal constraint | Recorded fields on agreed `Terms` |
| --- | --- | --- |
| **0. Calibration & freeze** | Pre-trial survey across apparatus sites & $O$ | Trial arm ID, metric/worldline parameters, pretrial clock-offset pulses (`DER-16570`), accelerometer bounds, analyzer axes, held-out paired report calibration, fallback rules, scoring rules. |
| **1. Preparation & evolution** | Designated copy for active arm | Copy UUID, emission/reception timestamps in declared charts, local $\Delta\tau_i$, cue/herald flags, scheduled gate boundary. |
| **2. Spacelike readout** | Pairwise spacelike local windows (`M-ORB-PAD`, `C-CHAIN-GHZ`, `C-REUNION`) | Fresh local settings $(x, y)$, latched outcomes $(k_A, k_B)$ or $(a, b, c)$ with predeclared fallback bits, local timestamps certifying spacelike isolation. |
| **3. Active probing & sealed report** | Common future station $O \in \bigcap_i J^+(\text{latch}_i)$ | Delivered upstream inputs, switches $(\ell_i, h_i, d_i)$, pad traces $u(t)$, **4-case pre-push prediction $\hat{b}_i$**, locked $(r_A, r_B)$, ballot $D$, word-revision tokens, **sealed pre-review testimony** (`DER-16571`). |
| **4. Unsealing & held-out audit** | Post-commitment audit at $O$ | Arm-scoped join, Bell diagnostic, demodulated contrast $C_D$ with held-out paired-error covariance check, reset/fault transfer checks, confirmed testimony readback. |

---

## 2. Stage I: Relativistic Proper-Time Schedule & Hidden-Cut Clock Decoding

### 2.1 Three-Qubit Chain Schedule & Static Schwarzschild Lapse Ratio $2/3$

Persistent $A, B, C$ start in $|000\rangle$; at $\tau = 0$, incoming $|\psi_s\rangle = (|0\rangle + (-1)^s|1\rangle)/\sqrt{2}$ ($s \in \{0, 1\}$ fair) swaps into $A$ (`Z` counts $(1/2, 1/2)$ vs Hadamard `(1, 0)/(0, 1)`, `QM-020`; [`correction_carriers.md`](correction_carriers.md)). With $F = \mathrm{CNOT}_{B \to A}\mathrm{CNOT}_{B \to C}$ ([`correction_carriers.py`](../code/python/correction_carriers.py)):

| Network proper tick $\tau$ | $1$ | $3$ | $5$ | $7$ | $9$ | $11$ |
| --- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Scheduled local unitary** | $\mathrm{SWAP}_{AB}$ | $F$ | $F$ | $H_B$ | $F$ | $H_A H_B H_C$ |
| **Chain state after gate** | $|0\rangle|\psi_s\rangle|0\rangle$ | $\frac{|000\rangle + (-1)^s|111\rangle}{\sqrt{2}}$ | $|0\rangle|\psi_s\rangle|0\rangle$ | $|0\rangle|s\rangle|0\rangle$ | $|s, s, s\rangle$ | $|\psi_s\rangle^{\otimes 3}$ |

Under static Schwarzschild radius $r_s = 2GM/c^2 = L$ ($c = L = 1$; [`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §4), static chain $r_{\mathrm{in}} = 4L/3$ ($N_{\mathrm{in}} = \sqrt{1 - 3/4} = 1/2$) and emitter $r_{\mathrm{out}} = 16L/7$ ($N_{\mathrm{out}} = \sqrt{1 - 7/16} = 3/4$) satisfy $\Delta\tau_{\mathrm{in}} = \frac{2}{3}\Delta\tau_{\mathrm{out}}$ across equal $\Delta t$ null routes:

| Outer proper gap $\Delta\tau_{\mathrm{out}}$ | Metric term ($r_s/L$) | Inner proper gap $\tau$ | Smallest carrier at readout | Smallest fixed carrier across cuts $\le \tau$ | Smallest reset set forcing $1/2$ |
| ---: | :---: | ---: | :---: | :---: | :---: |
| $3$ | $1$ (curved) | $2$ | $B$ | $AB$ | $B$ |
| $6$ | $1$ (curved) | $4$ | $ABC$ | $ABC$ | $A$ or $B$ or $C$ |
| $18$ | $1$ (curved) | $12$ | $A$ or $B$ or $C$ | $ABC$ | $ABC$ |
| $6$ | $0$ (flat Minkowski control) | $6$ | $B$ | $ABC$ | $B$ |
| $12$ | $1$ (curved) | $8$ | $B$ | $ABC$ | $B$ |

- **Carrier cardinality lower bound:** *Task:* zero-error recovery of $s \oplus q$ across all four fair $(s, q) \in \{0, 1\}^2$; *Comparison class:* subsets $M \subseteq \{A, B, C\}$ via $X/Z$ CNOT ports onto $|\psi_q\rangle$ or reduced $\rho_M(s)$; *Cost measure:* $|M|$. Exact minima at $\tau \in \{2, 4, 12\}$ are $(1, 3, 1)$ at readout and $(2, 3, 3)$ across all intervening pulse cuts.
- **Optical `B1` & static hover bound (`GR-04`):** At $r_U = 100r_s/19$ ($N_U = 9/10$) and $r_L = 16r_s/7$ ($N_L = 3/4$), $N_L/N_U = 5/6$ shifts $540\,\mathrm{nm} \to 648\,\mathrm{nm}$ ([`laboratory_and_space_tests.md`](../sources/gerunds_reunion_astra/docs/laboratory_and_space_tests.md) `#b1`). *Task:* realize stationary lapse ratio $R > 1$; *Comparison class:* static radial pairs with $a(\ell) \le a_{\max}$; *Cost:* proper slice distance $D_1 = \int dr/N(r) \ge c^2 \ln(R)/a_{\max}$ ([`derivations.md`](../sources/gerunds_reunion_astra/docs/derivations.md)).

### 2.2 Coordinate Chart Invariance: Static $t$ versus Rescaled $u = (r/L)t$

In $u = (r/L)t$ with metric and worldlines held fixed ([`correction_carriers.py`](../code/python/correction_carriers.py)), local rate per $u$ is $N(r)/(r/L)$ and null reception intervals scale by $r_{\mathrm{in}}/r_{\mathrm{out}} = 7/12$. At $\Delta\tau_{\mathrm{out}} = 6$ ($r_s = L$), $(\Delta t_{\mathrm{emit}}, \Delta t_{\mathrm{recv}}) = (8, 8)$ maps to $(\Delta u_{\mathrm{emit}}, \Delta u_{\mathrm{recv}}) = (128/7, 32/3)$, whose product with rate $(1/2)/(4/3) = 3/8$ recovers identical $\tau = 4$ and carrier $ABC$. Omitting $r_s$ collides curved $\tau = 4$ with flat $\tau = 6$; smooth chart relabelling is distinct from $[X_B, Z_B] \ne 0$, and biology runs at unit local proper rate (`AB-PHYS-06`).

### 2.3 Circular-Orbit Geodesic Variant & Calibrated Rival Clock Models

To remove thrust along the sensing orbits ([`task2_answer.md`](../sources/qualia_qm_gr_probe/task2_answer.md), [`switched_pad.py`](../sources/gerunds_reunion_astra/code/python/switched_pad.py)), place $Q_A, Q_B$ on circular equatorial Schwarzschild geodesics at $r_A = 16m, r_B = 8m > r_{\mathrm{ISCO}} = 6m$ referenced to polar beacon $O$ at $r_0 = 10^5 m$ ($f(r) = 1 - 2m/r$, $v_A^2/c^2 = 1/14$, $v_B^2/c^2 = 1/6$, $g_i = d\tau_i/dt = \sqrt{1 - 3m/r_i}$ so $g_A = \sqrt{13/16}$, $g_B = \sqrt{5/8}$, beacon $\sqrt{f(r_0)} = \sqrt{49999/50000}$):

| Clock-rate model | Exact algebraic expression | Certified rational enclosure ($10^{-10}$ scale) | Differential phase at $\omega/(2\pi) = 100\,\mathrm{Hz}$, $\omega T(G - F) = 25\pi/2$ |
| --- | --- | ---: | --- |
| **Full Schwarzschild geodesic $G$** | $\dfrac{\sqrt{13/16} - \sqrt{5/8}}{\sqrt{49999/50000}}$ | $\approx 0.110820$ (`0.1108195120`) | Design reference $\delta_G = \delta_* = \omega T G$ ($T \approx 1.040516384\,\mathrm{s}$, $T G \approx 0.115309518\,\mathrm{s}$) |
| **Calibrated flat kinematics $F$** | $\sqrt{13/14} - \sqrt{5/6}$ | $\approx 0.050753$ (`0.0507531825`) | Phase shift $\delta_F - \delta_* = -25\pi/2 \equiv -\pi/2 \pmod{2\pi}$ ($\cos(\delta_F - \delta_*) = 0$) |
| **Potential-lapse rival $G_N$** | $\dfrac{\frac{15}{16}\sqrt{13/14} - \frac{7}{8}\sqrt{5/6}}{99999/100000}$ | $\approx 0.104637$ (`0.1046365880`) | Residual mismatch $\omega T(G - G_N) \approx 4.042246\,\mathrm{rad}$ ($\cos(\delta_N - \delta_*) \approx -0.6211$) |

### 2.4 Hidden-Cut Clock Decoding Between $\tau = 5$ and $\tau = 7$

Pausing the unmeasured chain with equal probability $1/2$ after $\tau = 5$ ($|0\rangle|s_X\rangle|0\rangle$, $\rho_s^{(5)} = \frac{1}{2}(I + (-1)^s X)$) or $\tau = 7$ ($|0\rangle|s\rangle|0\rangle$, $\rho_s^{(7)} = \frac{1}{2}(I + (-1)^s Z)$) independently of fair $(s, q)$ ([`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py), [`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean)):

1. **Fixed $X/Z$ port mixture:** $P_{\mathrm{ports}}^* = 3/4$.
2. **Optimal cut-blind joint POVM (`BP`):** $\bar{\rho}_0 - \bar{\rho}_1 = \frac{1}{2}(X + Z)$ has $\|\Delta\|_1 = \sqrt{2}$, yielding Helstrom bound $P_{\mathrm{fixed\ POVM}}^* = \frac{1}{2} + \frac{1}{4}\|\Delta\|_1 = (2 + \sqrt{2})/4 \approx 0.853553$, attained at each cut by Breidbart $N_B = (X_B + Z_B)/\sqrt{2}$ with $X_P$.
3. **Revealed cut ($t \in \{5, 7\}$):** $P_{\mathrm{cut\ known}}^* = 1$ with $I(t; s) = 0$: the clock supplies only the basis label (`forall t exists D_t` vs `exists D forall t`).

### 2.5 Legwise Clock Calibration (`DER-16570`) & Accelerometer Rival Separation

- **Legwise calibration (`DER-16570`, [`EncounterClocks.lean`](../../../lean4/Reasoning/EncounterClocks.lean), [`tally_and_experience.md`](../sources/gerunds_reunion_astra/docs/tally_and_experience.md)):** `calibrated_iff_forward_elapsed` equates forward itinerary and single-leg agreement (`.bwd` negates tallies, not return travel). On `[(5,5),(5,5)]` vs `[(2,8),(8,2)]`, balanced combinators produce `(10, 4)` (`min`), `(10, 10)` (mean), and `(10, 16)` (`max`), whereas Lorentzian $(\Delta\tau/h)^2 = u v$ selects `(10, 8)` (`twin_supplied_rate`: $10\,\mathrm{s}$ static vs $8\,\mathrm{s}$ at $3c/5$ at $4r_s/3$, and $8\,\mathrm{s}$ at $25r_s/9$).
- **Accelerometer & offset separation ([`paper.md`](../sources/gerunds_reunion_astra/paper.md) §5, [`derivations.md`](../sources/gerunds_reunion_astra/docs/derivations.md) §2):** On $u_C = 100K, u_L = 200K, u_R = 400K$ ($K = 10{,}000\,\mathrm{s}$), *Task:* separate Schwarzschild $C\text{--}L$ transfer from stationary common-boost flat mimics matching $N_L/N_C = \sqrt{199/198}$ and round-trip time; *Class:* stationary common-boost flat pairs; *Cost:* proper acceleration $a_L$ (error $\epsilon$). Flat boosts require $a_L \ge a_{\min} > 0.74\,\mathrm{m/s^2}$ (`0.7518`) vs Schwarzschild $a_S \approx 0.375681\,\mathrm{m/s^2}$, separated at $\epsilon \le 0.18\,\mathrm{m/s^2}$ around $0.56\,\mathrm{m/s^2}$. Unknown offset $\delta \in \{0, 1\}$ on display `300.5` requires $k \ge 2$ pretrial calibration symbols (`1` pulse at `-102`; `2` pulses when affine rate `805/807` is uncalibrated).

---

## 3. Stage II: Nonclassical Quantum Separation & Travelling-Probe Audit

### 3.1 The 3,584-Distribution Classical Stabilizer Equivalence

[`classical_control.py`](../code/python/classical_control.py) encodes $(x_i, z_i) \in \{0, 1\}^2$ per register ($8$ trajectories/cue) with Hadamard $x_i \leftrightarrow z_i$ and CNOT $x_B \leftarrow x_B \oplus x_T, z_T \leftarrow z_T \oplus z_B$, matching all $2 \times 7 \times 8 \times 8 \times 2 \times 2 = \mathbf{3{,}584}$ $X/Z$ port laws identically (`CH-02`).

### 3.2 Closing the Gap at $\tau = 4$ with One Diagonal Axis $D = (Z - X)/\sqrt{2}$

At $\tau = 4$ ($|\mathrm{GHZ}_s\rangle = (|000\rangle + (-1)^s|111\rangle)/\sqrt{2}$), $A$ measures $A_0 = Z$ or $A_1 = D = (Z - X)/\sqrt{2}$ (bit $a \in \{0, 1\}$ for eigenvalue $(-1)^a$), $B$ measures $B_0 = Z$ or $B_1 = X$ (bit $b$), and $C$ always measures $C_0 = X$ (bit $c$), retaining every issued trial with local fallback bit `0` (`0 -> +1`) on missed clicks ([`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py), [`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean)):

| Input $(x, y)$ | Observables $(A_x, B_y, C_0)$ | Winning parity condition (general $s \in \{0,1\}$) | Specialization at $s = 0$ | Ideal benchmark $P_Q(x, y; \eta = 1)$ | All-issued win probability at $\eta = 9/10$ (bit-`0` fallback) |
| :---: | :---: | :---: | :---: | :---: | :---: |
| $(0, 0)$ | $(Z_A, Z_B, X_C)$ | $a \oplus b = 0$ | $a \oplus b = 0$ | $1$ | $\dfrac{91}{100} = 0.91$ |
| $(0, 1)$ | $(Z_A, X_B, X_C)$ | $a \oplus b \oplus c = s$ | $a \oplus b \oplus c = 0$ | $\dfrac{1}{2}$ | $\dfrac{1000 + (-1)^s}{2000}$ |
| $(1, 0)$ | $(D_A, Z_B, X_C)$ | $a \oplus b = 0$ | $a \oplus b = 0$ | $\dfrac{2 + \sqrt{2}}{4} = \cos^2\!\left(\frac{\pi}{8}\right)$ | $\dfrac{202 + 81\sqrt{2}}{400} \approx 0.791378$ |
| $(1, 1)$ | $(D_A, X_B, X_C)$ | $a \oplus b \oplus c = 1 \oplus s$ | $a \oplus b \oplus c = 1$ | $\dfrac{2 + \sqrt{2}}{4} = \cos^2\!\left(\frac{\pi}{8}\right)$ | $\dfrac{1000 - (-1)^s}{2000} + \dfrac{729\sqrt{2}}{4000}$ |

- **Ideal benchmark ($\eta = 1$):** $P_Q(\eta = 1) = \frac{5 + \sqrt{2}}{8} \approx 0.801777$ ($S_Q = 1 + \sqrt{2} \approx 2.414214 > 2$).
- **Three-site detector loss under bit-`0` fallback (`AB-WAVE2-09`, `ghz_deterministic_zero_fallback_loss_reversal_and_threshold`, `ghz_asymmetric_zero_fallback_closed_form_and_cue_invariance`):** Under outcome-independent $(\eta_A, \eta_B, \eta_C)$ with $R_i = I_i K_i + (1 - I_i)$ (`bit 0 -> +1`), for either $s \in \{0, 1\}$:
  $$
  P_Q^{\mathrm{det}\text{-}0}(\eta_A, \eta_B, \eta_C) = \frac{4 + \eta_A \eta_B + 2(1 - \eta_A)(1 - \eta_B)}{8} + \frac{\eta_A \eta_B (1 + \eta_C)}{8\sqrt{2}},
  $$
  giving $P_Q^{\mathrm{det}\text{-}0}(9/10) = \frac{483}{800} + \frac{1539\sqrt{2}}{16000} \approx \mathbf{0.739780} < 3/4$ (violation iff $\eta^2(1+\eta)^2 > 2(4-3\eta)^2$, i.e. $\eta > \eta_* = \frac{\sqrt{19 + 22\sqrt{2}} - (1 + 3\sqrt{2})}{2} \approx 0.918196$, `~91.82%`, vs `M-ORB-PAD`'s two-site fair fallback clearing `2|W|` at `90%`). Unconditioned $s$-mixing collapses $|\mathrm{GHZ}_s\rangle$ to $\frac{1}{2}(|000\rangle\langle 000| + |111\rangle\langle 111|)$ and drops scoring to $(10 + \sqrt{2})/16 < 3/4$, so $s$ is either fixed at `0` or routed strictly to future interlock $O$.
- **Local bound triple:** *Task:* win the four $s$-indexed parity rules on uniform $(x, y)$ across all issued slots; *Comparison class:* noncommunicating shared-randomness mixtures over `32` strategies `(a₀, a₁, b₀, b₁, c) ∈ {0, 1}⁵`; *Cost measure:* `P_win` (loss `1 - P_win >= 1/4`). Because the four LHS XORs sum to `0` while RHS sums to `1`, at most `3/4` conditions hold (`P_L <= 3/4`), separated from `P_Q(1)` in `ℚ(√2)` (`(4√2)² = 32 > 16`).

### 3.3 Explicit Travelling-Probe Accounting: Sequential Channel versus Spacelike Readouts

1. **Architecture II-A — Sequential Travelling Probe (`A -> B -> C`, `AB-WAVE2-01`, `AB-WAVE2-08`):**
   - *Regime II-A1 (fixed or source-stamped `s`):* `m_AB = x`, `m_BC = (m_AB ⊕ s)y`, `(a, b, c) = (0, 0, m_BC)` wins `4/4` (`P_seq = 1`, `strict_two_hop_probe_wins_all_four`), and a `3`-bit shared-randomness protocol (`P(η=0) = (2+√2)/4`, `c = λ_3` on `m_BC = 0`) reproduces all `32` `P_Q(a,b,c|x,y,s)` cells.
   - *Regime II-A2 (`s`-blind stations, fair `s -> O` only):* Both `y = 1` targets remain fair guesses (`1/2`), capping all `16,384` $s$-blind sequential strategies at `6/8 = 3/4` (`s_blind_two_hop_probe_bounded_by_three_quarters`).
2. **Architecture II-B — Spacelike Local Readouts + Interlock `O`:** Pairwise spacelike latch windows `[t_i^in, t_i^latch]` (e.g. `|Δt| < ~0.334 μs` at `100 m` flat, `AB-PHYS-02`) block `A/B -> C` signaling (`blocked_two_hop_probe_reduces_to_local_bound` `3/4`) without erasing local outcomes (`AB-PHYS-03`), separating $|\mathrm{GHZ}_s\rangle$ (`P_Q(1) = (5+√2)/8`, `> 3/4` above `η_* ≈ 91.82%`).

### 3.4 Phase-Reference-Free Clock-Loop Benchmarks & Five-Spin Ring Obstruction

- **Three-lab clock loop ($A \to B \to C \to A$, `CH-07`, [`../paper.md#42-three-labs-can-read-one-loop-phase`](../paper.md#42-three-labs-can-read-one-loop-phase)):** Discriminate $H_0 = (0,0,0)$ vs $H_\pi = (0,0,\pi)$ under local $N_v$-commuting POVMs (*Class:* number-conserving local POVMs + pooling; *Score:* $P_{\mathrm{succ}}$): `1`-lab `I₄/4`, `2`-lab `<= 1/2`, `1`-copy `3`-lab Helstrom **`5/8`**, `2`-copy `12`-qubit ($\mathbb{C}^{4096}$, `19` sectors, vertex gauge $D_A = \mathrm{diag}(1, i)$) **`(9 + 3√2)/16`** (`5,832` outcomes, [`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py)).
- **Five-spin Ising ring (`CH-05`, [`paper_v1.md`](../sources/chalmers_v1/paper_v1.md) §3):** $\Pi\rho = I_{32}/32$ matches all `10` two-spin marginals (`I₄/4`) while failing `K_j = Z_{j-1} X_j Z_{j+1}` (`-1` vs `0`). *Vertex-gauge triple:* *Task:* cancel `(-1)⁵`; *Class:* `α ∈ ℝ⁵`; *Cost:* mean residual `>= 1`. *Product-state triple:* *Task:* match `15` `{X_j, Z_j, K_j}` expectations; *Class:* factorized product states `⊗ σ_j`; *Cost:* `d >= r ≈ 0.682328` (`r³ + r = 1`; vs `+1` `C_5` graph `f(q_{≤2})` error `>= 1/2` and Bell-local `B <= 4` vs `6`, `PI-02C`, `PI-03B`).

---

## 4. Stage III: Dyadic Decision, Active Push-Pull Pad Crossover, Retention, and Testimony

### 4.1 `M-ORB-PAD` Channel Terms, Missed-Click Fallback & Contrast Table (`L9`, `QP-02`)

Using the Stage I circular-orbit latches $(k_A, k_B)$ ($V = 49/50$) and two-booth randomized pad protocol $(h_i, b_i, d_i) \in \{\pm 1\}^3$ from §1.1 ([`task2_answer.md`](../sources/qualia_qm_gr_probe/task2_answer.md), [`switched_pad.py`](../sources/gerunds_reunion_astra/code/python/switched_pad.py), [`GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean), [`ReflectiveRevisionBoundary.lean`](../lean4/ReflectiveRevisionBoundary.lean)):

- **Missed-click laws (`AB-PHYS-14`, `AB-PHYS-15`):** Fair fallback $K_i^{\mathrm{rec}} = I_i K_i + (1 - I_i)\xi_i$ gives $E_{\mathrm{rec}}^{\mathrm{fair}} = \eta_A \eta_B E_{\mathrm{ideal}}$ iff $(I_A, I_B)$ is jointly independent of $(K_A, K_B, x, y)$ with independent site rates (`state_dependent_loss_breaks_fair_fallback_attenuation` countermodel: $I_i = \mathbf{1}[K_i = +1]$ on $E_{\mathrm{ideal}} = 0$ yields $\eta = 1/2$ yet $E_{\mathrm{rec}}^{\mathrm{fair}} = 1/4 \ne 0$). Deterministic `+1` fallback gives $E_{\mathrm{rec}}^{(+1)} = \eta^2 E_{\mathrm{ideal}} + (1 - \eta)^2$, adding $+2(1 - \eta)^2 W$ (`0.02 W = 6627/390625` at $\eta = 9/10$ on flat $F$).
- **Four-case matched-movie prediction (`four_case_matched_movie_separates_joint_from_motor_and_frames`):** Across uniform $(h_i, b_i, d_i) \in \{\pm 1\}^3$, movement-only $f(d_i)$ scores `1/2`, frames-only $g(c_1,\dots,c_5)$ scores `1/2`, and joint $d_i \operatorname{sgn}(c_{i,2} - c_{i,1})$ scores `1` (`8/8`).
- **Conditional independence & Markovian ballot transfer (`AB-PHYS-13`):** Factoring $M_{xy}(\eta_A, \eta_B) = \mathbb{E}[\ell_A \ell_B D \mid x, y] = \eta_A \eta_B W E_{\mathrm{ideal},xy}$ ($W = j p_A p_B = 13254/15625 = 0.848256$ at $p_i = 47/50, j = 24/25$) requires: (1) $\operatorname{Cov}(r_A, r_B \mid h_A, b_A, h_B, b_B) = 0$ across all `16` cells (refuted by shared-sign $r_i = Z \ell_i k_i, D = r_A r_B$ where $p_i = 0$ yet $M_{xy} = E_{xy} \ne 0$); and (2) $P(D \mid r_A, r_B, \dots) = P_{\mathrm{cal}}(D \mid r_A, r_B)$ checked on held-out paired trials (`verify_pad_channel_and_matched_movie`). Raw $P(D = \mathrm{SAME} \mid x, y, \delta) = 51/100$ at every $\delta$ (`raw_ballot_same_51_100_hides_phase`), while ledger-joined $C_D(\eta_A, \eta_B) = \eta_A \eta_B \cdot 2\sqrt{2}\,W V \cos(\delta - \delta_*)$ yields (`1.904509 > 2|W|` at $\eta = 9/10$):

| Model, bound, or selective replacement ($\eta = 1$ benchmark; scale signal rows by $\eta_A \eta_B$) | Exact algebraic contrast $C_D$ ($\eta = 1$) | Decimal ($\eta = 1$) | Cell pattern $(M_{00}, M_{01}, M_{10}, M_{11})$ and diagnostic |
| --- | --- | ---: | --- |
| **Full protocol (QM + curved clock $G$ + two-role pad)** | $2\sqrt{2}\,W V = \dfrac{649446\sqrt{2}}{390625}$ | `2.351246` | $c_*(+, +, +, -)$, $c_* = W V / \sqrt{2} \approx 0.587811$; raw $S_k = 2\sqrt{2}V \approx 2.771859 > 2$. |
| **General Bell-local ceiling (noiseless common-sign source)** | $2\,W = \dfrac{26508}{15625}$ | `1.696512` | $(W, W, W, W)$, $E_{xy} = 1$, raw $S_k = 2$; bounds every setting-independent local source. |
| **Ablation 1 — Specific noisy shared equatorial rotor ($V = 49/50$)** | $2\,W V = \dfrac{649446}{390625}$ | `1.662582` | $(W V / 2)(+, +, +, -)$, cell `0.415645`; raw $S_k = 1.96 < 2$. |
| **Ablation 2 — GR curved clock $G$ replaced by flat clock $F$** | $0$ | `0.000000` | $c_*(+, -, -, -)$, $\delta_F - \delta_* = -25\pi/2$ ($G_N$ gives `-1.460355`). |
| **Ablation 3 — Adjectival (resting-hue) sensitivity removed** | $0$ | `0.000000` | $(0, 0, 0, 0)$: $p_i = 0$ in every cell while raw $S_k \approx 2.771859$ persists. |
| **Ablation 4 — Adverbial (signed-transfer) sensitivity removed** | $0$ | `0.000000` | $(0, 0, 0, 0)$: $p_i = 0$ in every cell while raw $S_k \approx 2.771859$ persists. |

### 4.2 Protocol Controls `P1`, `L1`–`L8`, and Living Decision Minimax Floors

- **`P1` + `L4` (`GR-07`):** On $8$-packet $(p, g, c)$ with $D \perp K \mid (p, g, c, \text{nuisance})$, $P(D = J) = (1 + v C)/2 = 43/50$ at $v = 9/10, C = 4/5$, collapsing to `1/2` at $v = 0$ or across all `48` missing-bit policies (`AB-PHYS-12`; tabletop phase shifters calibrate readout, not curvature).
- **`L7` retention minima (`GR-07`, [`ReflectiveRevisionBoundary.lean`](../lean4/ReflectiveRevisionBoundary.lean)):** *Task:* deterministic evaluation of $q = p \oplus g \oplus c$ now and after any word in $\mathcal{M}$ with zero fresh queries; *Class:* deterministic finite summaries $m : \{0, 1\}^3 \to \Sigma$ with updaters $U_a$; *Cost:* $|\operatorname{im}(m)|$. Exact minima: **`2`** ($\mathcal{M} = \varnothing$), **`4`** ($\mathcal{M} = \{p := 0\}$, $(q, g \oplus c)$), **`8`** ($\mathcal{M} = \{p := 0, g := 0, c := 0\}$).
- **`L1`–`L3`, `L5`–`L6`, `L8` & Living Decision (`GR-06`, [`paper.md`](../sources/gerunds_reunion_astra/paper.md) §5, [`replay.py`](../sources/gerunds_reunion_astra/code/python/replay.py)):** `L1`–`L8` control colour/posture/reciprocity/ledger/transfer confounds (`AB-PHYS-06`). Against uncalibrated offset $\delta \in \{0, 1\}$, Case M scores `17/20 > 3/4` (`T06`, `197 s` / `205 s` margins, `S_post = 4` vs `S_all = 3/2`, `AB-PHYS-09`) and Living Decision minimax crew qubit POVMs (*Task:* maximize worst-branch win rate; *Class:* `(I ± M)/2`; *Score:* worst-case win prob) attain **`11/16`** ($x = 0$), **`13/18`** ($x = 1$), **`203/288`** (4-map cue-specific), and **`23/32`** (pre-cue common offset).

### 4.3 Sealed Self-Report Testimony (`DER-16571`)

In [`EncounterTestimony.lean`](../../../lean4/Reasoning/EncounterTestimony.lean) (`GR-03`, `OWE-11004`), participant $A$ seals her uncertainty answer before opening $S$ and confirms speaker, event, and readback (`account_controls`; `.cannotTell` and `.noticedLater` stay `none`). Across `4` histories sharing $F$, pretrial $S \in \{0, 1\}$ resolves delivery (`adding_pulse_identifies_delivery`), yet every `(F, S)` proxy disagrees with at least one sealed answer (`proxy_disagrees`), whereas appending the confirmed answer recovers all `4` rows (`sharing_answer_recovers`).

---

## 5. Stage IV: Phenomenal Boundary, Pointwise Pullback & Non-Collapse (`GR-N2-GATE0`)

1. **Lexical `"glowed"` -> `"haloed"` (`CH-01`, `AB-PHEN-01`):** Re-looking ($\omega_1$) vs caption replay ($\omega_2$) tests lexical revision (`paper_v1.md` §§1, 6; never bodily withdrawal) without postselecting on the first word.
2. **Pointwise Pullback $U \times_X V$ (`Prop. 1`, `CH-08`) & Strict Mirroring (`SM`, `CH-09`):** Fixing conscious $u = Q(w)$ blocks uniform-subtraction errors (`AB-PHEN-02`); compatible null lifts vanish iff `r(u) ∉ s(V₀)` (`no_compatible_null_lift_iff_not_in_image`, `K_j + 2I` shows `V₀` needs independent grounding). On `3` ordered trials into `4`-level `Q_⊥` (`64` lifts), `SM` (`v(p) < v(q) ⇒ φ(p) <_Q φ(q)`) permits `4/64` non-`⊥` lifts (`strict_mirroring_excludes_bot`; vacuous on silent seeing), while `WM` permits `20/64` including `φ ≡ ⊥` (`AB-PHEN-04`; `presence_premise_boundary_separation` blocks automatic comparator panpsychism and circular duplicate inference).
3. **`Prop. 2` (`U × {0, 1}`, `CH-10`) vs. `NT` (`QP-05`) & `N2` (`GR-N2-GATE0`, `UM-05`):** Lifting interventions `(u, e) ↦ (T(u), e)` preserves every joint physical distribution (`32/32` rational protocols + `EnactedCarrierPi × Bool` Kraus traces, `CH-10`) across `e = 0` and `e = 1`, while `NT` permutations (`|E| = 2` minimal multi-label carrier; `24/24` `Sym(4)` bijections) leave `P(k_A, k_B, r_A, r_B, D | s)` unchanged (`AB-MINED-05`, blocking eliminativism). Neither defeats the modal dark copy without external `FirstPersonEncounterTerms` / constitutive `Terms` on `X` ([`qualia_three_way_verdict.md`](qualia_three_way_verdict.md), `CH-12`, `UM-09`). `FiniteCorrespondenceGate` (`DER-15009`) blocks collapsing QM, GR, Self-Awareness, and Qualia into one isomorphism ([`ultimate_mystery_synthesis.md`](ultimate_mystery_synthesis.md) §5).

---

## 6. Executable Verification & Artifact Summary

Run offline over exact `Fraction`, `QSqrt2`, and `QSqrt2I` arithmetic (`0` float AST nodes):

```powershell
py -3.12 experiments/ana_000_to_chalmers/code/python/unified_ghz_bell_probe.py -v
```

- **Verifier & Receipt:** [`../code/python/unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py) · [`../evidence/unified_ghz_bell_probe_receipt.json`](../evidence/unified_ghz_bell_probe_receipt.json)

### Four-Point Claim Hygiene Summary

1. **What this artifact supports:** On declared `Terms`, `M-ORB-PAD` (four-case pre-push prediction `1` joint vs `1/2` motor / `1/2` frames; phase-invariant raw `51/100` ballot vs ledger-joined $C_D(\eta_A, \eta_B)$ clearing $2|W| = 1.696512$ at $\eta = 9/10$ under outcome-independent losses and fair fallback; `DER-16571` sealed testimony) and five copy-lineage companion arms coherently link Schwarzschild clocks, hidden-cut decoding (`3/4 < (2+√2)/4 < 1`), $\tau = 4$ GHZ parity separation ($P_Q(1) = (5+\sqrt{2})/8 > 3/4 = P_L$ vs `0.739780 < 3/4` at `90%` under bit-`0` fallback, `η_* ≈ 91.82%`, vs `P_seq = 1` stamped / `3/4` `s`-blind sequential), two-copy clock loop (`(9+3√2)/16`), `L7` minima (`2, 4, 8`), and `SM` vs `U × {0, 1}` boundaries.
2. **What this artifact does not support:** It reports zero performed human or spaceflight trials, does not derive quantum amplitudes or spacetime curvature from finite records without supplied physical `Terms`, does not treat human ballots as a loophole-free Bell test, and does not refute Chalmers's modal zombie premise from physical/functional predictions alone without an added constitutive or modal bridge on `X`.
3. **Narrowest defensible claim:** On declared model `Terms` checked in zero-float $\mathbb{Q}$ / $\mathbb{Q}(\sqrt{2}, i)$ and Lean `4.33.0`, adding $D = (Z - X)/\sqrt{2}$ under spacelike readouts breaks the `3,584`-case `X/Z` stabilizer equivalence at $\tau = 4$ ($P_Q(1) = (5+\sqrt{2})/8$; $> 3/4$ for $\eta > \eta_* \approx 91.82\%$ under bit-`0` fallback vs $P_L \le 3/4$), while loss fallbacks, sequential probes, flat/rotor replacements, single-role ablations, weak-order lifts, and $U \times \{0, 1\}$ each expose explicit testable signatures or invariance boundaries.
4. **Next test needed:** Execute a calibrated tabletop pilot pairing Stage II's zero-postselection spacelike GHZ readout with Stage III/IV's two-booth active pad and randomized rim-reprobing protocol (`L2`/`L7`/`L9` + `DER-16571` sealed key) under preregistered tolerances prior to optical-clock (`P1`) integration.
