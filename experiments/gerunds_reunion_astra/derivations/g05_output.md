# G05 — A Bell–CHSH extension to the reunion experiment

**Target and conclusion.** At reunion, match each ship record to a planet record by a trial identifier fixed before either measurement. The new question is not *how much time passed?* or *can we decode both records?* It is: **Can the outcome probabilities for all four setting pairs come from one setting-independent distribution of shared past information, with each station responding locally?**

Such an account predicts \(|S|\le 2\), even for stochastic devices. An imported singlet benchmark predicts \(S=2\sqrt2\) with the same trial protocol and with neither station’s outcome marginal depending on the remote setting. Unequal proper times are needed for neither result. They matter when certifying **which physical events were spacelike separated**, not when proving the inequality.

## 1. Source audit and scope

Repository pin for every path below: [`dbccpage/omega_codex@40baab7b09c37182eba90b447afddadae48c2daa`](https://github.com/dbccpage/omega_codex/tree/40baab7b09c37182eba90b447afddadae48c2daa). **CHECKED** here means checked against the supplied excerpts or named ledger entries. A declaration named in a module header is not a newly inspected proof body. Repository `AGENTS.md`, contribution instructions, unexcerpted files, external repositories, and the current checkout were inaccessible: **NOT_INSPECTED**. There was no fresh kernel build or repository-wide Bell search.

| Pinned path | Declarations or entries | Reuse and limit |
|---|---|---|
| `lean4/Reasoning/WalkHolonomy.lean` | `Graph`, `Walk`, `tally_append`, `tally_reverse`, `exact_iff_closed_zero`, `reunion_scream` | Common-unit path tallies compose; the reunion fixture gives \(40-2=38\). A formal reverse subtracts a tally; it does not reverse aging. No setting or probability law here. |
| `lean4/Reasoning/ReportDescent.lean`; `lean4/Reasoning/ReportClosure.lean` | `descends_iff_fibre_constant`, `answers_iff_joint_descent`, `fibre_memory_bound`; `Same`, `Recoverable`, `closure_iff`, `residue_iff`, `faithful_report`, `relative_offset` | Use fibre constancy to check whether the delivered reports determine the declared query. A faithful tally answers its own query; failure through one report is not failure through every report. |
| `lean4/WitnessedDifference/SequentialRetention.lean`; `lean4/SideRecordMinimum.lean` | `adequate_iff_proper`, `lookup_decodes`, `adequate_of_decoder`; `side_bits_iff`, `sideIndex`, `tableDecoder` | A local summary may be read with a later remote report. An exact fixed-width side-record minimum needs a specified finite list, summary, profile, and shared decoder; it is not a Bell bound. |
| `lean4/OccurrenceLadder.lean` | `EvModel`, `ObservableNow`, `WitnessedAt`, `reread_makes_observable_retroactively` | Distinguish registration, a retained receipt, and what is decodable later. Minting or renaming an identifier does not produce an outcome event. |
| `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean` | `LocalGlobalSystem`, `no_global_of_obstruction`, `CompleteLocalGlobalSystem`, `global_iff_obstruction_empty`, `contextualityCompleteInstance` | The header identifies finite Mermin–Peres, GHZ, and Specker valuation examples and `H1Z2` witnesses via `WitnessedDifference.CechContextCohomology`. That imported module was not separately inspected. Completeness is an additional hypothesis; no probabilistic CHSH instance follows from the header. |
| `lean4/WitnessedDifference/MixingClassification.lean` | `classification`, `anisotropic_not_norm`, `quarter_turn_iff` | A classification of separable integer readouts under a specified mixing operation, not a two-qubit composition or measurement rule. |
| `dag/next_owed.md`; `dag/terms_ledger.md` | `OWE-11003`, `OWE-11004`; `S4_retention_state_bit` | Physical calibration and phenomenal identification are distinct obligations. A supplied retention term discharges neither. |

The mathematical source rows have role **STRUCTURAL RESULT**; the two obligations concern a **PHYSICAL BENCHMARK** and a **BRIDGE CLAIM**, respectively.

**Primary literature.** [Bell, *On the Einstein Podolsky Rosen paradox* (1964)](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.195) uses the spin example’s perfect equal-direction anticorrelation and local sign responses in deriving a three-direction inequality. [Clauser, Horne, Shimony and Holt (1969)](https://doi.org/10.1103/PhysRevLett.23.880) give the four-setting-pair test that does not require observed perfect anticorrelation. Below I derive the modern *conditional-probability* formulation, not a transcription of Bell 1964; see also [Clauser and Horne (1974)](https://doi.org/10.1103/PhysRevD.10.526) for probabilistic objective local models. **Erratum audit:** the supplied S9 identifies the [CHSH erratum, *Phys. Rev. Lett.* **24**, 549 (1970)](https://doi.org/10.1103/PhysRevLett.24.549). Its citation is **CHECKED** against S9; its correction text is **NOT_INSPECTED** here. The historical audit is incomplete on that point. No original apparatus formula, count-rate substitution, or claim about what the erratum changed is used as a premise.

## 2. Terms and assumptions

Here **PROVED** means a paper consequence of named terms, not a Lean receipt. **S** = STRUCTURAL RESULT; **B** = PHYSICAL BENCHMARK. The probability model, spacetime, and finite comparison tables are scoped hosts for this test, not proposed starting terms for all occurrence.

| Term and status | Contribution | Evidence; role |
|---|---|---|
| **CHOSEN:** one source, stations \(A,B\), fixed run of \(N\) scheduled attempts, two settings per station, binary signed outcomes | One undecomposed trial is a scheduled attempt, not necessarily a detected pair. The schedule supplies the count. Identifiers are assigned without consulting settings or outcomes. | ASSUMED; B |
| **CHOSEN:** local clocks, calibration, event regions, digitized timestamps, gate edges, local outcome assignment, record codebook | Make causal auditing and later decoding separate tasks. Clock origins are offsets; rate ratios are scales. The gate schedule fixes its own timing origin. No physical action boundary term is needed. | ASSUMED; B |
| **CHOSEN:** \(\lambda\), normalized nonnegative law, local response kernels | \(\lambda\) includes relevant shared past information and pre-choice device state. The weighting law is an assumption, not forced by a tally. | ASSUMED local hypothesis; S |
| **CHOSEN:** \(P(x,y)>0\) for every pair and \(P(\lambda\mid x,y)=P(\lambda)\) | Makes all four conditionals meaningful and supplies **one common mixture** for them. Does not require uniform settings or independence of \(x\) and \(y\) from each other. | ASSUMED local hypothesis; S |
| **CHOSEN:** \(P(a,b\mid x,y,\lambda)=P(a\mid x,\lambda)P(b\mid y,\lambda)\) | Local factorization, not merely equality of observed marginals. Spacelike separation motivates testing it; separation does not prove it or setting independence. | ASSUMED local hypothesis; S |
| **CHOSEN for this run:** fresh independent fair setting bits at the two wings, conditionally jointly uniform given prior history and pre-choice state | Simplifies the statistical test. No independence of device states, outcomes, or wins across trials is assumed. | ASSUMED; B |
| **CHOSEN:** product readout \(ab\) and signs \(+,+,+,-\) on \(00,01,10,11\). **FORCED_FROM**(common mixture, local kernels, these signs): local bound | Specifies exactly which statistic the reunion records must support. | PROVED below; S |
| **CHOSEN for comparison only:** two-qubit tensor product, singlet including its relative minus sign, calibrated axes, local projectors, Born weights | Supplies a different prediction. The state’s relative phase is not a clock offset. **OWED** for an actual run: preparation, transport, timing, and readout evidence. | ASSUMED inputs; B |

“Smallest” here concerns **setting and outcome alphabet sizes**, not the fewest trials or least costly apparatus. The task is to distinguish consistent single-station marginals from a joint local completion among bipartite, no-signalling setting tables. With just one setting at \(A\), one can sample \(a\) from its common marginal and then sample each potential \(b_y\) from \(P(b\mid a,y)\); zero-mass \(a\)'s do not matter. The other wing is symmetric. A one-valued outcome alphabet on a wing is trivial. Two settings and two outcome values on each wing suffice, as the benchmark below shows.

## 3. One trial: events, records, and separation

Publish the run key, slot numbers, station-specific gates, sign convention, and deadline rule **before** the run. The source attempts one preparation per slot. The key tells each station which attempt its gate serves; it does not tell it which setting to choose.

| Event | Record fields |
|---|---|
| Source preparation/emission \(P_i\) | `(run, slot i, source, local τ_prep, preparation/emission status, protocol version)`. A scheduled attempt is not evidence of successful emission. |
| Setting choice \(C_{ji}\), \(j=A,B\) | `(run, i, station, local τ_choice, setting bit, calibration version)`. Audit the earliest point at which setting information could leave the choice device. |
| Outcome registration \(O_{ji}\) | Local gate, raw click pattern, local registration time, binary sign and assignment flag. Exactly one accepted click: use its channel sign. No click, double click, or ambiguous pattern: latch \(+1\) locally by the deadline. |
| Local retention \(L_{ji}\) | Seal the keyed setting, sign, flags, timestamps, and version with a local retention timestamp and integrity check. This is a record **of** the registration, not the registration itself. |
| Transmission \(T_{ji}\), reception \(R_{ji}\) | Send the sealed payload with key and local send time; record receiving-clock arrival time and integrity status. Retransmission carries the same key and payload, not a new trial. |
| Comparison \(K\) | In the common future, timestamp the join against the original slot list. Decode both station rows, check integrity and timing, and tabulate \(N_{xy}^{ab}\). A human need not have watched or read either outcome. |

```text
C_A(x) ──→ O_A(a) ←── system ── P_i ── system ──→ O_B(b) ←── C_B(y)
              │                                      │
          retain A                               retain B
              │ send                                 │ send
              ▼                                      ▼
          receive A ────────→ compare slot i ←──── receive B
```

**Worked flat causal audit — PROVED conditional on the calibration envelopes; B.** Use an inertial chart only for this calculation. Put the source at \(0\) and the stations at \(-600\) and \(+600\) m, each station’s active region within 1 m of its nominal position. Relative to emission at \(t=0\), light reaches either nominal station at \(2.0014\,\mu\mathrm{s}\). Set the following *outer* envelopes, including synchronization error, jitter, switching, and the no-click latch:

- earliest setting availability through choice completion at either wing: \([1.40,1.50]\,\mu\mathrm{s}\);
- outcome gate through irreversible binary registration: \([1.90,2.30]\,\mu\mathrm{s}\).

For **both** \(C_A\) versus \(O_B\) and \(C_B\) versus \(O_A\), \(d\ge1198\) m and \(|\Delta t|\le0.90\,\mu\mathrm{s}\). Thus
\[
d^2-c^2\Delta t^2\ \ge\ (1198\ {\rm m})^2-(269.82\ {\rm m})^2>0 .
\]
The time margin is at least \(1198\,{\rm m}/c-0.90\,\mu\mathrm{s}>3.09\,\mu\mathrm{s}\). Store local proper times; calibration places their uncertainties in this chart. A bit available on an earlier cable or a default latched later than claimed requires **redoing the audit with those events**. Later report exchange is allowed.

**Transfer to ship and planet — obligation, not a completed audit; B.** Run the gates during separated dwell, not at the reunion point. Place a source with paths to both stations, schedule emissions and local gates using the two source-to-station null routes, and calibrate the measurement frames after transport. In G01’s ideal static radial benchmark, \(\tau_j=N_jt+\beta_j\). The least radial coordinate light time between fixed radii is
\[
\mathcal T_{PM}=\int_{r_P}^{r_M}\frac{dr}{cN(r)^2}.
\]
Convert each local choice and outcome envelope using its **own** offset and lapse. Require the largest absolute cross-event coordinate-time difference in **each direction** to be strictly less than the least light time over the actual spatial envelopes, with positive residual margin after uncertainties. For moving stations the obligation is to exclude intersection with the remote event region’s causal future **and** past in the chosen metric. Neither a redshift factor nor equal clock readings supplies that certificate.

The retained G01 distinction is exact: V compares **40 Julian years with 2 planet-hours**, \(R=175{,}320\); H compares **40 hours with 2 planet-hours**, \(R=20\). Round-trip readings are \(R(2\,\mathrm h)+T_M\) and \(2\,\mathrm h+T_P\), with travel contributions separate. For a stationary ship-to-planet video path of delay \(\mathcal T\), the planet reception window \([t_1,t_2]\) images the **retarded** ship interval \([\tau_M(t_1-\mathcal T),\tau_M(t_2-\mathcal T)]\), not the ship interval ending at reunion. None of these conversions reassigns a Bell slot.

**Pairing and exclusions.** Include every scheduled slot, including failed emissions and no-clicks. Do not match equal local timestamps, remove slow reports, require two clicks, or fit a coincidence window after seeing signs. A missing packet is *not* a locally latched \(+1\). Recover it from the sealed copy; if a setting or latch is irrecoverable, the fixed-run analysis is incomplete and makes no rejection. A failed causal audit withholds the spacelike-test interpretation; it does not authorize pruning offending rows. No outcome-based exclusions or retries of whole runs until success.

The record task is to recover the keyed setting/sign pairs and the flags and times needed for this audit. The decoder uses the shared field widths, units, deadline rule, sign codebook, and slot list. If \(L\) bits must cross a link of usable bandwidth \(\mathcal B\) bits per **receiving proper second**, the transfer requires \(\int\mathcal B\,d\tau_{\rm rec}\ge L\), counting information-bearing arrival times, end markers, and other side channels or disabling them. A steady signal map can compress a long emission interval into a short reception interval. There is no transmission-time floor set by the man’s elapsed years.

## 4. Local bound, completion, and finite data

**PROVED — STRUCTURAL RESULT.** Define
\[
E_{xy}=\sum_{a,b=\pm1}ab\,P(a,b\mid x,y),\qquad
S=E_{00}+E_{01}+E_{10}-E_{11}.
\]
At fixed \(\lambda\) put \(u_x=\sum_a aP(a\mid x,\lambda)\), \(v_y=\sum_b bP(b\mid y,\lambda)\). All lie in \([-1,1]\). Factorization gives the integrand \(u_xv_y\); setting independence gives the **same** normalized measure for all four integrals. Pointwise,
\[
|u_0(v_0+v_1)+u_1(v_0-v_1)|
\le |v_0+v_1|+|v_0-v_1|
=2\max(|v_0|,|v_1|)\le2.
\]
Integration proves \(\boxed{|S|\le2}\). No deterministic-device premise was used.

**Smallest eventual finite theorem signature** (mathematical statement, **NOT_IMPLEMENTED** here). Fix \(T=\{\pm1\}^4\), with \(t=(A_0,A_1,B_0,B_1)\), and \(g(t)=A_0(B_0+B_1)+A_1(B_0-B_1)\). The only input needed is a nonnegative weight on the 16 rows:
\[
\forall w:T\to\mathbb R_{\ge0},\qquad
\left|\sum_t w(t)g(t)\right|\le 2\sum_t w(t).
\]
Indeed \(g(t)=\pm2\), according as the surviving term has positive or negative sign. To apply the signature to stochastic devices, construct
\[
w(t)=\int d\rho(\lambda)
       \prod_{x=0}^1 P(A_x=t_{A_x}\mid x,\lambda)
       \prod_{y=0}^1 P(B_y=t_{B_y}\mid y,\lambda),
\]
where each factor denotes the corresponding *local kernel evaluated at the row value*. Summing out the unused coordinates gives exactly \(P(a,b\mid x,y)\); \(\sum_t w(t)=1\). Conversely a normalized \(w\) implements a local model by drawing a row independently of the settings and reading its two selected coordinates. This completion is a mathematical coupling, not four registrations on one trial. There is no difficulty forming an ordinary joint law of the **actually selected** \(x,y,a,b\); it is the common four-response completion that is at issue.

**Memory and sampling.** Let \(h=H_{i-1}\) contain the relevant prior trial history. With memory require \(P_i(\lambda_i\mid x,y,h)=P_i(\lambda_i\mid h)\), positive setting-pair probabilities given \(h\), and the same local factorization conditional on \((\lambda_i,h)\). The proof then holds given \(h\). If setting propensities vary with history, naive pooling can mix histories differently in the four cells. This run instead specifies \(P_i(x,y\mid\lambda_i,h)=1/4\).

The empirical \(\widehat E_{xy}=\sum_{a,b}abN_{xy}^{ab}/N_{xy}\) requires \(N_{xy}>0\); \(\widehat S>2\) is **not** a logical refutation. A predeclared one-sided test for the orientation below counts wins \(ab=(-1)^{xy}\) in the fixed \(N\) attempts. Conditional on any past, the local win probability is \(1/2+S_i(h)/8\le3/4\). Hence the upper tail for observed wins is bounded by the \(\mathrm{Binomial}(N,3/4)\) upper tail: at each step increasing the conditional win probability to \(3/4\) can only increase the tail, by backward induction. This does not assert independent devices or iid wins. No sample, significance level attained, or experimental violation is reported here.

## 5. No-signalling and the imported quantum comparison

The operational marginal requirements are
\[
\sum_b P(a,b\mid x,y)=P(a\mid x),\qquad
\sum_a P(a,b\mid x,y)=P(b\mid y).
\]
The common local mixture implies them by normalization of the remote kernel. **The converse is REFUTED** by the following distribution; the distinction is about statistics, not about who knows a result.

**Worked quantum benchmark — ASSUMED physical model; prediction PROVED from its terms; PHYSICAL BENCHMARK.** Prepare
\(\lvert\psi^-\rangle=(\lvert01\rangle-\lvert10\rangle)/\sqrt2\).
Measure the Pauli observable along the chosen local Bloch direction, with projectors \((I+a\,\mathbf n\cdot\boldsymbol\sigma)/2\) and analogously for \(b\). Choose
\[
\mathbf n_0=\hat z,\quad \mathbf n_1=\hat x,\qquad
\mathbf m_0=-(\hat z+\hat x)/\sqrt2,\quad
\mathbf m_1=(-\hat z+\hat x)/\sqrt2 .
\]
Each reduced state is \(I/2\). On the singlet, \(Z\otimes Z\) and \(X\otimes X\) have eigenvalue \(-1\), and the crossed expectations vanish. The tensor-product Born readout therefore gives
\[
P(a,b\mid x,y)=\tfrac14(1-ab\,\mathbf n_x\!\cdot\!\mathbf m_y),\qquad
(E_{00},E_{01},E_{10},E_{11})=(1,1,1,-1)/\sqrt2.
\]
Both marginals are \(1/2\); \(S=2\sqrt2\). This is the ideal delivered-pair, ideal-readout prediction, **not** a prediction of \(2\sqrt2\) for arbitrary losses with the deadline assignment. The inspected programme material does not supply this preparation and readout chain. Redshift, retention, report loss, and Gaussian-integer mixing do not derive it.

**Strongest protocol objection: seemingly unbiased record loss can manufacture a violation.** Let a classical source share three independent fair values: guessed settings \(u,v\in\{0,1\}\) and a sign \(r\). \(A\) clicks only if \(x=u\), returning \(r\); \(B\) clicks only if \(y=v\), returning \(r(-1)^{uv}\). All response decisions are local. Every setting pair has the *same* double-click rate \(1/4\). Yet on double-clicks \(ab=(-1)^{xy}\) always, giving \(S=4\) and uniform single-wing sign marginals in the selected data. Selection has changed the shared-state distribution differently for each context. On **all** trials with the proposed \(+1\) default, \(E_{xy}=[1+(-1)^{xy}]/4\) and \(S=3/2\). Thus even equal efficiencies, exact slot matching, and no-signalling marginals do not rescue a two-click-only analysis. **PROVED; STRUCTURAL RESULT**, not a claim about the travellers’ hardware.

## 6. Integration verdict

**Recommendation: add only a sound probability-marginal obstruction to the plan.** For a fixed family \(P_{xy}\), map the four setting pairs to the indices of `LocalGlobalSystem`; take the specified context distributions as local data, single-wing marginalization as overlap comparison, and a normalized nonnegative \(w\) with the four prescribed marginals as a global section. Restriction is marginalization. The strict witness \(|S(P)|>2\) is sound because applying that linear statistic after restriction would exceed its bound on every convex mixture of deterministic rows. It is **not** a completeness witness in one fixed orientation; [Fine (1982)](https://doi.org/10.1103/PhysRevLett.48.291) concerns the full binary compatibility problem, not the sufficiency of passing this one test.

In fact **all four outcome pairs have positive probability in each singlet context above**. No row is ruled out merely by checking which outcomes are possible. It is the *weights* that cannot be glued. This is why neither the existing valuation examples nor the existence of a decoder for the reunion reports proves the Bell result. A classical candidate retaining setting independence and local factorization obeys CHSH. A physical attribution of contrary data to failure of that account requires the trial, causal, and statistical audits.

**Phenomenal scope.** Jeremy’s **FIRST-PERSON ANCHOR** is exercising a distinction, including its particular manner of being present—not labeling a supplied man or world. G01’s main route P takes that manner as a **CHOSEN, ASSUMED PHENOMENAL STARTING TERM**. Its serious alternative U gives occurring distinction priority *in the order of specification*, not priority in physical time; the proposed dual interpretation remains a **CONJECTURE; BRIDGE CLAIM**. A route D identification from non-experiential terms is **OWED**, not furnished by CHSH. A presented absence, no click in a specified gate, a missing receipt, and a proposed absence of experience are four different claims. Neither a signed outcome nor its faithful report identifies presence, particular character, felt unity, participation, or continuity. Such identification is **NOT_DERIVABLE_UNDER_STATED_TERMS** without a bridge; no universal impossibility or actual philosophical zombie is thereby proved.

The reunion and starting proposal are Jeremy’s; this protocol is a planning recommendation. Neither the commentary attributed to Claude Fable 5.2 nor the unattributed Track P proposal is evidence for Bell factorization or the singlet. Jeremy’s objection to AGI/ASI as undefined absolutes remains his stated position, not a theorem of this test.

**Work record.** Supplied-source inspection and paper calculations only. No repository edits, build, pilot, claim allocation, external tool runs, or delegated model calls. Spend, elapsed time, and runtime configuration: unavailable.

### Executive handoff

Keep G01’s clocks and retarded video map. Add one scheduled pair attempt, two fresh local setting choices, two binary latches including no-click defaults, and an eventual keyed join per trial. Certify choice-to-remote-registration separation in both directions; the flat design has more than \(3.09\,\mu\mathrm{s}\) margin. The corresponding ship/planet margin is **NOT_PROVED** until worldlines and device envelopes are specified.

The new result concerns a common nonnegative weighting of 16 local response tables. It is independent of successful decoding and of conscious access. The singlet benchmark violates its bound without changing either remote marginal. Do not commission a new gluing framework, infer entanglement from elapsed time, or claim a completed erratum review.

**Smallest next proof:** write one finite sign certificate for normalized \(w\):
\[
2-S(\operatorname{marg}w)=4\sum_{t:g(t)=-2}w(t).
\]
**Stop** when the two cases \(B_0=B_1\) and \(B_0=-B_1\) account for all 16 coefficients and substitution of the four benchmark marginals would require a negative right-hand side. That suffices for the selected sound obstruction; no implementation or completeness claim is needed.