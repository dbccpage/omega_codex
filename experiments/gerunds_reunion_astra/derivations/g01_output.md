# G01 — Reunion, camera, and gerund contract

**Conclusion.** The man stays on Ship 1. In case V, light emitted during forty years of his life can reach the planet camera during two hours of her life. Which forty years depends on the light path; which distinctions survive depends on the recorder. Even a record that answers every question in a specified task does not, by that result, establish what it was like to be there, or what it is like to read the record now.

Jeremy’s starting proposal is **naming as the occurring act of distinguishing**, including its particular manner of being present. It is not “give me Jeremy, an object, and a world; now apply a label.” His concern with sitting and being Jeremy is a **FIRST-PERSON ANCHOR**, not evidence for a clock law. Presence, particular character, participating in an act, the unity of that act, and continuity with another act are distinct targets. At reunion the large-scale arrangement can return without the complete state returning. Matching DNA answers a comparison about DNA, not all five questions.

**Provenance.** The target, reunion, and grant that the instrument can image the man are Jeremy’s. The bound-handle syntax, quotation/reading distinction, and “two ledgers” are assistant proposals, not Jeremy’s axioms. The approximately 1.4 orbital comparison comes from commentary attributed in the notes to Claude Fable 5.2; its valid scope is given below. The historical Track P proposal is unattributed. The route choice below is a recommendation for this packet, not an attribution. The finite examples and GR calculations are models, not reports of experiments performed on the travellers.

## Terms and source audit

Repository pin for every path below: [`dbccpage/omega_codex` at `40baab7b09c37182eba90b447afddadae48c2daa`](https://github.com/dbccpage/omega_codex/tree/40baab7b09c37182eba90b447afddadae48c2daa). I inspected the **supplied pinned excerpts and ledger entries**. `CHECKED` in the source rows means checked against that text. The statements are given mathematically; where only a module header describes a theorem, this is not a transcription of an unseen Lean signature or a fresh verification of its proof. The full files, omitted dependencies, `AGENTS.md`, and contribution instructions were not accessible for independent inspection here: **NOT_INSPECTED**. No current-branch or fresh kernel-build claim is made.

In the table, **S** = STRUCTURAL RESULT, **B** = PHYSICAL BENCHMARK, **L** = BRIDGE CLAIM, **P₀** = PHENOMENAL STARTING TERM. The evidence column is separate from the role. Structural conclusions are `FORCED_FROM` the named inputs and hypotheses of their row, not from the word *occurring*.

| Pinned path and declaration, or proposed term | Terms and contribution | Statement and usable scope | Evidence; role |
|---|---|---|---|
| `lean4/Reasoning/WalkHolonomy.lean`: `tally_append`, `tally_reverse`, `exact_iff_closed_zero`, `reunion_scream` | CHOSEN: `S0_lean_core_host`, finite directed graph, integer edge weights in **one** unit, formally oriented walks; reaching root for the exactness equivalence. | \(W(pq)=W(p)+W(q)\), \(W(p^{-1})=-W(p)\). With the root hypothesis, \(w(e)=\phi(\mathrm{tgt}\,e)-\phi(\mathrm{src}\,e)\) for some \(\phi\) iff every closed walk has zero tally. The fixture compares a weight-40 passage with weights \(1+1\): difference **38 common units**. Neither backward aging nor mixed-unit subtraction. | CHECKED; S |
| `lean4/Reasoning/ReportClosure.lean`: `closure_iff`, `residue_iff`, `copy_protocol`, `faithful_report`, `relative_offset`, `fresh_predicate_free` | CHOSEN: reports \(F:\mathrm{Fin}\,f\to\mathrm{Fin}\,n\to\mathrm{Fin}\,r\), integer readout \(a\); for the offset, link differences and reachability. Imports `Reasoning.WalkHolonomy`. | A joint decoder exists iff \((\forall j,\ F_jx=F_jy)\Rightarrow a(x)=a(y)\) for all records; a residue is a violating pair. A faithful copy answers its own readout. Potentials with the same differences differ by one constant on the part reached from the root; adding a constant does **not** cure nonzero closed tally. Terms independent of a fresh predicate admit empty and full expansions. | CHECKED; S |
| `lean4/Reasoning/ReportDescent.lean`: `descends_iff_fibre_constant`, `answers_iff_joint_descent`, `fibre_memory_bound` | CHOSEN: `Fin n`, \(q:\mathrm{Fin}\,n\to K\) with decidable equality on \(K\), \(a:\mathrm{Fin}\,n\to\mathbb Z\), and for joint recovery \(m:\mathrm{Fin}\,n\to\mathrm{Fin}\,k\). | \(a=d\circ q\) for some decoder iff equal reports imply equal readouts. Answering with memory is descent through \((q,m)\); \(j\) distinct readout values in one attained fibre require \(j\le k\). Failure is relative to **this** report and target. | CHECKED; S |
| `lean4/SideRecordMinimum.lean`: `side_record_iff`, `side_record_min`, `side_bits_iff`, `sideIndex`, `tableDecoder` | CHOSEN: finite **list** `X`, summary `C`, profile `s`, equality tests, unrestricted deterministic side encoder, shared lookup table. Cost: fixed side width only. The documented `Computation.BinaryCoding` dependency translates bounded integers to exact-width bits. | Exact decoding of `s x` from `C x` and the side record on all listed inputs is possible at width \(b\) iff `maxMult X C s` \(\le 2^b\); minimum `clog2 (maxMult X C s)`. Counts are of distinct profiles within a summary fibre. The source allows an empty list and duplicates. Encoder, codebook, summary, and verification costs are excluded. | CHECKED; S |
| `lean4/WitnessedDifference/SequentialRetention.lean`: `adequate_iff_proper`, `lookup_decodes`, `adequate_of_decoder`; `adequate_iff_decoder` named in R5 | CHOSEN: list `X`, present record `O₁`, later report `O₂`, query `q`, summary `τ` of `O₁` alone. | Adequacy means equal \((\tau O_1,O_2)\) implies equal query on `X`. Equivalently, `τ` separates every pair of record values in conflict (equal later report, different query); equivalently there is a decoder on the joint input correct on `X`. The later input need not have been available when summarising. The general chromatic-number minimum is an interpretation in the header, not claimed there as a Lean theorem. | CHECKED; S; full decoder signature NOT_INSPECTED |
| `lean4/OccurrenceLadder.lean`: `irrefl_iff_witnessed_by_id`, `EvModel`, `ObservableNow`, `WitnessedAt`, `reread_makes_observable_retroactively` | CHOSEN: relation and readout; in the event schema, `Event`, `src`, `dst`, `Occurred`, `Q`, record steps and receipts. | Irreflexivity is equivalent to separation by the identity readout. Readout-only runs need not record anything. Event-time witnessing reads the stored receipt; later separation can change present decodability without changing that receipt. Retaining only *that there was an event* does not retain which event or how many. These are distinctions in a supplied schema, not a requirement that all actual occurrences have one Lean representation. | CHECKED; S |
| `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`: `CompleteLocalGlobalSystem`, `global_iff_obstruction_empty` | CHOSEN: local and global section types, restriction, sound obstruction, **and** completeness for gluing. | With completeness, absence of an obstruction witness yields global existence; soundness gives the converse. Existence is not unique reconstruction, connectedness, indecomposability, or felt unity. | CHECKED; S |
| `dag/next_owed.md`: `OWE-11003`; `OWE-11004` | OWED: respectively tally-to-time calibration, sign and rate law; and what would make a tally or predicate count phenomenally between the parties. | The first is supplied **for this physical benchmark** by metric and worldlines, not discharged in general. The second is an open interpretation, neither a theorem of presence nor a prohibition on proposing one. | CHECKED entries; B / L respectively |
| `dag/terms_ledger.md`: `S4_retention_state_bit` | CHOSEN host term; ledger records `OWE-03`, `SUPPLIED_HOST_TERMS`, `18`, `R1, R2, R3, R4, R5, R6`, `B-AUDIT`, `OPEN`. | A retention term is supplied. The final `OPEN` retirement-fate field is not its derivation status. No unit of experience follows. | CHECKED; S |
| Dwell and acquisition model | CHOSEN: metric, stationary endpoints, optical path, clock origins, units, exposure, sample schedule, encoding, timestamps and playback clock. Travel times are separate inputs. | Rate and retarded interval are FORCED_FROM(lapses, path, origins, receiving window); nominal sample count is FORCED_FROM(schedule, window). Storage fidelity and throughput are not fixed by \(R\). | ASSUMED inputs; B |
| Locally demonstrated distinguishing-*thus* | CHOSEN on route P: an exercise of distinguishing with its manner given in the exercise; a handle only for local reference. OWED: a rule for comparing particular manners across exercises. | Licenses a first-person use, not an inventory of experiencers or an algorithm that extracts the manner from a report. | ASSUMED; P₀. Proposed transfer: NOT_PROVED; L |

## Five material corrections to carry forward

### 1. Compare dwell with dwell, not dwell with round trip

**Authoritative case table.** Inputs are ASSUMED; numerical substitutions are CHECKED, role PHYSICAL BENCHMARK. A Julian year is \(365.25\) days. The last column is a *separate* ideal static example with **10 m proper radial separation**, not an extra fact about the story.

| Case | Planet dwell; corresponding stationary ship elapsed time | Dwell speedup \(R\); dwell difference in one unit | At 30 camera-fps: ship-time spacing; camera rate for 30 samples/ship-s | 10 m example: lower proper horizon height; lower hover acceleration |
|---|---|---|---|---|
| **V — video/reunion** | \(2\) h; \(40\) Julian yr \(=350{,}640\) h | \(175{,}320\); \(350{,}638\) h | \(5{,}844\) s \(=97.4\) min; \(5{,}259{,}600\) fps | \(\simeq57.0\,\mu\mathrm m;\ 1.58\times10^{21}\,\mathrm{m/s^2}\) |
| **H — distance** | \(2\) h; \(40\) h | \(20\); \(38\) h | \(2/3\) s; \(600\) fps | \(\simeq0.526\) m; \(1.71\times10^{17}\,\mathrm{m/s^2}\) |

For either row the reunion readings are \(2\,\mathrm h+T_P\) and \(R(2\,\mathrm h)+T_M\), where \(T_P,T_M\) are the respective proper-time contributions over the travel legs. Stipulating \(T_P=T_M=T'>0\) cancels travel in the **difference**, not in the **ratio**. Moreover, for a direct moving trip below the fixed upper ship in the static model,
\[
d\tau_{\rm traveller}=N(r)\sqrt{1-v_{\rm static}^2/c^2}\,dt,\qquad
d\tau_{\rm ship}=N_M\,dt .
\]
The former is strictly smaller over a nontrivial leg below the ship. Thus exact equal nonzero travel contributions for that itinerary are **REFUTED** within the benchmark. Nothing in the camera calculation requires them.

### 2. Specify the four camera events

**PROVED from the static benchmark; PHYSICAL BENCHMARK.** Write the stationary clocks as \(\tau_i(t)=N_i t+\beta_i\), \(i=M,P\). Choose planet reception edges \(A_1=P(t_1), A_2=P(t_2)\) with \(N_P(t_2-t_1)=7200\) s. Time translation of one fixed light path gives the same coordinate propagation time \(\mathcal T\) for both rays. Their ship emission events are **\(E_i=M(t_i-\mathcal T)\)**. The ship must be emitting and stationary over the *retarded* interval. Eliminating \(t\) gives
\[
\tau_M^{\rm emit}=R\,\tau_P^{\rm receive}
       +\underbrace{\beta_M-R\beta_P-N_M\mathcal T}_{\text{offset}},\qquad
R=N_M/N_P.
\]
In particular the represented source window in V is
\[
[\,\tau_M(t_1)-N_M\mathcal T,\ \tau_M(t_2)-N_M\mathcal T\,],
\]
of length forty Julian years. It is **not** necessarily the forty years starting at departure, nor can the last planet-side frame already show the later reunion. The offset selects the interval; the scale gives its length.

Successive wave crests obey the same map, so \(\nu_P/\nu_M=R\). A resolved live stream shows accelerated activity, not two hours of ordinary-rate life followed by a jump in age. Imaging is granted; watching attentively is not. Several fixed paths can yield differently delayed images with the same rate. With motion or changing paths one must solve the null correspondence along the actual worldlines: two final proper-time totals do not specify the function from reception time to emission time. The coordinate \(t\) is part of this GR calculation only.

### 3. Price the distinctions in the file, not the age of its subject

At 30 samples per planet-clock second over a half-open two-hour window there are **216,000 frames** in either case. Frame *spacing* on the ship is \(R/30\) seconds; an exposure of \(\epsilon\) camera-seconds integrates light from \(R\epsilon\) source-seconds. Short exposures can miss activity between samples; longer exposures can blend it. Spectral detection and conversion deal with the shifted light, not temporal aliasing. A design rate of \(30R\) camera-fps supplies 30 sample times per ship-second, **not** a guarantee of resolving every action. Encoding, losses, metadata and storage still matter.

If the stored timestamps schedule two hours, playback at that schedule takes two hours on the playback clock, even aboard Ship 1. A dense forty-year record sampled at 30 per ship-second and shown at 30 per playback-second would take forty years. Stretching the sparse file to that duration creates no missing observations. These are **FORCED_FROM** the respective acquisition and playback schedules, not two predictions for the same schedule.

**Worked recovery example — PROVED; STRUCTURAL RESULT.** Suppose the target is an ordered light/dark readout from three sampled frames, the finite test list is the eight bit triples, and only the count of light frames survives as summary. Count one could mean `001`, `010`, or `100`; count two also has three possibilities. For full ordered recovery the worst fibre therefore needs three side codes. One bit fails; two bits suffice: send the index in the shared lexicographic list for that count, and let the decoder look up `(count, index)`. For the count itself, zero side bits suffice. This is `side_bits_iff`, not a new gerund theorem. It is exact on the eight triples, not on everything the man did. Neither a copied count nor annual rings constitute a complete life record; rings need an annual calibration, while forty copied plants alone need not be forty sequential generations.

For an actual time bound, **choose** the recovery target, side information, encoder, shared codebook and decoder, and a channel with maximum usable throughput \(\mathcal B\) bits per **receiver-clock second**. If \(L\) bits must cross that channel for the task, \(T_{\rm receive}\ge L/\mathcal B\); for variable throughput require \(\int\mathcal B\,d\tau_P\ge L\). Include information-bearing arrival times, end signals, and other side channels in this accounting or explicitly disable them. A source stream of \(b\) bits per ship-second demands \(Rb\) bits per planet-second if received losslessly at the mapped rate. Source age alone sets neither \(L\) nor \(\mathcal B\). A universal forty-year receiving-time floor is **REFUTED** under the stated comparison class.

### 4. A small stationary gap has a support cost

**PROVED conditionally; PHYSICAL BENCHMARK.** Choose the Schwarzschild exterior, \(r_s=2GM/c^2\), static clocks on the same radial line at \(r_M>r_P>r_s\), and
\[
ds^2=-N^2c^2dt^2+N^{-2}dr^2+r^2d\Omega^2,\qquad N=\sqrt{1-r_s/r}.
\]
Here \(r\) is **areal radius**, defined by sphere area \(4\pi r^2\), not proper distance from a centre. \(r_M-r_P\) is a coordinate gap. Choose
\[
\ell(r)=\int_{r_s}^{r}\frac{dr'}{N(r')},\qquad
D_1=\ell_M-\ell_P .
\]
These are proper radial distances on the static slice. For \(D_2\), \(r_P\), \(r_P-r_s\), and \(\ell_P\) respectively mean areal radius, coordinate horizon excess, and proper horizon height. Distance to a *material surface* needs a surface and its geometry. A hovering point clock is not an ordinary orbiting planet.

The static observer’s proper acceleration is
\[
a=c^2\frac{d\ln N}{d\ell}=\frac{c^2r_s}{2r^2N}.
\]
Near the horizon, \(\ell\simeq2\sqrt{r_s(r-r_s)}\), so \(N\simeq\ell/(2r_s)\) and \(a\simeq c^2/\ell\). With **both** endpoints in that regime,
\[
\ell_P\simeq \frac{D_1}{R-1},\qquad a_P D_1\simeq (R-1)c^2 .
\]
These give the table’s 10 m values (about \(1.61\times10^{20}g\) in V and \(1.74\times10^{16}g\) in H). The upper clock here is **not** at infinity. A huge hole reduces tidal curvature near its horizon; it does not reduce \(c^2/\ell_P\) at fixed small proper height. Free fall removes the hover requirement by changing the experiment.

For the task “realise fixed \(R>1\),” among ideal static point-clock pairs with cost \(D_1\) and no support cap, the infimum is zero, not an attained positive minimum. If the stationary acceleration **throughout the comparison interval in space** is bounded by \(a_{\max}\), then exactly
\[
\ln R=\int_{\ell_P}^{\ell_M}a\,d\ell/c^2
\quad\Rightarrow\quad
D_1\ge c^2\ln R/a_{\max}.
\]
At \(1g\) these necessary bounds are about 11.70 light-years (V) and 2.90 light-years (H), not feasibility or optimality claims. Finite bodies, support and survival would change the comparison class.

For a **circular timelike geodesic** in this exterior, \(\Omega^2=GM/r^3\) and \(d\tau/dt=\sqrt{N^2-r^2\Omega^2/c^2}=\sqrt{1-3GM/(rc^2)}\). The stable branch ends at the marginal orbit \(r=6GM/c^2\). Thus the limiting **distant static clock / orbit clock** factor on that branch is \(\sqrt2\). It is not a limit on hovering pairs, arbitrary motion, or Kerr orbits.

### 5. Keep both terms in the everyday control

**PROVED to leading weak-field order; PHYSICAL BENCHMARK.** Relative to a seated, stationary reference in the nonrotating near-Earth approximation,
\[
\Delta\tau_J-\Delta\tau_W\simeq \frac1{c^2}\int
      [g\,\Delta h(t)-v(t)^2/2]\,dt .
\]
For a ballistic rise \(H=10\,\mathrm{ft}=3.048\,\mathrm m\) from and back to reference height, \(T=2\sqrt{2H/g}\). The trajectory has mean height \(2H/3\) and \(v^2/2=g(H-h)\). Hence the jump clock ends **ahead** by \(gHT/(3c^2)\simeq1.75\times10^{-16}\) s over \(T\simeq1.577\) s. The whole front-door story also needs the walking speeds, heights of the actual clocks, takeoff and landing profiles, reference motion and, for a more accurate calculation, Earth rotation and potential. The jump number is calculated, not measured. Primary experimental context for the two clock effects is [Chou et al., *Science* (2010)](https://doi.org/10.1126/science.1192720); for millimetre-scale redshift, [Bothwell et al., *Nature* (2022)](https://doi.org/10.1038/s41586-021-04349-7).

## What remains for a calculus

**Main route P — ASSUMED, PHENOMENAL STARTING TERM.** Start with *this distinguishing, thus*: the manner is given demonstratively **in exercising** the distinction, not selected from a previously supplied catalogue. Introduce a local handle with that exercise. A unit means one undecomposed instance for this model, not a quantity of experience. Use the following restriction: renaming the handle preserves the very same use; quotation can preserve its content but does not pass its first-person warrant to a reader. Reading, **if exercised**, can introduce a locally demonstrated distinguishing of its own. A new spelling cannot do that work. A literal report such as “he was in despair” can be read even if its claim is false.

This is a rule about what licenses a judgement, not a claim that unreported acts lack presence. It distinguishes four things even in a silent recording: a presentation of absence, absence of a specified event under a protocol, missing evidence, and the proposed absence of experience. None can stand for all the others. Local order of introduction is not physical time. No permanent subject, global history, probability law, or complete possibility inventory is needed. Clock offsets, rate scales and physical calibration above have distinct jobs; no common phase, weighting law, action boundary term or phenomenal identification was derived along with them.

**Serious alternative U — CONJECTURE, BRIDGE CLAIM.** Give occurring distinction **priority in the order of specification**, not temporal priority or established metaphysical precedence. Introduce the local exercise once; ask for two partial interpretations of that same exercise, one into retained distinctions and one into first-person articulations. Both must respect renaming; neither may identify exercises merely because their quotations coincide. U would improve on P if a rule of the undivided exercise constrained a *particular manner comparison* without simply importing the P starting meaning into the second interpretation. With only the first interpretation it is a record calculus.

**Route D** would instead define a candidate from non-experiential terms and justify precisely why its invariant identifies a phenomenal manner. It is not refuted in general. What is **NOT_DERIVABLE_UNDER_STATED_TERMS** is a determination of a wholly unconstrained fresh predicate from the old terms alone: on a nonempty test carrier its empty and full expansions agree on the old data. That formal pair is not evidence of actual philosophical zombies. Likewise, Jeremy’s objection to AGI and ASI as undefined absolutes is his stated position about the notions themselves, not merely a certification objection and not a proved universal theorem.

**Exact remaining question — CONJECTURE, BRIDGE CLAIM.** For a directly exercised reunion distinction \(u\) and a separately exercised replay-reading \(v\), what licenses the judgement *\(v\) matches \(u\) in this demonstrated respect of how it was present*? A candidate rule must be invariant under renaming either handle, must not fire from equality of decoded content alone, and must distinguish a present act of judging a match from participation in the earlier act. It need not declare all such matches false.

**Strongest objection.** The P restriction stops an invalid inference, but two readers can obey it identically while “thus” specifies nothing comparable between them. Even an honest later judgement of likeness demonstrates how the comparison seems *now*; it need not establish the earlier manner. That is the missing positive rule. Defining the target instead as “can the reader output the correct description?” silently replaces it with `descends_iff_fibre_constant`.

## Stopping verdict and executive handoff to G02

**Freeze the physical and report contract; do not implement a new module.** Source duration, acquired samples, recoverable distinctions, the act of reading, and the particular manner of being present are five different inputs or conclusions. Use V for forty years and H for forty hours, each against two planet-hours; carry travel terms and the retarded source interval explicitly. Reuse the pinned report theorems for every decoder claim.

**One bounded next action:** on paper, apply one proposed manner-match rule to a directly exercised distinction and its faithfully quoted replay, with the same quotation also available as a literal lacking an originating exercise. Name the premise that licenses a match in the exercised case but not from the literal alone. If that premise merely stipulates the answer, return **OWED**. No inference of absent experience is required. The bridge is **NOT_PROVED**; the suggested gerund rule is **NOT_IMPLEMENTED** here.

No repository changes, build, delegated model calls, or external tool runs. Spend, elapsed time, and runtime configuration: unavailable.