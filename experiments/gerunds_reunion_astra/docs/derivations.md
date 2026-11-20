# Reunion derivations and Astra runs

[Case M schedule](#case-m-schedule) · [Payoff](#case-m-payoff) · [Independent checks](#independent-encounter-checks) · [The Living Decision](#the-living-decision) · [Astra run records](#astra-run-records)

The four worked sections below retain the timing arguments, payoff derivations, falsification controls and local branch calculation. The [paper](../paper.md) states the claims. The [encounter receipt](evidence/encounter_module_replay.json) and [Living Decision and lamp receipt](evidence/lamp_module_replay.json) identify the inputs from the earlier Lean and Rust runs. The [decision review replay](evidence/decision_review_replay.json) records the five Python controls and the two revised Rust suites.

## Astra run records

[Download or open the run archive](evidence/astra_runs.zip). Under `runs/`, each Markdown file opens with a reviewed summary, followed by the full submitted prompt, including its supplied context, and the complete public reply. The 21 records follow the order of the eleven-run manifest and then the ten-target manifest. The [original directory](https://github.com/dbccpage/omega_codex/tree/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations) retains the original request and response envelopes, output files and their hashes at commit `c9665e6c62639af8194830772e49c2aa2526c7df`.

From the repository root, use the run's lowercase ID to print its record. The second command lists the run records and evidence members.

On Windows, the bundled `tar.exe` reads ZIP archives.

```powershell
tar -xOf experiments/gerunds_reunion_astra/docs/evidence/astra_runs.zip runs/g03_addendum.md
tar -tf experiments/gerunds_reunion_astra/docs/evidence/astra_runs.zip
```

On systems with GNU tar, use `unzip`.

```sh
unzip -p experiments/gerunds_reunion_astra/docs/evidence/astra_runs.zip runs/g03_addendum.md
unzip -l experiments/gerunds_reunion_astra/docs/evidence/astra_runs.zip
```

### Initial runs and follow-ups

#### G01

**Clocks and the reunion recording.** Which interval of life on Ship 1 reaches the planet camera, and what can the recording preserve? The stationary examples give source-to-receiver duration ratios of 175,320 for forty years in two hours and 20 for forty hours in two hours. Propagation sets the offset and sampling limits what the camera records. These are conditional physical benchmarks. A later reading has its own occurrence, even when the film suffices for the specified task. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_output.md)

#### G02

**Naming and the retained foil.** Can naming be modeled as an exercised distinction in which one aspect stands out while another remains present? The response constructs a figure-and-foil model and shows that the public response can omit which distinction was exercised. The still-given foil is a stipulated term of this example. The addendum revises the algebra and leaves the experiential proposal open. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g02_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g02_output.md)

#### G03

**Challenging the first model.** Can the same words at reunion justify composing two exercises of a distinction? Four exercises show a middle splice that fails when the intermediate occurrence changes despite identical wording. Camera controls separate the original event, its record and later readings. This is the initial challenge. Its Bell-readiness verdict concerned the proposed accent rule. G05 and G09 address different Bell questions. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g03_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g03_output.md)

#### G04

**What the replay can distinguish.** Can a short replay decide which earlier exercise a comparison is about? Three stipulated histories give the same public input. A truthful extra tag needs two values for the two-history task and three values for the three-history task. The manually checked finite counterexample prices a fixed decoder and those histories. The tags presuppose a way to obtain the missing distinction. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g04_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g04_output.md)

#### G05

**Bell coordination and selection.** What can local strategies achieve when every scheduled CHSH trial is scored? The sixteen deterministic local assignments obey the CHSH bound. A selection example reports 4 on retained double clicks and 3/2 on all issued trials. The flat timing margin exceeds 3.09 microseconds on the specified windows. Detector-efficiency conclusions depend on the erasure law. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g05_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g05_output.md)

#### G06

**Paleness, outline and what stands out.** Does selecting the same figure, with the same shade ordering, settle how the figure stands out? The grey-card comparison separates the chosen centre, operative foil, shade order and predicted sign. Someone could pick the centre because its outline stands out. The Group 7 checker could pass corrupted signs. The tonal account remains a conjecture requiring a participant’s evidence. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g06_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g06_output.md)

#### G07

**First comparison with Neon.** Does a phase computed from the reunion tally preserve the distinction between 40 and 2? The modulo-19 example sends 40 and 2 to the same phase. The first comparison lists the repository evidence needed to interpret that collision. The request contained an unexpanded revision placeholder. Use the later pinned Neon run for the source-specific conclusion. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g07_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g07_output.md)

#### G03 addendum

**Repairing the middle splice.** Which maps and retained source links make the figure-and-foil comparison composable? The pointed-pair XOR rule and its transported reindexing each pass 32 finite checks. A changed middle or non-bijection supplies counterexamples. The algebra holds under the stated terms. The external link and still-given foil remain stipulated. The original verdict was “Candidate — REVISE.” [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g03_addendum_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g03_addendum_output.md)

#### G06 followup

**Reconsidering the tonal prediction.** What observable claim would distinguish a prediction about paleness from a shade ranking or an outline-based choice? A predicted sign can survive an undecided judgment when the entry terms hold. That sign does not determine which feature was conspicuous in the original look. The clarification distinguishes G03’s co-givenness from G06’s tonal proposal. A later comparison may itself change what stands out. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g06_followup_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g06_followup_output.md)

#### G07 pinned neon

**Phase on the pinned reunion paths.** On the supplied Neon revisions, exactly when does the phase report separate the two reunion tallies? On the two-route codebook the phase separates 40 from 2 precisely when the phase of their difference, 38, differs from the carrier unit. This prices the specified phase report. Physically calibrating the clock or identifying a person’s experience requires additional terms. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g07_pinned_neon_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g07_pinned_neon_output.md)

#### G09 bell marginal integration

**Integrating the Bell marginals.** Does Omega already have the positive local-completion machinery needed for the finite Bell example? The existing sixteen-row local model suffices. The scaled 8/3 table is excluded while the uniform control admits a completion. A violation in one orientation is sufficient for exclusion. Passing that single inequality does not characterize all local tables. The review also records a stale script hash. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g09_bell_marginal_integration_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g09_bell_marginal_integration_output.md)

### Ten research targets

#### T01

**Occurrence substitution.** When can a delivered report replace an earlier occurrence for a specified operation? A copied reference can preserve the source for a later task. Two histories with the same public words can still disagree on whether a comparison leg is available. The verified T01 module subsequently checked nine declarations. Experiencing the source and reading its report remain distinct. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_occurrence_substitution_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_occurrence_substitution_output.md)

#### T02

**Continuation preservation.** What additional message preserves the permitted next moves in the finite depth-two example? With the tally available and one shared decoder, three continuation profiles require a ternary message, representable in two fixed bits. The lower bound is for these profiles, this decoder and the stated message cost. The construction is a paper result. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t02_continuation_preservation_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t02_continuation_preservation_output.md)

#### T03

**Duration calibration.** Which clock terms turn a path tally into forward elapsed ticks while permitting signed comparisons? The flat-rate construction gives nonnegative forward histories. Comparing a return leg with algebraic path reversal gives different readings. The repaired T03 module subsequently checked six declarations. The original proof fails at line 59, column 6. General physical calibration remains open. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t03_duration_calibration_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t03_duration_calibration_output.md)

#### T04

**Quantum-clock readout.** What does a two-path experiment actually read when the internal clock accumulates phase? Changing preparation or the energy gap changes the overlap and port visibility. A phase-bearing energy eigenstate can retain full visibility. The four case-H controls distinguish phases, record overlap and visibility. Their interpretation depends on the prepared state and readout. The derivation is on paper. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t04_quantum_clock_readout_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t04_quantum_clock_readout_output.md)

#### T05

**Scalar extension.** Which CHSH repair and signed-weight arguments survive a change of scalar domain or orientation? The response extends the signed-weight argument across CHSH orientations under the specified scalar operations and order. The encounter uses the rational fixture. The broader extension is a paper derivation. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t05_bell_scalar_extension_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t05_bell_scalar_extension_output.md)

#### T06

**Born table and repair costs.** Which exact cells do the quantum observables produce, and what does it cost to fit the local or signed model? The sixteen cells fix denominator 20 and score 14/5. The optimal local cell distance is 4/5, giving uniform-input total variation 1/10 at positive normalization. The signed repair has negative mass 1/5. The verified T06 module subsequently checked fourteen declarations. The score alone does not identify the full table. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t06_tsirelson_quantum_repair_costs_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t06_tsirelson_quantum_repair_costs_output.md)

#### T07

**Complete Bell coupling.** Can all compatible binary pair tables be joined into a positive joint table, including biased single-site marginals? The construction uses the eight CHSH inequalities to overlap two feasible intervals and glue a sixteen-weight table at a common endpoint. The finite proof assumes positivity, normalization and no-signalling. The proposed general Lean construction has paper status. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t07_complete_bell_coupling_fine_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t07_complete_bell_coupling_fine_output.md)

#### T08

**Loss and efficiency.** Do equal detector efficiencies determine the score when every issued trial stays in the denominator? At single-detector efficiency 1/2 the 8/3 fixture gives 7/6 under independent erasure and 7/3 under shared all-or-none erasure. The joint click law matters even when the single rates agree. This is a paper calculation under the specified fallback. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t08_loss_channel_efficiency_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t08_loss_channel_efficiency_output.md)

#### T09

**Curved causal envelope.** Can a signal reach the opposite outcome within the specified curved-spacetime detector windows? The stated Case V detector schedule has a smaller lower-clock margin above 573 femtoseconds. Advancing the planet choice by 3 picoseconds permits a signal. The radial causal proof is analytic. Case M supplies a separate calculation for full human decision windows. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t09_curved_spacetime_causal_envelope_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t09_curved_spacetime_causal_envelope_output.md)

#### T10

**Experiential manner.** Does knowing which syllable differs determine how the unsaid alternative entered the experience of naming? The same formal mismatch fits an opening-contrast account and a whole-beat account. Asking about the opening can change its prominence. The structural comparison survives. The experiential bridge remains open, and these exercises were assistant proposals. [Original request](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t10_experiential_manner_bridge_request.json) · [Public reply](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t10_experiential_manner_bridge_output.md)

## Archived evidence

The archive’s `evidence/` directory holds the two unchanged manifests, nine historical verification receipts, the N2–N4 evidence bundle and the original six-prompt audit. Its two source-section links use the original derivation layout. The [pinned reading copy of the audit](https://github.com/dbccpage/omega_codex/blob/89d49482917f2dd71230c7fa04dc7e04040895ed/experiments/gerunds_reunion_astra/living_decisions/living_decision_reasoning_and_timing_audit.md) points those two links to the same passages at the pinned revision. Its [audited derivation](https://github.com/dbccpage/omega_codex/blob/89d49482917f2dd71230c7fa04dc7e04040895ed/experiments/gerunds_reunion_astra/living_decisions/living_decision_derivation_audited_source.md) retains the source bytes cited in the audit. The current encounter receipt moved byte-for-byte to the [target evidence directory](evidence/encounter_module_replay.json). Its recorded output path identifies where the gate first wrote it.

To inspect a historical receipt directly, substitute its filename in this command. The manifests and the earlier Lean gate use the paths and source digests recorded at the time. [Eleven-run manifest](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/run_manifest.json) · [Ten-target manifest](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/next_ten_targets_manifest.json) · [Historical checker limitations](review_findings.md#verification-record-and-checker-defects)

```powershell
tar -xOf experiments/gerunds_reunion_astra/docs/evidence/astra_runs.zip evidence/t01_t03_t06_lean_gate_receipt.json
```

## Case M schedule

A and B share a cabin on S1. A sees a cue change, B checks it, and they have 92.12 seconds on their cabin clock to decide what to do. They can agree on the color and still disagree about authorizing a rescue command for someone they know. Bob has his own input and about 96.04 seconds on S3. Their two committed commands reach the rescue controller on S1 in time for one joint operation. C, at a lower radius on S2, records this encounter about fifteen days later. The camera’s closing deadline makes a measurable difference to which footage C can accept.

### Geometry and living conditions

Choose the vacuum exterior of a quiet, isolated, nonrotating spherical source G. The three station centres share one radial line. During the events on each station its engines hold it at fixed radius and angles. Use Schwarzschild time \(t\), measured in seconds at infinity, \(u=r/c\) in light-travel seconds of **areal coordinate**, \(K=r_s/c=100{,}000\) s, \(f(u)=1-K/u\), and \(N=\sqrt f\). All three stations are outside the horizon. The metric and ordinary causal propagation in this exterior are physical terms. The formulas below follow from those terms. [G01, §§2, 4](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_output.md) · [Tong, General Relativity, §6.1](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html)

| Station | \(u\) | Centre lapse \(d\tau/dt\) | Proper acceleration while holding station |
|---|---:|---:|---:|
| C, S2 | \(625K/49\) | \(24/25\) | 9.60 m/s² |
| A and B, S1 | \(2500K/99\) | \(49/50\) | 2.40 m/s² |
| Bob, S3 | \(u_1+300\) | \(N_3=\sqrt{1-K/(u_1+300)}\simeq0.98000240\) | 2.40 m/s² |

The acceleration is \(cK/(2u^2N)\). Even at C, the radial free-fall tidal acceleration difference across 2 m is about \(2K/u_C^3=9.6\times10^{-14}\) m/s² (the factor 2 here is the body length in metres). The people can sit, speak, and operate controls at these accelerations. Use prepositioned, pressurized cabins with life support, station keeping and adequate shielding in the stipulated quiet environment. S1 needs to hold through the rescue gate, S3 through transmitting its packet, and S2 during the predicted reception. No crew needs to hover for the entire light flight. The benchmark assumes earlier clock transfer, pointing, sufficient photon flux, pre-distributed pairs and faithful local quantum storage and readout. No deployment, human trial, link budget or achieved error bound is reported.

### The scheduled events

Use \(\tau_1=(49/50)t\), \(\tau_3=N_3t\) as local clock labels during each dwell. Set C’s clock label to zero at the first received opening mark, so \(\tau_C=(24/25)(t-D)\) during reception. \(D\) is the inward propagation delay derived below. These independently set origins allow the parties to compute events on their own clocks. Include both participants and all input generators, sensors, cables and latches on their respective wing. Timing guards allow one coordinate second either side of nominal input and latch times. A and B sit a few metres apart at essentially the same radius. The quoted human durations are nominal station-clock durations for seated participants.

| Actor and site | Coordinate \(t\), seconds | Local clock, seconds | Event |
|---|---:|---:|---|
| A/B, S1 optical head | 0 | 0 | Opening mark in the video of their shared cabin. |
| A/B, S1 | 2 to 60 | 1.96 to 58.80 | First access to fresh cue \(x\). A points it out, B checks what it means, they can correct a misreading. At 60 the local instrument measures the selected setting. |
| A/B, S1 | 60 to 96 | 58.80 to 94.08 | They see the result, discuss the separate rescue command and commit \(a\) at 96 under the stated policy. The physical latch closes even on refusal. |
| Bob, S3 | 4 to 65 | \(4N_3\) to \(65N_3\) | First access to fresh \(y\), interpretation, then local measurement at 65. |
| Bob, S3 | 65 to 102 | \(65N_3\) to \(102N_3\) | Bob considers the consequence, then commits \(b\) or registers refusal at 102. |
| A/B, S1 optical head | 100 | 98 | Closing mark seals the frames showing the cue, discussion and commitment. |
| A/B and Bob, wing endpoints | [1,97] and [3,103] | [0.98,95.06] and \([3N_3,103N_3]\) | Outward timing guards from first physical access to final physical latch. Each station dispatches its sealed settings/actions or failure packet from its centre terminal within one more coordinate second. |
| Rescue controller, S1 | 430 | 421.40 | Both packets can be present. The controller applies the protocol’s compatibility rule and selects the stipulated rescue response here. |
| C, S2 recorder | \(D\) to \(D+100\) | 0 to 96 | C receives the opening and closing marks on two radial light rays. C’s footage gate closes at 97 local seconds, \(t=D+97/(24/25)\). |

From fresh input to action the nominal intervals are \((96-2)49/50=92.12\) s and \((102-4)N_3\simeq96.04\) s. These include actual time for attending, checking, measuring and committing. The scored policy requires faithful use of the settings and outcomes. Refusal, override, late action and misreading remain possible events whose scoring must be specified. Equal cue judgments, identical action bits, and agreement in how it felt are three different claims.

### What C receives

In the chosen units the metric gives \(ds^2/c^2=-f\,dt^2+du^2/f+u^2d\Omega^2\). At constant position \(d\tau=Ndt\). A direct radial light ray between \(u<v\) takes coordinate time

\[
T(u,v)=\int_u^v\frac{dw}{1-K/w}=v-u+K\log\frac{v-K}{u-K}.
\]

Thus \(D=T(u_C,u_1)\simeq1{,}322{,}165.66\) s (15.30 days). A frame received at \(t\) was emitted at \(t-D\). Repeating this map for two successive wave crests gives \(\nu_C/\nu_1=N_1/N_C=49/48\), a blueshift. Use a staffed recorder on S2 and an optical head on S1 viewing the cabin, encoding frames and transmitting a directed stream with the source timestamps and calibrated color-channel labels. The receiver accepts the shifted carrier band and decodes the frames. For a source pilot of wavelength 630 nm the corresponding received wavelength is \(630(48/49)\simeq617.14\) nm. Recover the source wavelength by multiplying the received wavelength by \(49/48\). The chosen optical carrier and the crew’s felt color have separate roles. T01 distinguishes the sourced event, the delivered recording and C’s later reading. [T01 adapter](../lean4/T01Verified.lean)

**Camera deadline.** To retain a sealed rescue record C needs both marks within 97 local seconds of the opening mark. The source sequence occupies 98 source seconds. The stationary GR prediction is \(98(48/49)=96\) receiver seconds and the sealed recording qualifies. Compare the equal-rate timing approximation which copies the source elapsed seconds to the receiver while keeping the first arrival, source sequence, final mark and receiver gate fixed. It predicts 98 receiver seconds and rejects the same record as late. A total uncertainty of at most 0.25 C seconds on the measured elapsed time relative to the gate preserves both decisions, with at least 0.75 s to spare on either side. This is a named calibration comparison. A separate experiment would be needed to distinguish curvature from every accelerated flat-space construction.

### Why a direct signal or a relay arrives too late

Let \(U=u+K\log((u-K)/K)\) be the optical radial coordinate in seconds. For every future causal path the metric gives \(dt\ge |du|/f=|dU|\). Integrating over every leg, including waiting and changes in direction, gives \(\Delta t\ge\sum|\Delta U_i|\ge|U_{\rm end}-U_{\rm start}|\). The direct radial null ray attains the centre-to-centre distance. A relay via C adds twice \(D\) to a centre-to-centre direct trip if it forwards immediately. Angular detours, moving relays and ordinary processing also obey the bound. [T09’s full-window method](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t09_curved_spacetime_causal_envelope_output.md)

For the two wing centres \(1<1/f(w)\le 2500/2401\) on the connecting segment, so \(300<T(u_1,u_3)\le300(2500/2401)<313\) s. The exact integral gives 312.3691 s. Bound each cabin endpoint, including any accessible upstream line, within 0.5 s in \(U\) of its station centre. This deliberately loose spatial allowance puts **every** cross-wing flight above 299 s. In one coordinate time system the earliest arrival minus the latest opposing commitment is therefore

| Current information | Earliest arrival bound | Latest opposing latch | Margin |
|---|---:|---:|---:|
| S1 cue to Bob | \(>1+299=300\) | 103 | **\(>197\) s** |
| Bob’s input to S1 | \(>3+299=302\) | 97 | **\(>205\) s** |

The input generators must have no earlier accessible precursor carrying the trial bit. Independence from the shared preparation and the other wing’s input is a further protocol term. **Negative control:** expose Bob’s very same current bit upstream and transmit it from the S3 centre by \(t=-259\). Its direct ray reaches S1 before \(t=54\), before the crew measures at 60 or commits at 96. Waiting at the receiver gives a causal path into the commitment. The nominal timestamp in Bob’s log could still read 4.

Conversely, a faithful dispatch from S3 by \(103+1\) arrives at the S1 centre before \(104+313=417\). S1’s own packet is there by 98. The fixed gate at 430 lies in both commitments’ causal future. The controller can act on the settings and commands there. C’s footage records an earlier event and travels separately.

### Which result was checked

Sources inspected at Omega commit **f002afe8920a7a2fa151f5411a3f1e33bd8b5855** include G01’s stationary optical transfer, T09’s detector-window comparison, repaired T03’s positive forward histories and DER-384’s event matches. T03’s duration proof uses its stated flat rates. DER-384 supplies the change-of-origin bookkeeping for declared matches. The Schwarzschild lapse and integral above provide the additional calibration for this one stationary dwell. Travel legs, a physical return itinerary and the general tally-to-proper-time obligation OWE-11003 remain open. OWE-11004 remains open for the people’s occurring experience. [Repaired T03](../lean4/T03Verified.lean) · [DER-384 clock comparison](../../../lean4/WitnessedDifference/ClockComparison.lean) · [DAG obligations](../../../dag/next_owed.md)

Run from the repository root:

~~~powershell
lean experiments/gerunds_reunion_astra/lean4/EncounterSchedule.lean
~~~

Pinned Lean 4.33.0 checked five statements: the upper rectangle cross-product and 299 s cabin bound, both directed timing margins, the early direct transmission, the 430 s common-future gate, and the two error-tolerant camera decisions. All five printed empty axiom dependencies. The module checks exact integer arithmetic on the bounds derived on this page. The metric inequality and the optical integral have analytic derivations here. Engineering tolerances, live participation and the controller’s rescue consequences are benchmark terms. [Finite schedule check](../lean4/EncounterSchedule.lean)

**Original comparisons.** G01’s case V retains forty Julian years (350,640 source hours) emitted over the retarded source interval and received in two C hours, \(R=175320\). Case H retains forty source hours received in two C hours, \(R=20\). Their offsets, receiver bandwidth and any reunion travel legs have to be supplied separately. Case M is the \(49/48\) recording and the human schedule above. [G01’s authoritative case table](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_output.md)

## Case M payoff

With faithful, timely commitments, the T06 resource gives compatible rescue commands on **17/20** of the probability mass over uniformly sampled input pairs. The best local strategy in DER-200's comparison class gives **3/4**. T06's explicit local repair attains that bound with the same single-wing readouts. At the S1 rescue controller both packets can be present by coordinate time 430. The stipulated rescue operation can depend on their compatibility there. [Case M schedule](#case-m-schedule) · [Lean consumer](../lean4/EncounterPayoff.lean)

### From cue to command

A and B are one wing on S1. Fix red = 0 and green = 1 for their fresh binary cue. They can compare what each saw and correct a reading before entering the setting. Bob receives a fresh binary input on S3. Both inputs are uniform and independent of each other, the previously distributed resource and any shared local strategy. Ticket A checks isolation from first physical input access through both human decision intervals, including possible relays. C receives camera footage later.

The ideal policy uses the correctly interpreted setting on each side. Each wing measures once, reads its instrument, and commits the same bit as its rescue command before the local deadline. The code for an instrument outcome is **negative → 0, positive → 1** on both wings. Each wing seals the original input, the setting actually entered, and the command or failure. The controller compares the committed commands against the **original issued inputs** on every trial. If A and B reverse which setting they enter on every trial, faithful reporting of the resulting instrument outcome yields 40/80.

A and B authorize one of the rescue manifold's two numbered inlets, \(a\). Bob authorizes one of its two numbered supply channels, \(b\). The scenario stipulates a straight connection except under the joint contingency \(x=y=1\), which requires a crossed connection. At the time-430 S1 gate, the authorized supply channel reaches inlet \(b\mathbin{\mathrm{XOR}}(xy)\). The controller enables the rescue operation only when that inlet is the one the crew authorized. This gives the specified parity rule a physical use where both packets can meet. The controller honors the committed channel selections.

A and B can agree on the cue while disagreeing about whether to authorize the command. If they override the bit on time, the controller scores the command actually sent. Refusal or a missed local latch produces a failure packet. If a required packet is absent at the registered rescue gate, the controller lacks the corresponding authorization, withholds activation and records a missing-packet failure. These events stay in the denominator. Reversing every crew command while Bob follows his instrument gives **12/80 = 3/20**. Refusing every time the crew reads 1 gives **34/80 = 17/40** with all issued trials counted. Other policies need their own outcome and timing laws. The probabilities describe compatibility across trials. Predicting the frequency of actual rescues would also require a model of the mechanism and its environment. [Reversal theorem](../lean4/EncounterPayoff.lean) · [Independent policy checks](#independent-encounter-checks)

### Where the ten percentage points come from

Let each row of the table have nonnegative integer weights summing to a common positive denominator \(D\). The row index is \(c=2x+y\). Within a row, \(j=4c+2a+b\) orders outcomes as \(00,01,10,11\). In T06 these are the eigenvalue pairs \((--),(-+),(+-),(++)\). The handoff appendix uses the opposite individual sign labels for its projectors. Converting both outcome bits by \(a\mapsto1-a,\ b\mapsto1-b\) preserves their XOR. Each displayed T06 and repair row is also symmetric under this simultaneous reversal. A single-wing reversal changes the rule's success rate. [T06 verified source](../lean4/T06Verified.lean) · [G09 cell conventions](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g09_bell_marginal_integration_output.md)

| Settings | Quantum weights / 20 | Winning mass / 20 | Local repair weights / 20 | Winning mass / 20 |
|---|---|---:|---|---:|
| 00 | 8, 2, 2, 8 | 16 | 8, 2, 2, 8 | 16 |
| 01 | 8, 2, 2, 8 | 16 | 8, 2, 2, 8 | 16 |
| 10 | 9, 1, 1, 9 | 18 | 7, 3, 3, 7 | 14 |
| 11 | 1, 9, 9, 1 | 18 | 3, 7, 7, 3 | 14 |

The existing `chshWinCount` sums the mass \(W\) satisfying \(a\mathbin{\mathrm{XOR}}b=x y\). The existing `score` adds this mass and subtracts the losing mass. The four rows contain \(4D\) units. Thus \(2W=4D+\operatorname{score}(t)\). Uniform inputs assign probability \(1/4\) to each row. With \(S=\operatorname{score}(t)/D\), the exact rational payoff is

\[
P(\mathrm{compatible})=\frac{W}{4D}=\frac{4D+\operatorname{score}(t)}{8D}=\frac12+\frac S8.
\]

`uniform_payoff` proves the cross-multiplied equality for every row-normalized table at positive denominator. Its algebra also holds for signed weights. Using the quotient as a probability requires nonnegative entries. The local comparison additionally requires a shared finite rational mixture of the sixteen deterministic responses \((a_0,a_1,b_0,b_1)\), no dependence of that mixture on the fresh settings, and no current inter-wing communication. DER-200 gives \(\operatorname{score}\le 2D\), hence \(W\le 3D\). The repair realizes 60/80. The resource realizes 68/80, an increase of 8/80. The uniform G09 local table realizes 1/2. [Payoff theorems](../lean4/EncounterPayoff.lean) · [DER-200](../../../lean4/WitnessedDifference/ChshRepairFloor.lean)

The resource comes from the \(\Phi^+\) vector functional, Alice's \(Z,X\), and Bob's \((3Z+4X)/5,(3Z-4X)/5\). DER-257's integer functional on the unnormalized vector has value 2 on the identity. The rational operator score is \(28/(2\cdot5)=14/5\). T06 evaluates the sixteen Born cells at scale 40 and identifies each with twice the corresponding numerator at scale 20. `realized_resource` uses that same table for positivity, normalization, no-signalling and the 17/20 payoff. For both it and the local repair, either setting on the other wing gives weight 10/20 to each local outcome. With faithful commitments, the local command also has that marginal. Observing their own command gives A and B no information about Bob's fresh setting. [DER-257 rational instance](../../../lean4/WitnessedDifference/TsirelsonOperatorSOS.lean) · [T06 verified source](../lean4/T06Verified.lean)

### Reuse and verification

Omega sources were inspected at `daa9cec2eb58801d859bf38ee8b737960dd1c066`. The two repositories' Lean and Rust sources were searched for CHSH win counters, payoff identities, signed scores and game-value consumers.

| Input or candidate | Scope, destination and decision |
|---|---|
| Omega DER-200, DER-257, T06 and G09 | **REUSE.** DER-200 supplies the cleared integer score, locality predicate and bound. DER-257 and T06 supply the rational state-to-table result. T06's `upperL` supplies a local model with denominator 20. G09 identifies the existing `uniformT` model. [T06 original](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t06_tsirelson_quantum_repair_costs_output.md) · [G09](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g09_bell_marginal_integration_output.md) |
| Omega `NoSignallingCore.chshWinCount` | **REUSE.** The standard XOR counter already accepts four binary coordinates. Its PR-box example compares one fixed box with sixteen deterministic strategies. **ADAPT.** The new `joint` definition reads DER-200's sixteen cells through this counter and the existing marginal functions. The general score/count identity was missing at this interface. [NoSignallingCore](../../../lean4/WitnessedDifference/NoSignallingCore.lean) |
| Omega `rational_chsh_gluing::certify_losing_masses` | Constructs symmetric rows and local repairs from four losses with total at most one. The archived Lean `RationalChshGluing.wins` also encodes the parity rule. Neither provides the general DER-200-to-T06 payoff theorem. Ticket C uses the Omega binary-box API for independent verification. [Rust repair](../../../code/cognitive_warfare/src/rational_chsh_gluing.rs) · [Archived Lean](../../../atlas/archive/100_cognitive_warfare/lean4_owed_OWE-8032/RationalChshGluing.lean) · [Ticket C](#independent-encounter-checks) |
| Incoming finite-QM at `f80d98a507de34edfb3e77527ffd59ffc73ae73b` | **ADAPT the existing affine formula.** `chsh_game_certificate()` computes \(1/2+\langle S\rangle/8\) over \(\mathbb Q(\zeta_8)\) for one optimal strategy using \((Z\pm X)/\sqrt2\). It also stores its Born probabilities and the literal classical value 3/4. `PairwiseBox::chsh` computes the signed score for rational boxes. Its zero index denotes positive on each wing. The incoming campaign uses 17/20 as a strict lower *endpoint* for its algebraic optimum. T06 attains 17/20 with the rational settings above. The new Lean theorem works directly with the imported integer weights and existing counter. The incoming Rust sources were inspected read-only. [Fixed strategy](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/code/rust/src/engine/engine_quantum_physics/src/tensor_commuting_correlation_frontier.rs) · [Coordinate and score API](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/code/rust/src/engine/engine_quantum_physics/src/finite_chsh_correlations.rs) · [Campaign endpoints](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/code/rust/src/qm/campaigns/tensor_correlation.rs) |

The historical gate at `c2459e8700cea40e0d9287dcf48fd0f267dbc50c` and the relocation gate at `3133ab2abc94473f341c7bdaed04e60379fb6135` both record T06's verified source SHA-256 `edca3aa2e5962922fd4cf69950f765e9175b52c790ed656b1ff3681885267d64`. The inspected incoming fixed-strategy file has Git blob `63c3d173c2b5a7f4c109e8c9a9db8979080637c5`. [Historical receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_t03_t06_lean_gate_receipt.json) · [Relocation receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_t03_t06_relocation_receipt.json)

The [current Lean 4.33.0 replay](evidence/encounter_module_replay.json) compiled `T06Verified` and then `EncounterPayoff`. The payoff module imports only T06. Of its ten printed theorems, `control_payoff`, `matched_marginals` and `reversed_crew_payoff` printed no axioms. The other seven printed exactly `propext` and `Quot.sound`. Integer cross multiplication retains the T06 trust footprint. [Source with all ten axiom checks](../lean4/EncounterPayoff.lean)

**Scope.** Case M stipulates people who see, hesitate, confer and decide about lives they care about. This consumer represents eligible settings, outcomes and commands, and calculates their joint compatibility under one policy. An action log leaves open what their seeing felt like, whether they endorsed the policy, and why they might refuse. OWE-11004 remains open. [Encounter schedule](#case-m-schedule) · [Open obligations](../../../dag/next_owed.md)

## Independent encounter checks

**Verdict.** The schedule and the faithful-action prediction pass the five challenges below on their stated terms. A and B can deliberate on S1 and Bob can commit on S3 before any current input crosses the wings. Under uniform independent settings and faithful commitments, the specified resource wins with probability 17/20. The specified local repair attains 3/4 with the same single-wing marginals. Both sealed packets can reach the rescue controller on S1 at coordinate time 430. These results describe one conditional decision protocol. [Schedule](#case-m-schedule) · [Payoff derivation](#case-m-payoff)

| Challenge | Independent result |
|---|---|
| Wrong payoff or resource | The Rust checker reads all sixteen entries of each table from the explicit lists proved in T06. With trial order `x,y,a,b`, denominators of 20 and parity `a XOR b = x*y`, its direct count gives 68 wins per 80 units for the resource and 60 per 80 for the repair. The signed numerators are 56 and 40. Enumerating all sixteen local bit assignments gives a best score of three settings out of four. The general mixture bound is in Lean. |
| Apparent early message | Both tables have weights 10 and 10 at each wing for every pair of settings. An actual leak in which Alice reports Bob’s new setting switches her setting-conditioned marginal from 1 to 0. The repository’s no-signalling checker rejects that control. |
| Settings, actions and missing trials | A reversed crew instrument setting gives 40/80. Reversing only the crew’s committed bit gives 12/80. Refusal whenever the crew instrument reads 1, scored as failure, gives 34/80. A local constant-zero strategy would appear perfect if the receiver discarded the 11 context. Keeping the four issued settings gives 3/4. |
| Calibration and delayed footage | Monotone rectangle sums put the retarded camera delay between 1,322,160 and 1,322,170 coordinate seconds. A 630 nm source pilot arrives at about 617.14 nm. Reversing the calibration factor when reconstructing the source gives an error over 20 nm. The source interval lasts 98 source seconds and 96 camera seconds. A 97-camera-second deadline has the opposite decision under equal rates, even allowing a total timing error of 0.25 camera seconds. |
| Full decision windows, relays and reception | Independent radial integration gives a direct centre-to-centre flight between 312.3690 and 312.3692 coordinate seconds. The actual nominal human intervals round to 92.12 and 96.04 proper seconds. With each endpoint’s 0.5-second optical allowance and the outward timing guards, both directed margins exceed 197 and 205 seconds respectively. An immediate relay through C takes over 2,644,000 seconds. Exposing Bob’s bit at time −259 reaches S1 before the time-60 measurement. A gate at time 400 can miss the latest valid Bob dispatch. The time-430 gate accepts it. |

The integral replay is a floating-point cross-check of the analytic derivation. Monotonicity gives the two rectangle sums independently of the closed-form logarithm. The proof for **every** causal relay uses the metric inequality and triangle inequality in the schedule. Lean checks the outward-rounded integer margins. The source frame that reaches C, the rescue controller’s two inputs, and C’s eventual reading are three distinct event relations. [Schedule and relay derivation](#case-m-schedule) · [Lean arithmetic](../lean4/EncounterSchedule.lean)

A and B can see the same color and disagree about the rescue. The protocol records setting and action bits and includes every issued trial. Someone can refuse for reasons the bits never record. No input to this checker asserts that either person experienced a color, that their experiences matched, or that their decision was willing. Passing the check leaves the experiential account in OWE-11004 open. The Case M clock calculation covers the specified stationary dwells. OWE-11003 still includes the relation between a general passage tally and a physically calibrated history. [Open obligations](../../../dag/next_owed.md)

### Replay

From the repository root on Windows with Rust installed, use a fresh executable in the temporary directory.

```powershell
$encounterExe = Join-Path ([IO.Path]::GetTempPath()) ("encounter_controls_" + [guid]::NewGuid().ToString("N") + ".exe")
rustc --edition=2021 --test experiments/gerunds_reunion_astra/code/rust/tests/encounter_controls.rs -o $encounterExe
if ($LASTEXITCODE -ne 0) { throw "Encounter controls did not compile" }
& $encounterExe --test-threads=1
if ($LASTEXITCODE -ne 0) { throw "Encounter controls failed" }
```

On 2026-11-20 UTC, rustc 1.99.0 on Windows x86-64 ran five tests. Five passed, zero failed, zero ignored. The baseline was Omega commit `daa9cec2eb58801d859bf38ee8b737960dd1c066`. The adapter calls the repository’s binary-box validity, marginal, no-signalling, correlator and CHSH functions directly. Its test-only reader expects the two listed theorem statements in this exact T06 source. The Lean gate separately establishes that the lists equal the resource and its attaining local extension. [Rust controls](../code/rust/tests/encounter_controls.rs) · [Repository binary-box API](../../../code/rust/src/spine/information/no_signalling_core.rs) · [T06 source](../lean4/T06Verified.lean)

| File replayed or inspected | SHA-256 (file bytes) |
|---|---|
| Rust challenge | `4fb05e60346fcbd5e6801451472381142270d4cc4ed2d903f83d60c2d0ef0d6a` |
| Repository binary-box API | `291ac3a1632884430d634f42eb37a92acce7dccdde01b149689793848a5d68c3` |
| T06 verified Lean source | `edca3aa2e5962922fd4cf69950f765e9175b52c790ed656b1ff3681885267d64` |
| Original T01/T03/T06 gate receipt | `a7a55f520187ade6bf7b0e8f7b5f15e315fe99994fbc2cdb5fe2a341fbcc3046` |
| Combined Case M Lean gate receipt | `750fd13a83d5541ce8dfd5a25e2fab3499c1365a3e028e41719a8abaeddfcf77` |

The original receipt at `c2459e8700cea40e0d9287dcf48fd0f267dbc50c` binds this T06 file hash and records its verified source passing. Of the fourteen printed T06 declarations, five have no axiom dependencies and nine list `propext` and `Quot.sound`. The Rust result is a separate finite replay. Stage A supplies the schedule and Stage B consumes the existing state-to-table result. Physical realization, human decisions and rescue outcomes are terms of the thought experiment. [Historical gate](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_t03_t06_lean_gate_receipt.json) · [Relocation gate](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t01_t03_t06_relocation_receipt.json)

The combined gate binds the current schedule and payoff Lean source digests and records all five schedule and ten payoff declarations passing. The original T03 verbatim control still exits 1. The final action policy also records original issued inputs separately from entered instrument settings. The controller evaluates a wrong-setting trial against the original inputs and records a missing authorization as a failure at the time-430 gate. These are the policies exercised above. [Combined Lean gate](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/encounter_lean_receipt.json) · [Receiving policy](#case-m-payoff)

## The Living Decision

A and B have about fifty minutes on their ship to decide which rescue command to authorize. A expects Bob to have received their cue by his deadline and proposes sending zero. B checks the clock program and the signal path. The cue will reach Bob **2.45 hours after he has committed**, so he will use their previously agreed quantum fallback. A can come to see why B is right and still be afraid to authorize the command.

| Situation | Probability of compatible commands |
| --- | ---: |
| Curved schedule, both wings use the calibrated quantum procedure | **17/20** |
| Curved schedule, best noncommunicating local classical strategy | **3/4** |
| Curved schedule, crew sends zero while Bob uses the fallback | **1/2** |
| Flat comparison with the same proper-clock programs, both use communication | **1** |

The quantum resource accounts for the ten percentage points from 75% to 85%. Switching the crew from zero to the agreed measurement while Bob measures raises success from 50% to 85%. A’s uptake of B’s timing reason supplies the motivation in the stipulated human episode. These are probabilities for the declared ensemble of trials. The source that sends the cue, the clocks and the receiving interlock below specify a different experiment from [case M](#case-m-schedule).

### 1. What the participants agree to

C, on S2 at the supported observation site P, first generates a uniformly random bit $x$, authenticates it and broadcasts it outward. C also films S1. On S1, A and B attend to the same optical presentation, compare readings and enter setting $u$. On S3, Bob generates his independent fair bit $y$ at his cutoff. The recorded crew action $a$ and Bob’s action $b$ become physically irreversible at their respective latches. A prior source copy, precursor, or leaked random seed would change the available information.

Before separation they agree on two procedures. If Bob has authenticated the current $x$ by his cutoff, he computes $b=xy$ and the matching crew command is $a=0$. Otherwise he measures his half of the shared pair using $y$. On this branch the matching crew procedure measures with $u=x$ and commits the resulting bit. The crew predicts Bob’s branch from local evidence. Its prediction cannot change what has arrived at his station.

At Bob’s station an engineered rescue interlock receives sealed inputs and actions. Picture two supply channels. The linkage goes straight through unless $xy=1$, which crosses the channels. The authorized inlet $a$ and supply $b$ connect exactly when

$$
a\oplus b=xy .
$$

The interlock scores the two actual commands against the **original authenticated inputs**, including a timely override as sent. A missing command, refusal, timeout, loss of a required record or failed detection counts as a failed issued trial. Ideal rates assume successful operation throughout. The rescue itself needs a working mechanism, reserves and people able to use it. Arrival of the records, evaluation of the commands and any subsequent rescue occur at their respective sites.

The resource and both measurement frames are prepared before either fresh bit exists. Both inputs are independent of the preparation and any shared classical strategy. The specified stationary exterior has negligible backreaction, an unobstructed radial channel and ordinary causal propagation. The ships need support, shielding, life support, clock calibration, sufficient optical bandwidth, quantum storage and readout. Clocks have agreed offsets relative to the source’s zero. These are terms of the thought experiment. No participant or camera has an outside view of the others’ lives.

### 2. When can Bob first receive the cue?

Write $T_0=r_s/c=10\,000$ seconds, $\alpha=r/r_s$, $r_s=2GM/c^2$, and $N=\sqrt{1-1/\alpha}$. All three supported stations have fixed radii and angles on one radial line. Their accelerations and the leading radial tidal differences over a two-metre body are given below. P designates a supported platform. An orbiting planet would require a different worldline.

| Station | $\alpha$ | $d\tau/dt$ | Support (m/s²) | Two-metre tidal difference (m/s²) |
| --- | ---: | --- | ---: | ---: |
| C, source and camera | 100 | $\sqrt{99/100}$ | 1.506514 | $2.0\,10^{-14}$ |
| L, A and B on S1 | 200 | $\sqrt{199/200}$ | 0.375681 | $2.5\,10^{-15}$ |
| R, Bob on S3 | 400 | $\sqrt{399/400}$ | 0.093802 | $3.125\,10^{-16}$ |

The Schwarzschild metric gives $ds^2=-N^2c^2dt^2+dr^2/N^2+r^2d\Omega^2$. For a stationary clock this gives $d\tau=Ndt$. For an outward radial light ray it gives $c\,dt=dr/N^2$. Integration yields the flight time in units of $T_0$,

$$
d_{ij}=(\alpha_j-\alpha_i)+\log\frac{\alpha_j-1}{\alpha_i-1}
\quad(\alpha_j>\alpha_i).
$$

Stationarity gives the same direct delay on the reverse leg. The length scale is $r_s=2.99792458\,10^{12}$ m, corresponding to a mass of order $10^9$ solar masses. For a supported observer $u^t=1/N$ and $\Gamma^r_{tt}=c^2N^3N'$, so the radial four-acceleration is $c^2NN'$. Its proper magnitude is $a=c^2N'=c/(2T_0\alpha^2N)$. The leading radial tidal differential over body length $L$ is $2GML/r^3=L/(\alpha^3T_0^2)$. [Tong, Schwarzschild solution and radial null coordinates](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S6.html)

| Event | Coordinate time $t/T_0$ |
| --- | ---: |
| C first creates and broadcasts $x$ | 0 |
| A/B sample the continuing broadcast | $d_{CL}=100.698184975$ |
| A/B latch $a$ and transmit it | 101 |
| C receives the first and last images of their deliberation | $2d_{CL}=201.396369949$, $101+d_{CL}=201.698184975$ |
| Bob generates $y$ and checks for an authenticated $x$ | 300.5 |
| Bob latches $b$ | 300.51 |
| Earliest source copy reaches Bob | $d_{CR}=301.393841567$ |
| A/B’s latched command reaches Bob | $101+d_{LR}=301.695656592$ |
| Interlock acts at R | 302 |

The crew’s proper interval is $N_L(101-d_{CL})T_0=3010.595423$ s. Bob’s is $0.01N_RT_0=99.874922$ s. These windows cover the first available input, local interpretation, deliberation, measurement and commitment. The cue arrives $8838.415668$ coordinate seconds, or $8827.360734$ Bob seconds, after his latch.

**All causal paths.** Let $s(\alpha)=\alpha+\log(\alpha-1)$. The metric gives $dt/T_0\geq |d s|$ on every future causal path. Integrating over any series of relays gives a lower bound of $|s_R-s_C|$ by the triangle inequality. The direct ray attains it. In particular $d_{CL}+d_{LR}=d_{CR}$. The largest coordinate-time separation between the two **whole** input-to-latch intervals is $300.51-d_{CL}<d_{LR}$. They are mutually spacelike. C’s film is already available at C before Bob decides, yet its first frame, immediately forwarded, reaches R only at $2d_{CL}+d_{CR}=502.790211516$. An earlier source generation at $-T_0$ would break isolation. At the planned gate $302T_0$ both commands and original inputs can have arrived. At $301.5T_0$ the sealed crew command is still in flight. Although the original cue has arrived, every issued trial fails at this earlier gate.

**Bounds independent of decimal rounding.** For $0<u<v$, integration of $1/s$ gives the lower rectangle $(v-u)/v$ and, by convexity, the upper trapezoid $(v-u)(1/u+1/v)/2$. Thus

$$
\log(199/99)\leq14900/19701<1,\qquad
\log(399/99)\geq100/133>51/100,\qquad
\log(399/199)\leq59800/79401<1 .
$$

These imply reception before 101 at L, a margin of at least $321700/133$ coordinate seconds after Bob’s latch even with the loose lower bound, and arrival of $a$ before 302. Finite packet duration, cabin extent, clock error, authentication and processing must fit inside the relevant margins. A nominal timestamp alone cannot ensure that.

**Flat comparison.** Place inertial stationary stations at the same numerical radii with the same initial clock readings, source event and local proper-clock programs. Their flat coordinate deadlines in units of $T_0$ become $101N_L=100.747183583$ for the crew and $300.5N_R=300.124139940,\;300.51N_R=300.134127433$ for Bob. The two source flights take 100 and 300. Squaring the positive clock labels gives $199(101)^2>200(100)^2$ and $399(300.5)^2>400(300)^2$. The authenticated cue arrives **1241.399405 s before** Bob’s cutoff. The sealed crew command reaches R at $101N_L+200=300.747183583$, ahead of the interlock’s proper-clock deadline $302N_R$. Communication succeeds on all four inputs when both parties implement it and the records arrive. In the curved setting A/B’s own reception clock also supplies evidence against this flat estimate. This comparison changes the physical geometry while holding fixed specified clock programs and radius labels. It makes no uniqueness claim about curvature.

#### The same six light transfers in an accelerated flat apparatus

Keep the source, optical code, T06 resource, all issued trials and programmed proper-clock readings. Allow the three platforms to move and change their placement. Put $q_i=r_i/r_s$, $z_i=q_i+\log(q_i-1)$ and $d_{ij}=|z_j-z_i|$. For any emission reading $u$, the specified Schwarzschild stations give the earliest reception and frequency ratio
$$
R_{ij}(u)=(N_j/N_i)u+T_0N_jd_{ij},\qquad \nu_j/\nu_i=N_i/N_j.
$$

One arrangement in Minkowski space gives all six directed maps. In units of $T_0,cT_0,cT_0$, set
$$
P_i(s)=(\rho_i\sinh ks,\rho_i\cosh ks,Y_i),\qquad \rho_i=N_i/k .
$$
Each clock reads $T_0N_i s$ from the common zero. Set $s_L=d_{CL}$, $s_R=d_{CR}$, and $Y_C=0$. A single straight ray leaving C at zero with direction $(n,\sqrt{1-n^2})$ meets L and R at those times if
$$
n=f_L(k)=f_R(k),\qquad
f_i(k)=\frac{\cosh(ks_i)-N_C/N_i}{\sinh(ks_i)},\qquad
Y_i=\rho_i\sinh(ks_i)\sqrt{1-n^2}.
$$
For ordered stations let $k_{ij}=\log(N_j/N_i)/d_{ij}$. Since $d\log N/dz=1/(2q^2)$ strictly decreases outward, $k_{CL}>k_{CR}>k_{LR}$. A collinear boost fit fixes $k=k_{ij}$ for each pair, so the adjacent pairwise fits cannot share one axis. At $k=k_{CL}$, $f_L=1>f_R$. Above it both functions lie in $(0,1)$, and eventually $f_L<f_R$ because $1-f_i(k)\sim2(N_C/N_i)e^{-ks_i}$ and $s_L<s_R$. Continuity supplies the common direction. The ray hits L and then R, so it realizes the L–R delay as well. Common boosts translate every emission. Time reversal gives the reverse links. The squared interval is $\rho_i^2+\rho_j^2+(Y_i-Y_j)^2-2\rho_i\rho_j\cosh(k\Delta s)$, which is spacelike for smaller $|\Delta s|$. Successive crests give the stated frequency ratio.

Numerically $k\approx0.0003532410312$, $n\approx0.08849322$. The procedure at Bob’s cutoff, the optical cue, the camera’s delay and duration, and the conditional payoff all agree. No added delay device is needed. The physical cost of this comparison includes sustained acceleration of the platforms. The fixed-position inertial control above answers what the specified geometry changes. These two arrangements answer whether the selected records identify that geometry.

The simultaneous fit is an application of stationary light transfer and oblique Rindler rays. Coll, Ferrando and Morales derive the two-emitter maps in S.1 and S.8. Their S.16 reconstruction from a stationary user’s clock assumes the Schwarzschild-plane family. Historical priority for this three-clock fit remains open. [Two-emitter maps and S.16](https://arxiv.org/pdf/gr-qc/0607037) · [Birsin and Hasse, §2, Eq. 2](https://arxiv.org/pdf/1411.4167#page=4) · [Lenz, Ohta and Yazaki, Eqs. 13–15](https://arxiv.org/pdf/1012.3283#page=4)

#### A local acceleration measurement

**Lemma (paper proof).** Consider ordinary unobstructed vacuum light and stationary platforms on orbits of one Minkowski boost in the same wedge. Their positive boost radii and constant transverse positions are free. Every such arrangement fitting the C–L frequency ratio and reciprocal clock transfers must satisfy
$$
a_L^{\rm flat}\ \ge\
a_{\min}=\frac{c}{T_0N_L}\frac{\log(N_L/N_C)}{d_{CL}}
\ \approx\ 0.7517924009\ {\rm m/s^2}.
$$

Indeed the rate ratio fixes $\rho_L/\rho_C=N_L/N_C$. Composing the two clock maps gives a round-trip lapse $2T_0N_Ld_{CL}$ at L, so clock-zero offsets cancel. With $k=N_L/\rho_L$, each vacuum leg spans boost rapidity $kd_{CL}$. Its null interval gives
$$
\cosh(kd_{CL})=\frac{\rho_C^2+\rho_L^2+\|\Delta Y\|^2}{2\rho_C\rho_L}
\ge \cosh\!\bigl(\log(\rho_L/\rho_C)\bigr).
$$
Monotonicity on the positive axis and $a_L=c/(T_0\rho_L)$ prove the bound. Equal transverse positions attain it for the C–L data alone. The Schwarzschild value $a_S=c/(2T_0q_L^2N_L)\approx0.3756809518\ {\rm m/s^2}$ lies strictly lower because the average of $d\log N/dz$ over C–L exceeds its value at L. The explicit three-platform fit predicts about $10.6164741\ {\rm m/s^2}$ there.

With exact transfer terms and a calibrated absolute readout error at most $\epsilon$, the two predicted readout sets are disjoint whenever $2\epsilon<a_{\min}-a_S$. Thus $\epsilon<(a_{\min}-a_S)/2\approx0.1880557246\ {\rm m/s^2}$ suffices. The midpoint is about $0.5637366764\ {\rm m/s^2}$. For a rounded instrument specification, $\epsilon\le0.18\ {\rm m/s^2}$ and a threshold of $0.56\ {\rm m/s^2}$ suffice. Indeed $d_{CL}<101$, $\log(N_L/N_C)=\tfrac12\log(199/198)>1/398$, and $0.997<N_L<1$ give $a_{\min}>0.74$ and $a_S<0.376$ in the same units. An actual reading with $\hat a_L+\epsilon<a_{\min}$ excludes the declared common-boost class. Arbitrary nonstationary motion, delayed channels and uncertain transfer calibration are outside this lemma.

### 3. The resource and the cost of choosing the wrong branch

Use $\lvert\Phi^+\rangle=(\lvert00\rangle+\lvert11\rangle)/\sqrt2$, $A_0=Z,\ A_1=X,\ B_0=(3Z+4X)/5,\ B_1=(3Z-4X)/5$. All four observables square to $I$. Here $+1$ is command zero and $-1$ is command one. T06’s original table indexes its positive outcome by one. The consumer explicitly complements both measured bit indices, before building the commands. Bob’s communicating output $xy$ and the crew’s communicating zero are mission bits. [T06 realization](../lean4/T06Verified.lean) · [Existing payoff proof and matched local repair](../lean4/EncounterPayoff.lean)

On this state, $\langle A\otimes B\rangle=\operatorname{tr}(A^T B)/2$. Both single-qubit reductions are $I/2$. The binary projectors $(I+(-1)^a A_x)/2$ therefore give $P(a,b|x,y)=[1+(-1)^{a+b}E_{xy}]/4$. With $u=x$, the winning weights differ between the two source cues.

| $xy$ | $E_{xy}$ | Weights $20P$ in order $00,01,10,11$ | Winning weight |
| --- | ---: | --- | ---: |
| 00 | $3/5$ | 8, 2, 2, 8 | 16 |
| 01 | $3/5$ | 8, 2, 2, 8 | 16 |
| 10 | $4/5$ | 9, 1, 1, 9 | 18 |
| 11 | $-4/5$ | 1, 9, 9, 1 | 18 |

The four winning weights sum to $68/80=17/20$. Equivalently $p_W=1/2+S/8$ with $S=E_{00}+E_{01}+E_{10}-E_{11}=14/5$. For the same task and uniform independent inputs, a deterministic local classical strategy must pick $a_0,a_1,b_0,b_1$ before the other side’s fresh input is accessible. XORing its four desired parity equations gives $0=1$. At most three can hold, and constant zeros attain three. A setting-independent mixture cannot increase that maximum. T06 also has an attaining local repair with the same unbiased single-wing marginals. The cost measure here is probability of failing an issued trial. [Cleve, Høyer, Toner and Watrous, *Consequences and Limits of Nonlocal Strategies*](https://arxiv.org/abs/quant-ph/0404076) · [Repair table](#case-m-payoff)

If the crew chooses constant zero while Bob measures, success requires Bob’s unbiased output to equal $xy$. Its probability is **1/2** on either $x$. When both wings measure, conditioning on a measured $a=0$ instead gives success $4/5$ at $x=0$ and $9/10$ at $x=1$, from the table above. If A measures while Bob communicates, success requires A’s unbiased output to be zero, again **1/2**. Summing out the unused instrument outcome gives the same answer. Nothing locally available on the quantum branch tells Bob the new $x$.

#### Early arrival and visibility under the prescribed agreement

Let $F$ indicate actual authenticated early receipt and $\alpha=P(F=1)$ across all issued trials. In this subsection $\alpha$ denotes a branch probability. The original geometry has $\alpha=0$. A trial extension may independently shift Bob’s cutoff and latch to 301.5 and 301.51, generating $y$ at the selected cutoff. Bob sees $F$; the crew sees $x$. Conditional on either branch the inputs are independent and uniform, the shared preparation is unchanged, prior classical randomness is independent of them, and the flag does not select actions or outcomes. Every initiated trial counts.

The best classical success is $(3+\alpha)/4$. On late trials the ordinary local ceiling is $3/4$, on early trials it is 1, and the same crew rule attains both. The crew always commits zero. Bob uses zero when late and $xy$ when early. With the crew always measuring and Bob **keeping his prescribed early rule** $b=xy$, the ideal success is $(17-7\alpha)/20$. When early, winning requires the crew’s unbiased bit to be zero. Under visibility $\rho_v=v|\Phi^+\rangle\langle\Phi^+|+(1-v)I_4/4$ the white-noise fraction gives $1/2$ on late trials as well, hence
$$
p_{\rm fixed}(v,\alpha)=\tfrac12+\tfrac7{20}v(1-\alpha),\qquad
p_{\rm fixed}>p_{\rm classical}^{\max}\ \Longleftrightarrow\
7v(1-\alpha)>5(1+\alpha).
$$
At $v=1,\alpha=1/6$ both score $19/24$. These are actual trial weights, independent of the crew’s subjective $\kappa_x$.

Keep $x,y$ independent and uniform. Draw the early flag from $x$ and fresh randomness independent of $y$, the shared preparation, and any classical strategy randomness. For either $y$, set $P(F=1\mid x=0,y)=1/4$ and $P(F=1\mid x=1,y)=3/4$. The late-trial masses in input order $00,01,10,11$ are $3/16,3/16,1/16,1/16$. The optimal classical rule loses only the late $(1,1)$ row of mass $1/16$. Every deterministic local rule loses at least one late row, so its best score is $15/16$. At unit visibility the fixed procedure gives $\tfrac12[(3/4)(4/5)+(1/4)(9/10)]+\tfrac14=53/80$. The overall $\alpha=1/2$ alone does not determine these scores.

The independence from $y$ matters even with those two cue-wise rates fixed. For example, allow $F$ to correlate with $y$ and take early probabilities $(0,1/2,1/2,1)$ in the same input order. Every $11$ trial is then early. The crew sends zero, and Bob sends zero when late and $xy$ when early. That rule wins every trial.

A separate advance agreement illustrates the protocol dependence. When early, Bob may measure in the same $Z$ or $X$ basis as the crew, obtain $b'$, and commit $b=b'\oplus xy$. On an ideal $\Phi^+$ pair the same-basis bits agree, so every early trial succeeds. The amended ideal score is $17/20+3\alpha/20$ and its advantage over the same classical comparator is $(1-\alpha)/10$. Under this agreement the crew can measure in both branches. The original agreement remains the one used to investigate its reason for switching procedures.

### 4. Which procedure is warranted after seeing the cue?

Let $\kappa_x$ be the crew’s credence, after this cue and its other evidence, that Bob has authenticated $x$ by his cutoff. In each contemplated branch the shared state is still the declared state and $y$ is conditionally uniform. Branch membership does not select measurement outcomes, depend on the crew’s intervention or provide another correlated side channel. The crew decides before inspecting its outcome. Compare the same objective with equal other costs. In the ideal curved schedule the geometry fixes the actual branch. The credence represents the crew’s uncertainty about it.

Write $C$ for the communicating policy and $Q$ for the quantum policy in this calculation. Summing the two $y$-rows gives a conditional payoff for each **observed** input.

| Crew, Bob | Given $x=0$ | Given $x=1$ |
| --- | ---: | ---: |
| $C,C$ | 1 | 1 |
| $C,Q$ or $Q,C$ | $1/2$ | $1/2$ |
| $Q,Q$ | $4/5$ | $9/10$ |

Consequently $p_C(x)=(1+\kappa_x)/2$, $p_Q(0)=4/5-3\kappa_0/10$, and $p_Q(1)=9/10-2\kappa_1/5$. Subtraction gives strict preference for $Q$ at $\kappa_0<3/8$ or $\kappa_1<4/9$, respectively. At equality either policy attains the same value. The executable selector breaks the tie by sending zero. At credence $2/5$, sending zero gives $0.70$ on either input. Measuring gives $0.68$ on input zero and $0.74$ on input one. A and B can agree on what they see and have reasons to choose different procedures on different trials.

Before seeing a fair $x$, and with one common credence $\kappa$ independent of $x$, a choice between *two whole policies*, always send zero or always measure using $x$, has a different threshold. Their values are $(1+\kappa)/2$ and $17/20-7\kappa/20$, tied at $7/17$. Someone allowed to precommit to a cue-dependent rule can do better than either fixed policy. At $2/5$, that rule gives $(0.70+0.74)/2=0.72$.

#### Optimum over every binary measurement on the crew’s qubit

The comparison class here is any two-outcome positive operator-valued measurement (POVM) on the crew’s one qubit, conditional on its available evidence and fixed $x$, with the state, Bob’s protocol and the task above held fixed. To maximize the chance of compatibility, write the effects as $(I\pm M)/2$. For Hermitian $M=m_0 I+\boldsymbol m\cdot\boldsymbol\sigma$ these effects are positive exactly when $|m_0|+\|\boldsymbol m\|\leq1$, by the eigenvalues $m_0\pm\|\boldsymbol m\|$. This includes biased and unsharp measurements and classical randomization.

When Bob communicates, success requires $a=0$, hence has probability $(1+m_0)/2$. When he measures, the signed correlation is the average of $\operatorname{tr}(M^T B_y)(-1)^{xy}/2$ over $y$. For $x=0$ the $X$ terms cancel, leaving $r_0m_z=(3/5)m_z$. For $x=1$ the $Z$ terms cancel, leaving $r_1m_x=(4/5)m_x$. Neither Bob observable has a $Y$ component. The conditional value is therefore

$$
p_x(M)=\tfrac12+\tfrac12[\kappa_xm_0+(1-\kappa_x)r_xm_{\rm axis}]
\ \leq\ \tfrac12+\tfrac12\max\{\kappa_x,(1-\kappa_x)r_x\}.
$$

The inequality follows by bounding the two components by their magnitudes and using $|m_0|+|m_{\rm axis}|\leq1$. It is attained by $I$ (constant zero) or by $Z$ or $X$ for the corresponding cue. At a tie every convex mixture of those two maximizers also attains the bound. Equating the coefficients gives $r_x/(1+r_x)$, exactly the two post-cue thresholds above. This is a paper proof for the whole continuous measurement class. Lean checks the coefficient bound on scaled nonnegative integers. The Rust grid independently tests off-axis and biased contractions.

#### Which branch can the crew justify locally?

At L the crew has its displayed cue, its own reception and latch readings, B’s objection, the calibration information it actually retained, and its part in the advance agreement. Fresh generation at C, the worldlines and propagation on the route to R, Bob’s clock zero, authentication, and execution of his installed contingency are terms to be warranted. Bob’s arrival flag, $y$ and command are remote. With the exact terms warranted, $d_{CR}>300.51$ implies that Bob takes the fallback. The crew can make this implication locally. Merely specifying the premises in the model supplies no receipt for them at L.

Relax only Bob’s clock zero. Its normalized display is $s-\delta$, $s=t/T_0$, with stable $\delta\in\{0,1\}$. Keep its rate, its program (cutoff 300.5, latch 300.51), fresh $y$ at cutoff, authentic prompt reception and every other term. For each known $x$, the crew’s original retained evidence can agree in both models. With $\delta=0$ the source packet is late. With $\delta=1$ it arrives before the new cutoff at 301.5 and the crew’s latched command arrives after Bob’s new latch at 301.51. The crew has the possibilities $\{Q,C\}$ and no branch prior. This instantiates the existing report-fiber criterion and warrant over a specified model class. [Report descent](../../../lean4/Reasoning/ReportDescent.lean) · [Institutional warrant](../../../atlas/archive/100_cognitive_warfare/100_compressed_assertions_and_epistemic_integrity/lean/WarrantAndDeception.lean)

One retained calibration bit is sufficient and minimal **for these two clock models**. Have the same stable clock at R send an authenticated pretrial pulse at display $-102$. It reaches L at $98+\delta+\log(399/199)$, namely 98.695657 or 99.695657 in units of $T_0$, both before the fresh cue. L compares arrival with its calibrated local mark $99N_LT_0$. An earlier arrival identifies $\delta=0$, a later one $\delta=1$. One retained value leaves the two branches together. For a one-sided prediction of lateness alone, a warranted bound $\delta<d_{CR}-300.5$ suffices.

Without that receipt, keep the **already observed** $x$. Write $r_0=3/5$, $r_1=4/5$. A guarantee $(1+z)/2$ in both models requires $m_0\ge z$ and $m_{\rm axis}\ge z/r_x$. The binary-measurement constraint above gives $z\le r_x/(1+r_x)$. The following local mixtures attain equality in both branches. The mixing probabilities are the crew’s choices.

| Observed cue | Commit zero with probability | Otherwise measure | Guaranteed success in each model |
| --- | ---: | --- | ---: |
| $x=0$ | $3/8$ | $Z$ | $11/16$ |
| $x=1$ | $4/9$ | $X$ | $13/18$ |

For comparison, maximizing the **pre-cue average** against one common unknown clock model has value $23/32$. Write $p_x$ for the bias toward constant zero and $t=p_0+p_1$. Positive bias and the maximum allowed positive axis component dominate smaller values. Then $P_C=1/2+t/4$ and $P_Q=17/20-(3p_0+4p_1)/20\le17/20-3t/20$. Their smaller value is bounded by $23/32$, attained with $p_0=7/8,p_1=0$. This objective averages over the uniform cue before it is received.

### 5. What a presentation must preserve

C’s optical code in this experiment is **green, 530 nm for zero** and **red, 650 nm for one**. Case M used a different agreed label convention. From one crest to the next, $\nu_L/\nu_C=N_C/N_L$ and $\lambda_L/\lambda_C=\sqrt{199/198}$. The received centers are 531.336698 and 651.639347 nm. For sufficiently narrow, calibrated bands, a receiver threshold between them recovers the bit. The source has to be authenticated as well. A and B’s judgments can agree even if they both used the wrong code. [Tong, clocks and frequency shifts](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html)

Let $h=d\circ T_g\circ e$ denote encoding, physical transport and the interpretation actually used to set the instrument. Faithful use requires $h(x)=x$. Score each measurement against the source’s original $x$. The signed contribution to the CHSH score becomes $E_{h(0),0}+E_{h(0),1}+E_{h(1),0}-E_{h(1),1}$.

| Implemented $h(0),h(1)$ | $p_W$ |
| --- | ---: |
| $0,1$ | $17/20$ |
| $1,0$ | $1/2$ |
| $0,0$ | $13/20$ |
| $1,1$ | $7/10$ |

A known reversal can be undone. Consistently renaming the source label, measurement and scoring rule preserves every event’s score. A genuinely constant retained report loses a distinction. If the entire causal access to $x$ factors through that report, the preparation is independent of $x$, and Bob receives no other copy, the joint behavior has $P(a,b|x,y)=P(a,b|y)$. Thus $E_{00}=E_{10}$, $E_{01}=E_{11}$, $S=2E_{00}\leq2$, and $p_W\leq3/4$, **even allowing shared quantum resources**. Constant-zero actions attain the ceiling. A further calibration of the same constant word cannot recover $x$. New evidence could. On the image of a report $\pi$, a target has a decoder precisely when it is constant on each fiber. Composing a decoder with the report proves necessity. Assigning the common fiber value to each reported word proves sufficiency. [Existing report-descent theorem](../../../lean4/Reasoning/ReportDescent.lean)

Let $\epsilon_0=P(u=1|x=0)$, $\epsilon_1=P(u=0|x=1)$. Given $x$, the crew chooses $u$ by classical preprocessing independent of Bob’s input and the shared preparation. Both wings then measure at the selected settings, and every outcome pair is counted. The sampling law is

$$
P(u,a,b\mid x,y)=P(u\mid x)\,P_{\mathrm{Born}}(a,b\mid u,y).
$$

For $x=0$ and $y=0$, the Born probability of $a=b$ is $16/20$ at $u=0$ and $18/20$ at $u=1$. Averaging over the two equally likely values of $y$, a mistaken setting gives $1/2$ on either source cue. Weighting the correct and mistaken rows gives

$$
p=\tfrac12[(1-\epsilon_0)\tfrac45+\epsilon_0\tfrac12+
             (1-\epsilon_1)\tfrac9{10}+\epsilon_1\tfrac12]
  =\frac{17-3\epsilon_0-4\epsilon_1}{20}.
$$

The advantage survives exactly when $3\epsilon_0+4\epsilon_1<2$. For symmetric errors the boundary is $2/7$, where the procedure ties the local optimum. Detector losses, missed commands, selection by outcome, or preprocessing correlated with Bob’s input or the preparation require their own joint model.

### 6. What C’s film measures

The incoming light carries a delayed presentation of A and B’s activity. The return flight from L to C adds the same $d_{CL}T_0$ to each emission time. The recorded interval is therefore $N_C(101-d_{CL})T_0=3003.021586$ s, or $\sqrt{198/199}$ times the crew’s 3010.595423 s. The footage can show that B pointed to the clock and A changed the command. Later watching it is another occurrence. [T01’s source and reading adapter](../lean4/T01Verified.lean)

There are several distances one might assign to the scene. On a stationary spatial slice, $d\ell=dr/N$. A dimensionless primitive is
$$
F(\alpha)=\sqrt{\alpha(\alpha-1)}+
           \log(\sqrt{\alpha}+\sqrt{\alpha-1}).
$$
The C–L proper gap is $[F(200)-F(100)]r_s=100.348460389r_s$. C’s areal radius is $100r_s$ and its coordinate gap above the Schwarzschild horizon is $99r_s$. On the exterior slice continued down to the horizon its proper gap is $102.491966557r_s$. Station $i$’s two-way radar distance is $cN_i d_{ij}T_0$ for instantaneous return.

**Forty years in two hours.** Case V has $R=175320$ for forty Julian years of the corresponding retarded source window and two receiver hours. One frame per source minute requires $R/60=2922$ receiver frames/s, or 21,038,400 frames over that window. Exposure, resolution, photon flux, passband and arrival offset are separate design requirements. Inward photon frequencies increase by the same factor $R$. A recording samples activity. Its shorter duration leaves the source’s elapsed lifetime intact. Case H’s forty hours in two hours give $R=20$. [Original stationary cases](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_output.md)

**How small can the supported gap be?** Compare outward radial stationary segments in Schwarzschild with inner-to-outer lapse ratio $N_{\rm out}/N_{\rm in}=R>1$ and proper supporting acceleration bounded by $a_*$ everywhere. The cost here is the stationary proper gap. Differentiating $N$ gives $d\log N/d\ell=dN/dr=a/c^2$. Integrating gives $\log R\leq a_*D_1^{\rm proper}/c^2$, hence
$$
D_1^{\rm proper}\geq c^2\log R/a_*.
$$
Hovering acceleration decreases outward, so an inner-end bound suffices in this family. For case V and $a_*=10\,\mathrm{m/s^2}$, the necessary gap is at least $1.08519009\,10^{17}$ m, about **11.47 light-years**. The inequality need not be sharp. Orbiting stations, travel-inclusive reunion times and arbitrary accelerating trajectories have different terms. A horizon, evaporation or a quantized gravitational field plays no role in this derivation.

### 7. What remains to explain about deciding

A’s first recommendation predicts that Bob can authenticate $x$. Under the human terms of this encounter, A’s uptake of B’s timing argument changes the forecast on which she acts. The decision theorem establishes what follows for the chosen procedure and its payoff. Attributing the revision to her apprehension of B’s reason requires the episode-specific ground supplied in their exchange. With rescue and failure valued at $U_R>U_F$ and all other costs held equal, the quantum advantage over the local optimum is $(U_R-U_F)/10$ in expected utility. A can understand the comparison, fear its consequences, contest the objective or decline to act. The institution supplies the code, the authenticator, the deadline, authority to revise the order and the terms on which the participants accept risk.

#### Which forecast does A retract?

This is one specified exchange on a green ($x=0$) trial. A and B have their authenticated source receipt, the agreed route and rate calibration, and the pretrial pulse from Bob’s stable cutoff clock. It arrived before their local 99 mark. The actual cutoff is 300.5 and their latch is 101, in units of $T_0$.

**A:** “Green. I was going to authorize zero. I expected Bob to have C’s bit by his cutoff.”

**B:** “Our signed calibration pulse arrived before the 99 mark. Here are the source time, our latch time and the two flight times. Compare both packets with the actual cutoff. Then suppose Bob’s cutoff were $301.5T_0$. Which forecast would you change, and on what ground?”

**A:** “C sent the bit at zero. It reaches Bob at $301.393842T_0$. Our command can leave only when we latch it at 101. Its flight takes $200.695657T_0$, so it reaches him at $301.695657T_0$. At 300.5 he lacks both. I withdraw my original prediction that he already has C’s bit. At your later cutoff I would retract ‘he still lacks C’s bit’ and keep ‘he still lacks our latched command.’ The packets leave different places at different times.”

**B:** “We still have the actual cutoff. Do you endorse authorizing the agreed measurement with me?”

**A:** “Yes. I endorse it. I’m still afraid the interlock will reject what we send. For this green cue, let’s set $Z$ and authorize the bit we actually get.”

**B:** “I agree.” They set the one crew instrument, measure once, and latch its result at 101.

| Cutoff being considered | Source packet $x$ | Packet carrying the latched $a$ |
| --- | --- | --- |
| Actual $300.5T_0$ | In transit | In transit |
| Hypothetical $301.5T_0$ | Arrived | In transit |

**Mathematical consequences (PROVED UNDER TERMS).** The two arrival times force the table. The actual late branch favors measuring for either cue when its terms are warranted. For either locally observed $a$, the ideal late T06 rows give $P(\mathrm{reject}\mid x=0,a)=1/5$ and $P(\mathrm{reject}\mid x=1,a)=1/10$. At each fixed $a$ the failure weights over the two equiprobable $y$ rows are 4 and 2, respectively, out of 20 units with that $a$. The danger A names in this exchange remains possible after the command is fixed.

**Human terms (ASSUMED).** In this encounter A takes B’s reason as her ground, endorses their act, and fears rejection. She and B share one Bell wing. The same arrival comparison is compatible with A contesting their objective or fearing B’s committing them against her wishes. A successful interlock would leave that objection outstanding.

**Explanatory bridge (OPEN).** At cue zero, one controller can lower its $2/5$ estimate on receiving B’s correction and another at a preset tick. If delivery coincides with the tick both revise and choose $Z$. Withhold the correction and the first retains $2/5$ and sends zero, while the second still measures. Likewise, copying the answer about the source into both packet forecasts gets Bob’s branch right at both cutoffs and fails the last cell. Selective retraction tests which distinction A’s answer tracks. Her experiencing and endorsement are terms of this exchange. Explaining how apprehending B’s particular reason moved *this person’s* forecast, and how she lives through fearing and endorsing the act, remains owed. The test carries no conclusion about experiencing in a controller.

| Question for a theory of this occurrence | What can be varied or checked here |
| --- | --- |
| What makes this attending or apprehending the present event? | C can copy and replay the same frames later. The source, delivery and two readings then have different occurrence sites. |
| How does a color distinction acquire situated content? | Recode both ends consistently, change only the entered setting, or reject an unauthenticated sender. The physics and task predict different consequences in these cases. |
| How do reasons change subsequent activity? | Move Bob’s cutoff across the arrival and allow time to commit, or change the evidence for $\kappa_x$. The policy and scores above predict when the recommendation changes. Changing the objective requires revaluing the options. |
| How can A and B correct one another? | Record what each judged, whom they trusted and which command they jointly authorized. Agreement on a bit leaves their earlier disagreement and grounds for agreement unresolved. |
| What is it like for A to see, hesitate and remain afraid after understanding? | The same timing, actions and probabilities can be realized by an automatic implementation. Assigning a felt character from that record alone would require an additional defended link. |

Jeremy’s hypothesis of adverbial priority concerns distinguishing *in seeing, attending and deciding*. The wavelength calculation explains transport and the conditional optimum explains what furthers an agreed aim. The exchange specifies A’s endorsement and names her fear. What it is like for her to see, apprehend, fear and authorize this act remains unresolved. Operational equivalence also leaves the status of experience in an automatic system undecided. The open experiential target is **A’s coming to apprehend why Bob lacks the cue and acting with B in the light of that understanding**. OWE-11004 remains open. OWE-11003 remains open beyond the declared stationary clock calibration. The participants’ worldtubes and the film supply spacetime records without settling a metaphysics of their lives. [Existing obligations](../../../dag/next_owed.md)

### Verification and provenance

The [earlier replay](evidence/lamp_module_replay.json) binds the maintained Lean modules and the three Rust suites as they stood at that run. The [decision review replay](evidence/decision_review_replay.json) covers the revised Living Decision and lamp tests. The earlier receipts below use the paths and test sets of their own runs.

The schedule uses G01’s stationary transfer and T09’s comparison of the earliest available information with the latest opposing latch. ClockComparison gives the bookkeeping for matched events, and repaired T03 separates forward elapsed duration from a signed comparison. Here the metric supplies the physical calibration. T04’s interferometric clock is a different readout. [G01](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_output.md) · [T09](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t09_curved_spacetime_causal_envelope_output.md) · [ClockComparison](../../../lean4/WitnessedDifference/ClockComparison.lean) · [T03](../lean4/T03Verified.lean) · [T04](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/t04_quantum_clock_readout_output.md)

On the record side, T01 applies occurrence and sequential retention to a later reading. SideRecordMinimum prices the extra distinction a finite decoder would need. The discarded-cue calculation specializes the existing fiber criterion and propagates that loss into the rescue payoff. [OccurrenceLadder](../../../lean4/OccurrenceLadder.lean) · [SequentialRetention](../../../lean4/WitnessedDifference/SequentialRetention.lean) · [SideRecordMinimum](../../../lean4/SideRecordMinimum.lean)

The [Lean consumer](../lean4/LivingDecision.lean) imports the existing T06 payoff proof and report-descent criterion. It recomputes the branch table using the two issued inputs, the actual instrument setting, and both parties’ commands. It proves the conditional choice including ties, the two-whole-policy threshold, the setting-error budget, a discarded-input bound, and the curved and flat branch results given their certified arrival bounds. The all-path metric inequality, the continuous POVM maximum and the static distance bound are proved above. The finite certificates consume these analytic inputs.

The [Rust tests](../code/rust/tests/living_decision.rs) independently reconstruct the Born weights from the two projectors, enumerate the 16 deterministic local strategies, challenge the input and authentication rules, compare the threshold and setting-error formulas against direct counts, and check the optical, clock and distance values. The POVM grid checks examples of the continuous proof. The Rust interlock chooses Bob’s branch at his cutoff and later checks for the authenticated $x$, recorded $y$ and both latched commands. Authentication after the cutoff can still supply the original cue for scoring. Losing either original record or acting before the crew packet arrives yields 0/80. If only crew commands with $a=0$ are authorized on the curved quantum branch, the result is 34/80. A timely reversal yields 12/80.

The review replay checked the names of all 36 Lean declarations (12 Living Decision and 24 imported), the two compiled T06 tables, and all 12 Rust tests (seven Living Decision and five case M). Of the 12 Living Decision declarations, three print empty axiom lists, one uses only `propext`, and eight use `propext` and `Quot.sound`. The [receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_review_receipt.json) lists each one and binds the source hashes to the core revision.

**Integration evidence.** The audit replay keeps those 36 kernel-checked declarations (14 T06, 10 payoff, 12 Living Decision) and reuses the imported report-descent and Bell results. It checks both compiled T06 tables and 18 named Rust tests, including six audit tests, seven earlier Living Decision tests and five encounter controls. Exact integer checks cover both clock offsets, the calibration bit and packet forecasts, the two conditional minimax payoffs, the pre-cue alternative, conditional rejection risks, all 256 deterministic flagged policies, 25 rational visibility/arrival combinations, the correlated flag counterexample, the amended same-basis rule and a conservative acceleration precision certificate. The accelerated three-clock fit and displayed transcendental values use floating-point evaluation. The continuous minimax upper bound, flat existence and common-boost acceleration bound are paper proofs. The new Rust cases add no Lean declarations. The receipt records the actual tool versions, source hashes and each existing theorem’s printed dependencies. [Audit replay receipt](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/living_decision_audit_receipt.json) · [Claim ledger](../paper_claim_ledger.md)

Run the scoped audit gate from the repository root with PowerShell 7, the pinned Lean toolchain and Rust.

~~~powershell
pwsh -NoProfile -File experiments/gerunds_reunion_astra/scripts/verify_living_decision.ps1 -PinnedCommit 23a2fad6e94a3a1e8ea118c6e875c637311d118b
~~~

This derivation adapts the two supplied texts of *The Living Decision* (November 19, 2026). The summary’s SHA-256 is **e021e9dc910005ccb0c46a54d74f982a4af5bcc67c3c96cba4141b742413c890**. The full text’s is **2591bd35fb6c5adf6c911d0d3941a7ac36b4ce08b2098c5995c76e23994aa98d**. Appendix A of the full text was also replayed separately with Python 3.14.2 in isolated mode outside the repository. Its exact fractions and 60-digit decimal calculations passed, reproducing all 28 reported fields in Appendix B, including its nested tables. The repository replay uses Lean and Rust.


## Further results from the reunion synthesis

The following notes preserve the detailed camera, report, Bell, clock-readout, and experiential analyses from the [preceding manuscript](https://github.com/dbccpage/omega_codex/blob/89d49482917f2dd71230c7fa04dc7e04040895ed/experiments/gerunds_reunion_astra/paper.md). Section numbers in these notes refer to that revision. The [current paper](../paper.md) uses the stationary camera and the two decision schedules as its worked examples.

### Physical scene, distance tradeoffs, and duration calibration

[g01_output.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/g01_output.md) declares the Schwarzschild exterior metric, stationary endpoints, optical path, and clock origins as explicit benchmark terms. Stationary clocks satisfy \(\tau_i(t) = N_i t + \beta_i\) for \(i \in \{M, P\}\). Along a fixed optical path with constant coordinate delay \(\mathcal{T}\), planet reception edges \(A_1 = P(t_1), A_2 = P(t_2)\) with \(N_P(t_2 - t_1) = 7200\,\mathrm{s}\) image the retarded ship emission edges \(E_i = M(t_i - \mathcal{T})\):

\[
\tau_M^{\mathrm{emit}} = R\,\tau_P^{\mathrm{receive}} + (\beta_M - R\beta_P - N_M\mathcal{T}),
\qquad R = \frac{N_M}{N_P}.
\]

The ratio \(R\) fixes the emitted duration (\(2R\) hours) and scales optical frequencies (\(\nu_P / \nu_M = R\)); the offset selects which source interval is imaged. That retarded window need not start at departure and cannot contain the later reunion.

| Case | Planet dwell | Retarded ship interval | Ratio \(R\) | At 30 camera-fps (`216,000` frames): ship spacing; fps for 30/ship-s | Ideal-static `10 m` proper gap: \(\ell_P\); hover \(a_P\) |
| --- | --- | --- | --- | --- | --- |
| **V** (video/reunion) | `2 h` | `40` Julian yr `= 350,640 h` | `175,320` | `5,844 s = 97.4 min`; `5,259,600` fps | \(\simeq 57.0\,\mu\mathrm{m}\); \(1.58 \times 10^{21}\,\mathrm{m\,s^{-2}}\) |
| **H** (distance) | `2 h` | `40 h` | `20` | `2/3 s`; `600` fps | \(\simeq 0.526\,\mathrm{m}\); \(1.71 \times 10^{17}\,\mathrm{m\,s^{-2}}\) |

Case H is a separate benchmark, not an approximation to case V. Round-trip readings are \(2\,\mathrm{h} + T_P\) and \(R(2\,\mathrm{h}) + T_M\). Equal positive travel contributions \(T_P = T_M > 0\) cancel in the difference and do not cancel in the ratio; moreover, on any nontrivial moving leg strictly below the static ship in Schwarzschild coordinates, \(d\tau_{\mathrm{traveller}} = N(r)\sqrt{1 - v_{\mathrm{static}}^2/c^2}\,dt < N_M\,dt = d\tau_{\mathrm{ship}}\), refuting equal nonzero travel proper times on that itinerary.

Distances require explicit conventions: areal radius \(r_P\), coordinate excess \(r_P - r_s\), proper radial slice separation \(D_1 = \int_{r_P}^{r_M} dr / N(r)\), and radar distance are distinct quantities. Near the horizon (\(\ell \ll r_s\), requiring \(N_M \simeq R\ell_P/(2r_s) \ll 1\), e.g. \(r_s \gg 2R\ell_P \approx 20\,\mathrm{m}\) at \(D_1 = 10\,\mathrm{m}\)), \(a_P D_1 \simeq (R - 1)c^2\). For the **task** of realizing a fixed stationary rate ratio \(R > 1\) within the **comparison class** of static radial point-clock pairs subject to hover acceleration \(a(\ell) \le a_{\max}\) throughout \([\ell_P, \ell_M]\), priced by **cost measure** proper radial separation \(D_1\), integrating \(d\ln N / d\ell = a(\ell)/c^2\) yields the conditional lower bound

\[
D_1 \ge \frac{c^2 \ln R}{a_{\max}}
\]

(\(\approx 11.70\,\mathrm{ly}\) in case V and \(\approx 2.90\,\mathrm{ly}\) in case H at \(a_{\max} = 1g\); without an acceleration cap, the infimum over static point pairs is \(0\)). Hovering and orbiting remain distinct models: for stable circular timelike geodesics around a Schwarzschild source (\(r \ge 6GM/c^2 = 3r_s\)) compared against a static clock at infinity, \(d\tau/dt = \sqrt{1 - 3GM/(rc^2)}\) bounds the rate factor by \(\sqrt{2}\) (scoping the `~1.4` commentary in [reunion_problem_working_note_v01.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/reunion_problem_working_note_v01.md)). Likewise, an ideal static elastic photon round trip satisfies \(\nu_A' = \nu_A (N_A/N_B)(N_B/N_A) = \nu_A\) (zero net frequency shift, while allowing phase or delay differences), and the coarse particle ladder (`photon -> electron -> muon -> person`) is replaced by explicit protocol specifications (`v0.1` §4, `v0.3` §8). In the weak-field near-Earth control (`G01` §5), an ideal `10 ft` (`3.048 m`) vertical ballistic jump (\(T = 2\sqrt{2H/g} \simeq 1.577\,\mathrm{s}\)) places the jumper's clock ahead by \(gHT/(3c^2) \simeq 1.75 \times 10^{-16}\,\mathrm{s}\) (`0.175 fs`).

`OWE-11003` in `dag/next_owed.md` leaves general tally-to-proper-time calibration open. `Reasoning.WalkHolonomy` (`DER-13003`) gives \(W(pq) = W(p) + W(q)\), \(W(p^{-1}) = -W(p)\), and `reunion_scream` (\(40 - 2 = 38\) in one common abstract unit); formal walk reversal negates a tally and does not represent a physical return trip, which adds positive proper time. [T03Verified.lean](../lean4/T03Verified.lean) (`6` verified theorems in `{propext, Quot.sound}`) formalizes the flat inertial calibration interface: `Rate` enforces \(\tau_5^2 + dx_5^2 = 25\) and \(\tau_5 > 0\); `History` restricts walks to `OnlyFwd` (`fwd_nonneg`, `elapsed_join`); and `comparison_ticks` relates the loop walk \(p \cdot q^{-1}\) to the signed difference \(\mathrm{elapsed}(p) - \mathrm{elapsed}(q)\). In `demo_values`, a stationary history of `10` units (`50` fifth-ticks) versus an out-and-back at speed \(3/5\) (`20 + 20 = 40` fifth-ticks, i.e. `8` units with `+4` on the return leg) yields loop differences \(\pm 10\) fifth-ticks (\(\pm 2\) units). Adding potential \(b(t, x) = x/3\) preserves edge positivity (`10, 5, 3`) and endpoint totals (`10` vs `8`) while breaking the moving-edge metric, showing that endpoint totals alone do not calibrate edge rates. [T03Verbatim.lean](../lean4/T03Verbatim.lean) exits `1` at line `59:6` because `omega` treats `Int.ofNat` as opaque; [T03Verified.lean](../lean4/T03Verified.lean) supplies `Int.natCast_nonneg` and exits `0` against both `c2459e87` and `3133ab2ab`. Schwarzschild worldline calibration (`OWE-11003`) remains open.

### Records, substitution, continuation, and the `N1`–`N4` interfaces

The folder separates five achievements that collapse when everything is called "the record":

| Question | What governs it in these files |
| --- | --- |
| How much did each traveller age? | Proper time along a declared worldline (`G01`, `T03`). |
| What enters the two-hour recording? | Retarded optical map plus sampling rate, exposure, spectral response, and storage (`G01`). |
| What can a later reader recover from the file? | Fibre constancy (`ReportDescent`), side-record width (`SideRecordMinimum`), and decoder terms (`G04`, `T01`, `T02`, `N1`–`N4`). |
| What is the reader doing while watching or comparing? | A fresh site of reading, comparing, or judging (`OccurrenceLadder`, `T01.two_readings`, `G03_addendum` \(\Gamma_c\)). |
| How is that act present as experienced? | The open experiential question (`OWE-11004`; `Clarification required; no experiential outcome established`). |

For the **task** of distinguishing \(M\) target answers at fixed decoder side information across the **comparison class** of transcripts carried by a channel of maximum usable rate \(\mathcal{B}(\tau_P)\) bits per receiving proper second (including informative timing, silence, or end markers unless fixed independently), priced by **cost measure** integrated receiver channel capacity, `G01`/`G03` derive \(\int_0^T \mathcal{B}\,d\tau_P \ge \log_2 M\) (so \(T_{\mathrm{receive}} \ge L/\mathcal{B}\) at constant rate), refuting any claim that forty source years require forty receiving years. Similarly, `v0.2` §5 records the operation-order control on quadratic versus additive readouts: for \(q(u) = w(u \cdot u)\) (\(w > 0\)), \(q(u + v) = q(u) + q(v) + 2w(u \cdot v)\), giving \(4w\) versus \(2w\) on equal unit inputs and \(0\) versus \(2w\) on opposite inputs; a zero combined readout does not erase the constituent contributions.

Existing `omega_codex` modules supply the core recovery algebra (verified in Lean and, for `ReportClosure`, re-checked here via `4/4` offline Rust tests in `checks_g03::test_report_closure`):
- `Reasoning.ReportDescent` (`DER-13002`) and `ReportClosure` (`DER-13004`): exact decoding holds iff equal reports imply equal target readouts; a collision refutes sufficiency of *that* report for *that* target, not shareability across richer reports.
- `SideRecordMinimum.lean`: for the **task** of exact recovery of profile `s` on a finite list `X` given summary `C`, across the **comparison class** of deterministic fixed-width binary side encoders paired with an unpriced shared lookup table, priced by **cost measure** worst-case side bit width `b`, recovery holds iff `maxMult X C s <= 2^b` (`b_min = clog2 (maxMult X C s)`). On `X = {0,1}^3` under ones-count summary, count `1` merges `001`, `010`, `100` (`maxMult = 3`), so `1` bit fails and `2` bits suffice.
- `WitnessedDifference.SequentialRetention` and `OccurrenceLadder` (`DER-86`): an earlier summary \(\tau(O_1)\) is adequate for a later joint query with \(O_2\) without seeing \(O_2\) at encoding time; possible distinction, event-time `WitnessedAt`, and present `ObservableNow` come apart.

**Pointed-pair comparison and `G04` (`G02`, `G03_addendum`, `G04`).** For selective exercises \(u\) equipped with two-element aspect sets \(A_u = \{s_u, t_u\}\) and non-mark-preserving bijections \(f : A_u \simeq A_v\), \(g : A_v \simeq A_w\) fixed independently of the figures and sharing the **identical** intermediate exercise \((A_v, s_v)\), `G03_addendum` derives \(\chi(g \circ f; u, w) = \chi(f; u, v) \oplus \chi(g; v, w)\) and transported reindexing invariance (`32/32` canonical cases each in [independent_verification_receipt.json](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/independent_verification_receipt.json)), while refuting both non-bijective \(g\) and middle-exercise splicing \(v' \ne v\) across identical display words. Comparing is typed as an explicit exercise \(c\) in local context \(\Gamma_c\) with basis tags `field only` (comparing ascribed accents) versus `linked` (conditional on external source-link term \(H_i\)). Gluing controls (`Unit -> Bool` two lifts; disconnected `Unit x Unit` unique lift without incidence connectedness; `01`+`10` `->` `010` blocked under even parity) separate existence, uniqueness, connectedness, indecomposability, and felt unity; on an *otherwise unmarked* two-element set, transposition symmetry blocks any equivariant figure selector. Under adversarial finding **`F-01`** ([final_team_report.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/final_team_report.md) §3.1), `G02 + G03_addendum` carries status **`REVISE`** (not `"ACCEPTED"`), because \(H_i\) and the `25`-pair two-look table's `foil_given` bit are unauthenticated off-sheet `stipulated_case` inputs. `G04` applies `ReportDescent` to fixed input \(q = (r_0, w)\) across three stipulated source rows (`Crossed`, `Concordant`, `NoSourceComparison`), refuting `0`-bit decoding and closing code-width recovery with a `1`-bit (`2` rows) or `3`-valued / `2`-bit (`3` rows) truthful tag.

**Substitution and continuation (`T01`, `T02`).** [T01Verified.lean](../lean4/T01Verified.lean) (`9` verified theorems in `{propext, Quot.sound}`) formalizes scoped occurrence positions (`Terms`, `push`, `here`, `up`): `two_readings` establishes distinct sites for two readings of identical text, `source_reference` preserves source links under invertible handle renaming, `substitution` equates linked shipment decoding with `SequentialRetention.Adequate`, `card_preserves` decodes a `4`-row action flag, and `card_fails` refutes recovering the splice guard `atV` when `v` and `twin` emit identical public words `.arr`. `T02` (paper derivation + uncompiled Lean draft, `kernel_build: NOT RUN`) models a `3`-slot rotation-continuation protocol where `001` and `010` both report tally `1` and accept a first `0` cue (`ta`), then diverge on a second `0` cue (`ta, ta`), requiring one message from a three-valued alphabet, representable in two fixed bits (`maxMult = 3`).

**Pinned `N1`–`N4` comparison (`G07_pinned_neon`, [n2_n4_evidence_bundle.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/n2_n4_evidence_bundle.md), and Wave 1/2 `origin/main@3133ab2ab`).**
- **`N1` (`40baab7b`, PR `#339` snapshot; `DER-14602` `QuadraticPathHolonomy.walkPhase`):** On the two-route domain `Fin 2` indexing `WalkHolonomy.direct` (`40`) and `twoStep` (`2`) with `[DecidableEq A]`, `A : Type 0`, \(m > 0\), and \(z^m = 1\), integer tally recovery from the **selected walk's phase** \(q(x) = \texttt{walkPhase C z m reunion}(i(x))\) holds iff the relative phase satisfies \(\texttt{iph C z m 38} \ne \texttt{C.one}\) (derived by multiplying \(p(40) = p(2)\) by \(p(-2)\) without ambient cancellation). Recovery fails at \(m = 19\) and holds at \(m = 4\) iff \(z^2 \ne 1\). On canonical residue codes \(q_m(n) = n \bmod m\) (`m = 1..80`), collisions occur on `{1, 2, 19, 38}` (divisors of `38`), whereas carrier `{+1, -1}` with \(z = -1, m = 4\) (exact order \(d = 2 \mid 38\)) illustrates why period \(m\) differs from exact order \(d\). Every `reunion` walk `0 -> 2` has tally \(2 + 38k\): the 7-step walk `direct · twoStep⁻¹ · direct · twoStep⁻¹ · direct` gives the valid in-domain modulo-`4` collision **`116`** (`= 2 + 38*3`), whereas `44` is only an unrestricted integer-input collision. In `$env:TEMP` Lean checks (`FINAL_TEAM_REPORT` `F-08`), the literal `G07` snippet exited `1` on universe polymorphism and `Fin 2` reduction, while the repaired `Type 0` `ProbeN1_ok` exited `0` in `{propext, Quot.sound}`.
- **`N2` (`DER-15009`, `FiniteCorrespondenceGate`):** `SystemTranslation` transports coarse binary obstruction status across `DER-13004`, `Z/2` contextuality, and square gauge while colliding on domain tags; explicit finite collisions refute translating nonabelian `Fin 5` (`13,560/14,400` curved pairs) or `V4` `foldTurn4` (`96/144` curved pairs) curvature through any abelian `(Int, Z/2, H1Class)` shadow and refute translating Heron-positive Regge squared-link geometries (`W_6` star wheel, `K_5` pentatope) through combinatorial cut skeletons `reggeToCutTranslation` (or HaPPY cuts through fixed \(\kappa = 0\)).
- **`N3` (`DER-15020..15022`, `ResidueRefinement`):** Preserves six distinctions from `G07_pinned_neon` and [review_g05_g07_followup_rereview.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/review_g05_g07_followup_rereview.md): (1) worst-case separating steps (\(n - 1\)) versus optimal supplementary width \(\lceil \log_2 D \rceil\) (`iterAlternating`); (2) `allowed x : Fin k -> Bool` as recovery target rather than transmitted field; (3) profile recovery versus occurred move, participation, or felt manner (`OWE-11004` open); (4) `continuation_channel_lower_bound` (\(j \le m\) for \(j\) distinct continuation profiles in one report fibre across supplementary channels `Fin n -> Fin m`, cost = channel state count \(m\)) versus (5) the paper within-fibre indexing upper bound; and (6) no future-look input to an earlier encoder, alongside `der_15021_sample_vs_drift.md`.
- **`N4` (`DER-15050`, `EngineObstructionGate`):** Constructive Stage B `decideTable` separates image-scoped `Factor` (`none` outside observed keys, total at `n = 0` even over `Empty`) from unique lex-first `MinResidue`, isolates Stage A refusals (`stageA_refusal_never_emits_stageB`), checks \(\mathbb{F}_2\) parity dual-mask soundness, and links to draft PR `anomalon#1715` (`OWE-11000` remains open prior to merge on `anomalon` `main`). On `G04`'s 3-row table, paper deduction and independent table check yield lex-first `MinResidue (0, 1)`.
- **Topology update (`c2459e87` `->` `3133ab2ab`):** While the pre-PR branch commits `57939fb5`, `c3704b8b`, and `41ef3500` in [n2_n4_evidence_bundle.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/derivations/n2_n4_evidence_bundle.md) remain non-ancestors of `origin/main`, Wave 1 (`#343`, `51e0727aa`) and Wave 2 (`#345`, `3133ab2ab`) have now merged `FiniteCorrespondenceGate.lean`, `ResidueRefinement.lean` (`0`-line diff from `c3704b8b`), and `EngineObstructionGate.lean` onto `origin/main@3133ab2abc94473f341c7bdaed04e60379fb6135` with committed repository Lean verification receipts; `EngineObstructionGate` was also re-built from source (`exit 0`, `25` `#print axioms` in `{propext, Quot.sound}`) in this paper's `$env:TEMP` verification pass.

### Two obstructions that share a word: Bell weights, repair floors, Fine coupling, and loss channels

`G09` pairs two four-context binary distributions on `origin/main` (`ChshRepairFloor.lean`, `DER-200`) that have identical full support (every cell strictly positive) and identical uniform \(1/2\) single-wing marginals (`NoSignallingCore`): `isoT 3 2` at denominator `D = 12` (`P00 = P01 = P10 = (5,1,1,5)/12`, `P11 = (1,5,5,1)/12`, \(S = 8/3\)) has no nonnegative 16-row local completion (`iso_not_local 3 2`), whereas `uniformT` at `D = 16` (`(4,4,4,4)/16`, \(S = 0\)) has explicit completion `allAssign.map (1, ·)`. Delivering every probability cell intact leaves the first obstruction untouched; unlike `ReportDescent`, the failure lies in gluing nonnegative global weights across incompatible contexts rather than omitting a report field or ruling out support rows (`FiniteSupportGluing`).

`G05` derives the local bound under its explicit terms: a single setting-independent measure \(P(\lambda \mid x, y) = P(\lambda)\) and local factorization \(P(a, b \mid x, y, \lambda) = P(a \mid x, \lambda) P(b \mid y, \lambda)\) imply \(|S| \le 2\) for deterministic and stochastic local kernels alike, and bound win counts in fixed-\(N\) runs with device memory under conditionally uniform settings by the \(\mathrm{Binomial}(N, 3/4)\) upper tail. Across the `16` deterministic assignments \(t \in \{\pm 1\}^4\) (`8` scoring \(+2\), `8` scoring \(-2\)), any normalized nonnegative weighting satisfies

\[
2 - S = 4 m_- \ge 0,
\]

where \(m_-\) is the weight on \(-2\)-scoring assignments (distinct from signed `negMass` in `SignedBellReconstruction`). An imported singlet comparison yields \(S = 2\sqrt{2}\) with uniform \(1/2\) single-wing marginals; unequal proper durations enter neither inequality, mattering instead when certifying spacelike separation. `G05` also supplies the classical postselection countercontrol (`8` shared `(u, v, r)` states give \(S_{\mathrm{post}} = 4\) on double clicks at uniform rate \(1/4\) and uniform marginals versus \(S_{\mathrm{all}} = 3/2\) across all scheduled slots with local \(+1\) defaults) and the 1970 CHSH erratum check (*Phys. Rev. Lett.* **24**, 549: funding acknowledgment only).

In `G09Review.lean` (re-verified at `exit 0` on `origin/main@3133ab2ab`), `scaledExclusion` rules out `IsLocal (12*k) (scaleT k (isoT 3 2))` for all \(k > 0\), and `FINAL_TEAM_REPORT` `CrossCheck.cross_exclusion` rules out arbitrary positive integer denominators \(D > 0\). Mapping `IsLocal` into `LocalGlobalObstructionSchema.LocalGlobalSystem` via upper witness `PLift (2 * (D : Int) < score p)` gives soundness (`no_global_of_obstruction`) without completeness: `LocalGlobalSystem` carries no overlap-compatibility field, and `F-02`'s adversarial table \(E = (2/3, -2/3, 2/3, 2/3)\) (`P00 = P10 = P11 = (5,1,1,5)/12`, `P01 = (1,5,5,1)/12`) gives standard score \(S_{\mathrm{std}} = 0\) (`|score p| <= 2*D`) while another CHSH orientation scores \(S_{\mathrm{alt}} = 8/3 > 2\).

[T06Verified.lean](../lean4/T06Verified.lean) (`14` verified theorems in `{propext, Quot.sound}`, re-verified at `exit 0` on `origin/main@3133ab2ab`) bridges `TsirelsonOperatorSOS` (`DER-257`: \(\Phi^+\) with \(A_0 = Z, A_1 = X, B_{0,1} = (3Z \pm 4X)/5\)) to normalized rational cells \((8,2,2,8)/20\) (`00, 01`), \((9,1,1,9)/20\) (`10`), and \((1,9,9,1)/20\) (`11`), satisfying strict positivity, per-context sum `20`, `NoSignalling 2 2 2 2`, correlations \((3/5, 3/5, 4/5, -4/5)\), and score \(S = 14/5\) (`tabScore = 56`). For the **task** of approximating or reconstructing the `T06` table:
- At any positive integer denominator \(D\) for which the target \(p_D/D = p/20\) has integer numerators \(p_D\), the **comparison class** is all tables \(l\) satisfying `IsLocal D l`. With **cost** equal to the sum of absolute cell differences, `cross_lowerL` gives \(4D \le 5\,\mathrm{l1}(p_D,l)\). This is a normalized cell-distance floor of \(4/5\), or total variation \(1/10\) over uniform setting pairs. The eight-assignment witness `loc` attains this at \(D=20\) with numerator distance \(16\). The positive floor excludes exact local completion by `cross_exclusion`.
- Across the **comparison class** of signed integer assignment lists `m` with `totalZ m = 20k` matching `scaleT k p`, priced by **cost measure** negative weight sum `negMass m`, `lowerZ` establishes `4k <= negMass m` (normalized negative mass \(\ge 1/5\)), matched at \(4\times\) scale (`totalZ = 80`, `negMass = 16`) by `upperZ` via `SignedBellReconstruction.reconstruct`.
A second table with correlations \((7/10, 7/10, 7/10, -7/10)\) shares \(S = 14/5\) while putting \(P_{00}(++) = 17/40 \ne 8/20\), showing that \(S\) alone does not determine the cells.

Three companion Bell targets remain paper derivations with uncompiled Lean drafts (`kernel_build: NOT RUN`):
- **`T05` (ordered scalar extension):** transports \(2 \cdot 1 - \mathrm{score}_W = 4 \cdot \mathrm{minusMass}\) across all `8` CHSH orientations over an ordered additive scalar carrier `Terms R` with signed countercontrol `signed48` (\(M^- = -1/6\)). `origin/main` exposes no Lean `Real` type; integer/rational proofs are not advertised as `Real` theorems.
- **`T07` (constructive finite Fine criterion):** formulates division-free equivalence `IsLocal D p <-> Eight D p` under positivity, per-context normalization, and `NoSignalling`, with a \(D = 5\) witness refuting conditional-independence product gluing and four rejection controls (`blind` `F-02` table, `D = 0`, negative cell, `sigTable`).
- **`T08` (loss-channel efficiency terms):** for unbiased outcomes and setting-/outcome-independent erasure flags with marginal detection rates \(\eta_A, \eta_B\) and joint detection rate \(p_{AB}\) under local \(+1\) deadline latching,
  \[
  S' = p_{AB} S_0 + 2(1 - \eta_A - \eta_B + p_{AB}).
  \]
  At \(\eta_A = \eta_B = 1/2\) on \(S_0 = 8/3\), independent erasure (\(p_{AB} = \eta_A \eta_B = 1/4\)) gives \(S' = 7/6 \le 2\), whereas shared all-or-none erasure (\(p_{AB} = 1/2\)) gives \(S' = 7/3 > 2\); a flag-outcome-correlated local model gives \(S_0 = 0 \mapsto S' = 1 \ne 1/2\). Equal marginal efficiencies do not fix \(p_{AB}\), and \(\eta_{\mathrm{crit}} = 2(\sqrt{2} - 1) \approx 0.8284\) belongs specifically to independent erasure on the ideal singlet.

Failed emission, lost transmission packet, detector no-click, and absent experience stay four distinct claims. Pairing by timestamps, dropping slow packets, or fitting coincidence windows post hoc alters the trial (`G05`).

### Quantum-clock interferometric readout

Building on [reunion_problem_working_note_v01.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/reunion_problem_working_note_v01.md) §4 and `DER-14602` (`QuadraticPathHolonomy`), T04 uses a two-level internal clock Hamiltonian \(H = \Delta E |e\rangle\langle e|\). The port probabilities apply to balanced paths. The cosine visibility shown here uses a pure clock prepared in an equal superposition of its two energy levels.

\[
P_\pm(\phi) = \frac{1}{2}\bigl[1 \pm \operatorname{Re}(e^{i\phi}\gamma)\bigr],
\qquad
V = \left|\cos\frac{\Delta E\,\Delta\tau}{2\hbar}\right|.
\]

Four case-H Gaussian-integer controls separate record overlap from phase: identical records (\(V = 1\)), orthogonal path records (\(V = 0\)), intermediate overlap (\(V = 1/\sqrt{2}\)), and an energy eigenstate \(|e\rangle\) that accumulates nontrivial phase while keeping \(V = 1\); at the half-turn of the orthogonal-record control, a maximally mixed clock \(\rho = I/2\) gives zero fringe visibility with identical clock-only statistics on both arms. Neither an abstract phase label nor a classical bit count establishes interferometric visibility, and quantum-clock interferometry is not required to compare macroscopic proper times in case V or case H (`T04` Lean draft: `kernel_build: NOT RUN`).

### Spacelike separation and curved-spacetime schedules

`G05` certifies a flat Minkowski schedule with separation \(d \ge 1198\,\mathrm{m}\) and \(|\Delta t| \le 0.90\,\mu\mathrm{s}\), yielding exact rational light-time margin \(4640933939 / 1498962290000000\,\mathrm{s} \in (3.09\,\mu\mathrm{s}, 3.10\,\mu\mathrm{s})\) in both directions while leaving the ship/planet curved margin open.

`T09` analyzes one static radial Schwarzschild schedule (`kernel_build: NOT RUN`). Between fixed radii \(r_M > r_P > r_s\), coordinate radial null delay is

\[
\mathcal{T}_{PM} = \frac{1}{c}\left[r_M - r_P + r_s \ln\frac{r_M - r_s}{r_P - r_s}\right].
\]

With both stations in the near-horizon regime at fixed proper radial gap \(L\) and lapse ratio \(R\),

\[
N_P \mathcal{T}_{PM} \simeq \frac{L \ln R}{c(R - 1)}.
\]

At \(L = 10\,\mathrm{m}\) and \(R = 175{,}320\), the lower-clock null budget is approximately \(2.30\,\mathrm{ps}\), and black-hole mass cancels at leading order for fixed \((L, R)\): enlarging the hole does not relax the picosecond lower-clock window. In `T09`'s static radial parameter point (\(N_M = 10^{-3}\), \(N_P = N_M / R\), optically midpoint source), bounding \(B = N_P \mathcal{T}_{PM}\) into \((2093\,\mathrm{fs}, 2600\,\mathrm{fs})\) gives passing cross-wing margins (`> 573 fs` and `> 773 fs`) alongside \(\eta = 9/10\) (`S_latch > 2`) and a timelike failure when P's choice shifts by `-3000 fs` (`3430 fs > 2600 fs`). Orbiting stations and human deliberation intervals lie outside that static detector-gate envelope.

[archived encounter specification](encounter_specification.md) §3.6 sharpens two physical cautions: (1) under case V, a two-hour planet interval spans forty distant years, so even a parsec separation does not prevent causal signaling across a human deliberation window without calculating actual fresh-input-to-commitment light cones (including relays); and (2) accelerated observers in flat spacetime also exhibit clock gradients and frequency shifts, so any claim that spacetime curvature itself is required must exhibit a curvature-sensitive observable rather than assuming flat spacetime cannot host unequal clocks alongside spacelike Bell wings. Hawking-radiation survival (`U020`, `A002` §4) remains a deferred conditional extension requiring a semiclassical regime, cold-hole power accounting (\(T_H\) decreases as mass increases), and a colder waste-heat sink out of thermal equilibrium.

### Experiential manner conjectures, clarification record, and institutional context

Alongside Jeremy's adverbial-priority hypothesis (§1), the folder records three assistant-proposed manner conjectures that [jeremy_clarification_questions.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/jeremy_clarification_questions.md) explicitly separates from Jeremy's own commitments:

1. **Co-given foil (`G02`, `G03_addendum`):** when one mark stands out on a two-mark display, does the unselected mark remain given *in that same look* as what the figure is distinguished from, rather than being inferred afterward from the answer word? Status: `Candidate — REVISE` (`F-01`; unperformed card procedure).
2. **Tonal fill versus outline (`G06`, `G06_followup`):** on an unchanged `[dark left | medium-grey centre | light right]` card where the centre stands out against the dark flank and looks lighter (`\widehat{a} = +`), does pale interior contrast contribute to its standing out (`M_u(b, +)`), or can it stand out solely by its outline border (`ConspicuousOnlyByOutline`)? Status: clarification accepted, bridge **`HOLD`** (`NOT_DERIVABLE_UNDER_STATED_TERMS`).
3. **Silent three-form codebook (`T10`):** holding silent inner form `ma-lu` (`00`) fixed against unspoken alternative `sa-lu` (`10`, differing at opening `ma`/`sa`) versus `ma-ri` (`01`, differing at ending `lu`/`ri`), `T10` shows on paper (`kernel_build: NOT RUN`) that opening-contrast contribution and whole-beat cadence both satisfy the formal mismatch inputs (`NOT_DERIVABLE_UNDER_STATED_TERMS`) and warns (`T10` §6) that asking *"was it the opening?"* can introduce emphasis absent from the original act. On Route U, `T10`'s symmetric Boolean circuit `orTerms` (\(g(x) = x_0 \lor x_1\) with per-port resets) selects a role that swaps equivariantly with port names (fixing `G06`'s hardcoded \(g(s) = [s_\ell < s_c]\)), without turning operational sensitivity into a phenomenal foil.

[jeremy_clarification_questions.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/jeremy_clarification_questions.md) §4 withdraws an earlier self-certifying decision matrix and replaces it with seven distinct response categories: (1) unclear proposed distinction, (2) exercise not performed, (3) stipulated alternative absent, (4) cannot tell or recall, (5) distinction noticed only during the later comparison, (6) predicted feature contributed in that single case (first-person account, not an independent provenance proof or general law), and (7) entry terms held while the predicted feature did not contribute (candidate countercase). Recorded experiential status across the folder: **`Clarification required; no experiential outcome established`**. `OWE-11004` stays open.

Within the forty-year dwell and reunion (`U018`–`U019`, `A001`), two crew members aboard Ship 1 share approximately the same proper duration while differing in how they undergo maintaining the return beacon (fidelity versus captivity), confirming that proper-time differences do not explain experiential differences. `A001` §2 interprets ontological, epistemological, and eschatological containers as commitments enacted by the crew (naming crew/promise/repair, testing testimony and errors, orienting present sacrifice toward a hoped-for return), and warns (`A001` §5) that `LawfulTransport` (`WTFATA`) must keep **understanding**, **endorsement**, and **authority** separate so disagreement at reunion is not treated as failed contact. The institutional monographs listed in [document_index.md](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/experiments/gerunds_reunion_astra/docs/document_index.md) §4 (`InstitutionalCorrection`, `WarrantAndDeception`, `SituatedInquiry`, first-contact papers; note `PR #346` on `origin/main` flattened `code/cognitive_warfare/src`) remain available dependencies and are not broadly expanded here.
