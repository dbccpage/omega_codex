# Independent challenge of the Case M encounter

**Verdict.** The schedule and the faithful-action prediction pass the five challenges below on their stated terms. A and B can deliberate on S1 and Bob can commit on S3 before any current input crosses the wings. Under uniform independent settings and faithful commitments, the specified resource wins with probability 17/20. The specified local repair attains 3/4 with the same single-wing marginals. Both sealed packets can reach the rescue controller on S1 at coordinate time 430. These results describe one conditional decision protocol. [Schedule](encounter_schedule.md) · [Payoff derivation](encounter_payoff.md)

| Challenge | Independent result |
|---|---|
| Wrong payoff or resource | The Rust checker reads all sixteen entries of each table from the explicit lists proved in T06. With trial order `x,y,a,b`, denominators of 20 and parity `a XOR b = x*y`, its direct count gives 68 wins per 80 units for the resource and 60 per 80 for the repair. The signed numerators are 56 and 40. Enumerating all sixteen local bit assignments gives a best score of three settings out of four. The general mixture bound is in Lean. |
| Apparent early message | Both tables have weights 10 and 10 at each wing for every pair of settings. An actual leak in which Alice reports Bob’s new setting switches her setting-conditioned marginal from 1 to 0. The repository’s no-signalling checker rejects that control. |
| Settings, actions and missing trials | A reversed crew instrument setting gives 40/80. Reversing only the crew’s committed bit gives 12/80. Refusal whenever the crew instrument reads 1, scored as failure, gives 34/80. A local constant-zero strategy would appear perfect if the receiver discarded the 11 context. Keeping the four issued settings gives 3/4. |
| Calibration and delayed footage | Monotone rectangle sums put the retarded camera delay between 1,322,160 and 1,322,170 coordinate seconds. A 630 nm source pilot arrives at about 617.14 nm. Reversing the calibration factor when reconstructing the source gives an error over 20 nm. The source interval lasts 98 source seconds and 96 camera seconds. A 97-camera-second deadline has the opposite decision under equal rates, even allowing a total timing error of 0.25 camera seconds. |
| Full decision windows, relays and reception | Independent radial integration gives a direct centre-to-centre flight between 312.3690 and 312.3692 coordinate seconds. The actual nominal human intervals round to 92.12 and 96.04 proper seconds. With each endpoint’s 0.5-second optical allowance and the outward timing guards, both directed margins exceed 197 and 205 seconds respectively. An immediate relay through C takes over 2,644,000 seconds. Exposing Bob’s bit at time −259 reaches S1 before the time-60 measurement. A gate at time 400 can miss the latest valid Bob dispatch. The time-430 gate accepts it. |

The integral replay is a floating-point cross-check of the analytic derivation. Monotonicity gives the two rectangle sums independently of the closed-form logarithm. The proof for **every** causal relay uses the metric inequality and triangle inequality in the schedule. Lean checks the outward-rounded integer margins. The source frame that reaches C, the rescue controller’s two inputs, and C’s eventual reading are three distinct event relations. [Schedule and relay derivation](encounter_schedule.md) · [Lean arithmetic](../lean4/encounter_schedule.lean)

A and B can see the same color and disagree about the rescue. The protocol records setting and action bits and includes every issued trial. Someone can refuse for reasons the bits never record. No input to this checker asserts that either person experienced a color, that their experiences matched, or that their decision was willing. Passing the check leaves the experiential account in OWE-11004 open. The Case M clock calculation covers the specified stationary dwells. OWE-11003 still includes the relation between a general passage tally and a physically calibrated history. [Open obligations](../../../dag/next_owed.md)

## Replay

From the repository root on Windows with Rust installed, use a fresh executable in the temporary directory.

```powershell
$encounterExe = Join-Path ([IO.Path]::GetTempPath()) ("encounter_controls_" + [guid]::NewGuid().ToString("N") + ".exe")
rustc --edition=2021 --test experiments/gerunds_reunion_astra/code/rust/tests/encounter_controls.rs -o $encounterExe
if ($LASTEXITCODE -ne 0) { throw "Encounter controls did not compile" }
& $encounterExe --test-threads=1
if ($LASTEXITCODE -ne 0) { throw "Encounter controls failed" }
```

On 2026-11-20 UTC, rustc 1.99.0 on Windows x86-64 ran five tests. Five passed, zero failed, zero ignored. The baseline was Omega commit `daa9cec2eb58801d859bf38ee8b737960dd1c066`. The adapter calls the repository’s binary-box validity, marginal, no-signalling, correlator and CHSH functions directly. Its test-only reader expects the two listed theorem statements in this exact T06 source. The Lean gate separately establishes that the lists equal the resource and its attaining local extension. [Rust controls](../code/rust/tests/encounter_controls.rs) · [Repository binary-box API](../../../code/rust/src/spine/information/no_signalling_core.rs) · [T06 source](../lean4/t06_verified.lean)

| File replayed or inspected | SHA-256 (file bytes) |
|---|---|
| Rust challenge | `4fb05e60346fcbd5e6801451472381142270d4cc4ed2d903f83d60c2d0ef0d6a` |
| Repository binary-box API | `291ac3a1632884430d634f42eb37a92acce7dccdde01b149689793848a5d68c3` |
| T06 verified Lean source | `edca3aa2e5962922fd4cf69950f765e9175b52c790ed656b1ff3681885267d64` |
| Original T01/T03/T06 gate receipt | `a7a55f520187ade6bf7b0e8f7b5f15e315fe99994fbc2cdb5fe2a341fbcc3046` |
| Combined Case M Lean gate receipt | `750fd13a83d5541ce8dfd5a25e2fab3499c1365a3e028e41719a8abaeddfcf77` |

The original receipt at `c2459e8700cea40e0d9287dcf48fd0f267dbc50c` binds this T06 file hash and records its verified source passing. Of the fourteen printed T06 declarations, five have no axiom dependencies and nine list `propext` and `Quot.sound`. The Rust result is a separate finite replay. Stage A supplies the schedule and Stage B consumes the existing state-to-table result. Physical realization, human decisions and rescue outcomes are terms of the thought experiment. [Historical gate](t01_t03_t06_lean_gate_receipt.json) · [Relocation gate](t01_t03_t06_relocation_receipt.json)

The combined gate binds the current schedule and payoff Lean source digests and records all five schedule and ten payoff declarations passing. The original T03 verbatim control still exits 1. The final action policy also records original issued inputs separately from entered instrument settings. The controller evaluates a wrong-setting trial against the original inputs and records a missing authorization as a failure at the time-430 gate. These are the policies exercised above. [Combined Lean gate](encounter_lean_receipt.json) · [Receiving policy](encounter_payoff.md)
