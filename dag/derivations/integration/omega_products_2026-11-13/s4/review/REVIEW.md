# PR #119 review and corrected handoff

Reviewed 2026-11-14. S3 was merged first as PR #115 at
`dbaa640902b195a997979360f88dd8e731d5da26`. S4 integrates that main revision
and is retargeted to main. Corrected implementation and physical plan commit:
`1ed258a4857c45f2848c13dc8c12efa950bff862`.

## Findings and fixes

1. **Identity handshake could be skipped through the public library.** The CLI
   performed HELLO, but `Client::arm` and direct `DeviceCapability` callers
   could issue a reading without validating the expected firmware fingerprint.
   The new regression actually returned `AnswerChecked` on the old code.
   Client now requires successful identity/wiring verification before either
   ARM and clears it on invalidation. Tests cover skipped HELLO with matching
   and wrong expected fingerprints, bench/manual arm refusal before transport,
   and failed HELLO followed by ARM. Existing positive/manual/fault tests pass.
2. **Startup could enable GPIO before arming.** In locked rp235x-hal 0.4.0,
   `gpio/pin.rs::set_function` changes SIO direction and writes IO_CTRL with
   all override fields cleared. The original sequence disabled OE and then
   converted to output; the conversion removed that disable. Drivers now stay
   `FunctionSioInput` throughout, use OUTOVER for values, and explicitly enable
   OEOVER only for the allowed pins after arming. Release disables OEOVER;
   manual mode never enables GP6. This is supported by pinned-source review
   and an actual fresh Arm release build, not an electrical measurement.
3. **Prevent a corrected source from shipping with a stale image.** A new
   artifact consistency test recomputes the ordered source/build fingerprint,
   checks image and identity hashes, inspects UF2 blocks and the embedded
   fingerprint, and rejects the original bundle, changed source, altered image,
   identity, and build metadata. It does not prove the binary implements the
   source or attest a connected device.

The earlier UF2/identity/manifest and all earlier receipts/results are preserved.
Active documentation points to [the corrected bundle](../firmware/review/manifest.json),
and the original bundle is explicitly marked superseded. No protocol version,
wiring revision, circuit netlist, AutoP syntax, or mathematical statement changed.
No legacy Anomalon source was modified or built.

## Checks and exact scope

[results.json](results.json) records commands, exit codes, durations and log
hashes. Raw logs are retained locally in `.lake/pr-review/s4/`. The failed
pre-fix regression is retained as evidence, not counted as a passing gate.

- Full pinned Lean 4.33.0 build: 399 jobs passed.
- S4 with Lean explicitly enabled: 16 tests passed, zero ignored. This includes
  the actual 512-row Lean circuit census, generated TSV equality, three semantic
  wiring mutants, three firmware-bundle tests, and the handshake regression.
- S3 regression gate: three tests passed, 4,848 actual Lean requests including
  2,048 C5 cases, with no mismatches. Both source-bound receipt suites were
  explicitly recorded to new review paths and rerun with recording disabled.
- The synthetic bench covers 1,024 trials (canonical and shuffled sweeps),
  each with 16 zero-residual and 128 flat-face pairs. Both manual hidden-chord
  cases retain their different expected repairs. Sixteen reply faults, seven
  context mutations, all 1,024 single-bit frame corruptions and 127 frame
  fragmentation splits remain covered.
- Fresh offline locked Arm release build passed in a previously absent target
  directory. Picotool 2.3.1 converted and recognized the RP2350 image.
  UF2: **69,120 bytes**, SHA-256
  `52cc4da60d3cdf34469f97ef58c5581184fb5af4838685fde977338c88c3ac68`.
  Source/build fingerprint:
  `ca2b611ae28b10ec81eccbb175d0d1f837c3fe919a53ed6c5ae9fa73d03ebe34`.

The offline workspace build passed, and the full workspace test run on the
corrected implementation returned **3,563 passed, zero failed, 11 ignored**.
Default counts include opt-in functions that return early; explicitly enabled
S1/S3/S4 and live-census runs are recorded separately in results.json alongside
S2, Fisher compilation and formatting. The existing unused-function warning and the
locked proc-macro-error2 2.0.1 future-compatibility warning do not fail this
toolchain's checks. No dependency upgrade was introduced for this review.
These are local gates; the repository does not use hosted Actions.

All exact theorem statements and dependencies are unchanged. The current
[circuit receipt](circuit_lean_receipt.json) contains seven authored statements:
network faces equal the C5 face defect and are independent of supplied labels;
both faces zero iff the edge word assembles, equivalently admits labels;
outer parity equals the XOR of the two faces; residual outputs equal the
residual specification; zero residuals iff the supplied labels fit. Five use
no axioms, one uses `propext`, one uses `propext` and `Quot.sound`. The generated
TSV-to-network equality uses no axioms. The current [S3 regression receipt](s3_regression_lean_receipt.json)
retains its 49 statements: 12 axiom-free, 18 with `propext`, 19 with both.
The operational JSON transport additionally uses `Classical.choice` outside
the proof library. [THEOREMS.md](../THEOREMS.md) preserves the printed S4 types.

## Physical boundary

[PHYSICAL_TEST_PLAN.md](../PHYSICAL_TEST_PLAN.md) provides the buy-first list,
one-gate first session, complete assembly/firmware/bench/manual sequence,
acceptance criteria, evidence recording, and rough human time allowances.
Essentials have an $83 allowance before fees; the complete planned equipment
total is $220 including $60 contingency, within the $300 cap.

No hardware was ordered, connected, flashed or measured. Pinned HAL source
inspection and simulation do not establish startup waveforms, electrical
thresholds, stable physical truth, or performance. GPIO diagnostics remain
part of physical acceptance, with GP6 also isolated by J1 in manual mode.
There is no claim of NVIDIA competitiveness, new component physics, energy
advantage or completion of a later slice.
