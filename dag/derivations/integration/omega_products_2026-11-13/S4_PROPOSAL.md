# S4 proposal: physical C5 and an observation adapter

Status: **software and firmware implementation approved on 2026-11-14**.
The user requested the results and parts list before physical testing. The
proposal below is retained as the agreed design; physical acceptance remains
pending. See [the S4 delivery](s4/README.md) for actual implementation and checks.
Prepared 2026-11-14.
The allowance in [EXPERIMENTS.md](EXPERIMENTS.md) is 36 engineering hours,
including up to 10 hours of user participation. The equipment cap remains
US$300 total, starting with no equipment. These are ceilings, not measured
effort or a delivery promise.

The intended result is a small physical instance of the same C5 contract used
by AutoP: discrete XOR gates produce residuals and face defects; a Rust
controller samples them; AutoP obtains a permitted observation and returns a
checked repair plan. Acceptance requires actual board measurements as well as
software checks. Firmware compilation or a simulated transcript alone does
not complete physical S4.

## Sources and dependencies

- The roadmap's S4 row and the existing [hardware design](HARDWARE.md),
  [pin-level schematic](atpu_c5_schematic.svg),
  [gate netlist](atpu_c5_netlist.tsv), and
  [design calculation](design_check.json). Preserve these historical files.
  Any correction gets an explicitly versioned S4 design and a stated reason.
- S1's [contract](../../../../code/rust/autop_s1/contract.json),
  [observation-authority interface](../../../../code/rust/autop_s1/src/runtime.rs),
  and independent result checker; S2's
  [capability boundary](../../../../code/rust/autop_s2/src/bridge.rs).
- S3 PR [#115](https://github.com/dbccpage/omega_codex/pull/115), head
  `3a876b9ec4842614933755db68495a88b5dbe8f2`; its checked code is
  `6f61f9c84117dae29270bc352ad2e9f94b573e70`. PR #115 was open and unmerged
  when this proposal was prepared. This proposal does not merge it. Resolve
  any S3 review changes and pin the implementation baseline when S4 begins.
- Existing finite mathematics in DER-342/338/339, through
  `WitnessedDifference.EditableChordSquare`, `HiddenChordSquare`, and
  `PricedHiddenChordSquare`. S3's [coverage](s3/coverage.json) remains the
  boundary of its proofs; physical origin is not among those results.

The existing netlist was calculated over 512 Boolean inputs, not physically
tested. Legacy ATPU/AutoP projects remain read-only references. There is no
FPGA import, legacy build, new Atlas/DAG claim, or external contact in S4.

## Assumptions for agreement

1. The supplied model remains F2 with vertices `0,1,2,3` and edge order
   `01,13,32,20,03`, first edge at bit zero. The public board, edit permissions,
   offered instruments, prices, and budget retain S1/S2 meaning. Successful
   execution returns a repair plan; it does not commit an edit.
2. The physical encoding uses 3.3 V digital logic and the proposed wiring.
   Inputs must settle before sampling. An initial 1 ms settling delay is an
   engineering choice to test, not a proved electrical bound.
3. In manual mode, the operator sets the hidden chord independently and keeps
   it fixed from session arming through closing. Stable repeated samples can
   expose some faults; they cannot prove the switch never changed. There is
   no hardware latch or physical access-control theorem in this slice.
4. The board, firmware, USB link, and host observation adapter are trusted
   measurement infrastructure. The public AutoP input contains no hidden
   chord. Mode restrictions prevent accidental access through the supported
   API, not hostile firmware, privileged native code, or physical probing.
5. Checksums and digests detect specified corruption and bind records. They
   do not authenticate a device or establish that a physical measurement
   happened. A consistent fabricated reading from trusted infrastructure
   cannot be ruled out by the finite checker alone.
6. Abstract read price, reserved edit price, GPIO sample count, protocol
   attempts, MCU time, and laptop elapsed time are separate quantities.
   A successful logical observation may use several electrical samples.

## Selected device and budget

Use a **Raspberry Pi Pico 2, non-wireless, with fitted headers**, and four
**TI SN74HC86N, PDIP-14** quadruple XOR packages. Fifteen gates implement the
existing network. The laptop is the host; an additional Arduino or full
Raspberry Pi computer is unnecessary for this experiment.

The controller family and GPIO are documented by
[Raspberry Pi](https://www.raspberrypi.com/products/raspberry-pi-pico-2/).
TI specifies the selected part's XOR function, through-hole package, and
2-6 V supply range in its
[datasheet](https://www.ti.com/lit/ds/symlink/sn74hc86.pdf).
Use the existing design's 3.3 V supply, four local 100 nF decouplers, 10 uF
rail capacitor, input pulldowns, and manual/bench jumper. No novel component
or inductor is required.

Retain the original purchasing allowances:

| Equipment | Allowance USD |
|---|---:|
| Pico 2 with headers and USB data cable | 15 |
| Four XOR ICs and two spares | 12 |
| Two breadboards and jumper wires | 22 |
| Capacitors, resistors, switch, headers, jumper and LED | 12 |
| Digital multimeter | 22 |
| Basic 3.3 V compatible USB logic analyser | 20 |
| Soldering kit, stand, eye protection, cutters and perfboard | 45 |
| Coarse USB voltage/current meter | 12 |
| Equipment subtotal | 160 |
| Shipping, tax, replacements and contingency | 60 |
| Planned total | 220 |
| Unallocated amount within the hard cap | 80 |

These are allowances, not verified delivered quotations. The
[TI direct store](https://www.ti.com/product/SN74HC86/part-details/SN74HC86N)
showed no stock at inspection; distributor availability and the delivered
basket must be checked before ordering. An equivalent replacement needs a
datasheet/pinout check and a recorded design revision. No purchase is made by
this proposal. The $80 is not allocated to an FPGA in S4.

Perfboard is optional after breadboard acceptance. Low-cost measurement tools
support functional debugging; no nanosecond propagation or per-gate energy
claim is an acceptance target.

## What will be implemented

### 1. A board-independent Rust protocol and host adapter

Add bounded framing and a host command for the Windows laptop. Keep the
protocol specification explicit: version, payload length, command/mode,
session token, sequence number, request context, response status and checksum.
Unknown versions, malformed or oversized frames, stale sessions, duplicate
requests, wrong context and timeouts must fail without producing accepted
observation evidence. Disable automatic retries of an ambiguous observation;
record the failure and require a fresh operation/session as appropriate.

The active session binds the board ID/version, public bits, allowed offers,
firmware identity, wiring revision and source/request context. Session tokens
are freshness identifiers, not authentication credentials. A reset or
disconnect invalidates the live session and its eligibility for new readings.

S1 already accepts an observation-authority interface. S2 currently accepts
only its concrete `FixtureCapability`; that is the necessary integration
change. Introduce a narrow board-bound capability interface with an issued
reading ledger, retain the existing fixture entry points, and route the new
device adapter through the same preparation, budget and verification path.
Do not add AutoP syntax, change set semantics, or bypass source/input/board
checks to make a device response fit.

Keep an S4 run envelope alongside the unchanged S1/S2 result: mode, session,
protocol transcript, sample counts, timing, firmware/wiring hashes and live
ledger association. Rechecking a saved transcript reports recorded replay;
it must not manufacture a live issuing authority from the same untrusted
receipt being checked. Preserve S3 evidence. Any changed verification source
closure gets a new S4 receipt and an explicit current-receipt selection in the
gate, rather than rewriting the published S3 record.

### 2. Rust firmware with separate bench and manual modes

Use the RP2350 Arm target `thumbv8m.main-none-eabihf` and the maintained
[rp-hal support](https://github.com/rp-rs/rp-hal). The inspected laptop has only
the Windows Rust target installed and no matching embedded HAL/USB crates in
the inspected cache. Implementation therefore includes one bounded setup:
install the target and fetch/pin the required embedded dependencies and UF2
tooling. Then build with locked dependencies offline. Do not install a large
IDE or change the pinned Lean toolchain.

Keep all source in `code/rust`; gate the firmware target so ordinary host
workspace tests still run. Produce a UF2 image, image hash, reproducible build
instructions and a serial bring-up command. The firmware drives inputs and
reads physical GPIO; it must never substitute calculated expected outputs
when hardware is absent or a read fails.

- **Bench mode:** drive all nine inputs, settle, sample the eight outputs, and
  return commanded input and measured output. This is an openly controlled
  test, with no hidden-state claim.
- **Manual mode:** isolate GP6 from the chord using J1 and configure GP6 as an
  input/high impedance. Hold vertex-label drives at zero during observations.
  The selected chord reading then comes from `r03`; face and outer-parity
  readings come from their corresponding physical outputs. Return only the
  requested offered instrument. Raw bench sampling and bench chord writes
  are unavailable in an armed manual session.

Start with a 1 ms wait and three agreeing samples of the selected signal at
declared intervals. Report one charged logical read and all actual GPIO
samples separately. Refuse instability. No successful evidence may be issued
from a timeout, reset, malformed response or disconnected-device fallback.
An electrically stuck but stable valid-level signal requires bench diagnostics;
the protocol alone cannot identify it as false in manual mode.

### 3. A small Lean circuit refinement

Formalize the named finite gate network and prove these intended statements:

- For every five-bit edge word `h` and four-bit label word `u`, the network's
  residual output for edge `ij` equals `h_ij xor u_i xor u_j`.
- Its two face outputs equal the existing C5 face defects and are independent
  of `u`; the outer output is their XOR.
- All five residuals vanish iff the **supplied** labels fit every edge. Both
  face outputs vanish iff **some** labels fit, using the existing finite C5
  result. Do not confuse these two conclusions.

Bind the formal model to the concrete TSV netlist through an independently
checked translation/comparison. A proof about a second handwritten formula
alone is insufficient. These are Boolean-circuit statements, conditional on
the physical encoding and sampling assumptions above. They do not verify
voltage thresholds, firmware machine code or USB hardware.

Publish actual theorem signatures and axiom dependencies. Require no `sorry`
or new axiom; keep the mathematical core within the existing
`propext`/`Quot.sound` ceiling. Keep any operational transport dependencies
separate, as in S3.

### 4. Assembly instructions and measured evidence

Supply a staged wiring guide, rail/continuity checks, one-gate bring-up and a
one-command corpus runner. The operator performs physical assembly, connects
USB, sets the manual switch and records meter readings. I handle the code,
firmware, test generation, expected outputs and evidence report.

Use the existing circuit-specific safeguards: 3.3 V rather than VBUS, ground
the unused XOR inputs, and move J1 with power off. Include board photographs,
actual part/board revision, supply reading, firmware/wiring hashes, all raw
replies, failure history and sampling settings in the physical run record.
Preserve failed runs. Parts delivery and the user's assembly session are
external prerequisites, not something a laptop simulation can replace.

## Checks and acceptance

| Layer | Required check | Pass condition / limit |
|---|---|---|
| Netlist and formal circuit | Pin/gate ownership, power/unused inputs, net resolution; independently evaluate all 32 edge words x 16 label words | All 512 Boolean vectors agree with direct endpoint equations; Lean circuit statements compile |
| Rust protocol and authority | Round trips; corruption, oversize/truncation, wrong version/context/mode, replay, reordered replies, reset, unplug and timeout; test forged/resealed receipts against the live ledger | No malformed or unissued response becomes accepted evidence; each failure has an explicit outcome |
| Firmware | Locked Arm build and UF2 production; pin direction/mode checks; fake I/O tests of the shared state machine | Correct build artifacts and host tests; no claim of device execution before flashing |
| Physical bench | All 512 combinations, once in canonical order and once in a recorded shuffled order | 1,024 trials, zero mismatches across all eight sampled outputs; retain any unstable samples or failures |
| Distinct mathematical meanings | Count outcomes in each complete 512-vector sweep | Exactly 16 all-zero-residual pairs, versus 128 pairs with both faces flat |
| Physical hidden chord | Twenty fixed-switch trials, ten per hidden value in recorded mixed order, using the fixture below | Same public problem data with fresh trial bindings; exactly one charged separating observation; correct different repair plans; receipts survive serialization/rechecking |
| Failure evidence | Controlled stale-session/reply corruption tests and physical unplug/reset tests; safe disconnected-input diagnostics | Never report a successful physical run from missing data; electrical diagnostic coverage is reported separately from protocol fault coverage |
| Regression | Offline Rust workspace, pinned full Lake build, required S1/S2/S3 gates, relevant C5 comparisons and receipt verification; fresh scoped firmware/circuit build | Existing software behavior retained; new source closure verified without rewriting historical evidence |

For the manual experiment use outer bits `(0,0,0,1)` in the declared edge
order, i.e. packed outer `8`; editable mask `5` (`01` and `32` only). Offer
`chord=3`, `left_face=1`, `right_face=2`, with budget `2`. Hold label drives at
zero. The expected result is:

| Hidden chord set by operator | Face outputs | Minimum permitted plan |
|---|---|---|
| 0 | `(0,1)` | Flip `32`, mask `4` |
| 1 | `(1,0)` | Flip `01`, mask `1` |

Both cases have minimum edit cost one. The left-face observation costs one
and distinguishes them. The AutoP source and public problem fields
(outer bits, edit mask, prices and budget) are identical. Trial freshness
fields differ: allocate board versions, session tokens and request IDs
independently of the chord value. Report those differences; the complete
serialized invocation is not claimed to be byte-identical across trials.
Record operator ground truth outside the solver input. Changing the hidden
switch or public board starts a new physical trial and version/session;
no old evidence is reused across that change. These runs
return plans. Any later demonstration of applying a plan is a separately
recorded validation operation, not an implicit commit by S1.

Mutation checks must distinguish actual faults: swap residual pins, drop a
face input, change an edge order, bypass session binding, leak a raw bench
reply into manual mode, or replace measured output with calculated output.
Tests must fail at the intended obligation. A checksum-preserving malicious
measurement can still be consistent with a different hidden chord; do not
promise rejection without independent ground truth or stronger hardware trust.

## Effort, completion and remaining questions

Plan within 36 engineering hours: 4 for interface/design reconciliation,
8 for firmware/toolchain, 8 for host integration, 6 for proofs and automated
checks, 8 for assembly/physical debugging, and 2 for the evidence report.
User participation within that total is up to 10 hours, mainly assembly,
measurements and review. Track actual effort; this proposal does not invent
past time logs or assume the whole 300-hour reserve remains available.

The laptop package can be prepared before components arrive. Report it as
**software ready, physical acceptance pending** until the real board passes.
If parts, setup or debugging exhaust the allowance, return the measured
failure and remaining obligation rather than extending the schedule silently.
Optional soldering must fit the remaining allowance or wait.

Proposed defaults for the unresolved choices are: Pico 2 as above; USB serial
with bounded framing; physical manual switch without a latch; one active
request at a time; no automatic retry after an ambiguous read; S1/S2 receipt
semantics retained; a separate physical run envelope. Exact dependency pins,
delivered part availability and actual electrical settling remain to be
resolved during the agreed implementation and recorded before measurement.

S4 success establishes a measured finite circuit and a functioning observation
path into AutoP under the stated trust assumptions. Performance against GPUs,
new semiconductor physics, distributed agents and the S5 experiment are
outside this slice. No implementation begins before agreement on this proposal.
