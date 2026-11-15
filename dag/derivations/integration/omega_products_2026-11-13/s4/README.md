# S4: C5 host and Pico 2 firmware

**Software delivery; physical acceptance pending.** The user approved this
implementation on 2026-11-14 and requested results and parts before physical
testing. No device has been flashed, connected, measured or ordered for this
delivery. [The review](review/REVIEW.md) records the corrected implementation and
current checks; [RESULTS.md](RESULTS.md) preserves the earlier delivery results.

## Scope and source

S4 implements the [agreed proposal](../S4_PROPOSAL.md): a fixed C5 XOR circuit,
bounded USB observation protocol, Pico 2 firmware and AutoP capability adapter.
It starts from S3 commit `3a876b9ec4842614933755db68495a88b5dbe8f2`
([PR #115](https://github.com/dbccpage/omega_codex/pull/115)). Review integrates
S3's merge into main at `dbaa640902b195a997979360f88dd8e731d5da26`; #119 now
targets main. Earlier source and evidence pins remain historical records.

The [original netlist](../atpu_c5_netlist.tsv),
[schematic](../atpu_c5_schematic.svg), [design calculation](../design_check.json),
and S1/S2/S3 historical evidence remain unchanged. Wiring revision 1 uses
exactly that netlist. Firmware/protocol sources are new; the small S2 extension
preserves its fixture entry points and introduces a trusted `BoardCapability`
interface. There is no new AutoP syntax or edit-commit operation.

Legacy Anomalon sources were not modified or built. Their earlier provenance
remains in [PROVENANCE.md](../PROVENANCE.md). The new HAL adaptation and exact
inspected blob IDs are in the [firmware README](../../../../../code/rust/atpu_c5_firmware/README.md).
The host uses serialport 4.8.1; firmware uses rp235x-hal 0.4.0, cortex-m 0.7.7,
cortex-m-rt 0.7.5, embedded-hal 1.0.0, usb-device 0.3.2 and usbd-serial 0.2.2.
All transitive versions are locked in Cargo.lock.
Setup installed the Arm target and filled the active Cargo cache. The proposal's
initial cache inspection did not use the active Cargo home, so absence from
that inspected cache was not evidence of absence from the active one.

## Delivered path

```mermaid
flowchart LR
    A[AutoP source and public input] --> B[S2 preparation and S1 budget check]
    B --> C[Board capability and live issued-reading ledger]
    C --> D[Fixed USB protocol]
    D --> E[Pico 2 GPIO sampling]
    E --> F[Four physical XOR ICs]
    C --> G[Independent S1 result checker]
    G --> H[Serialized receipt and run transcript]
```

The physical box is the remaining experiment. Automated tests replace GPIO
with an explicitly synthetic implementation of the same protocol state
machine; the production CLI has no simulated-device fallback.

- `code/rust/atpu_c5_protocol`: dependency-free `no_std` framing, receiver,
  command states, mode restrictions and sampling policy.
- `code/rust/atpu_c5_firmware`: RP2350 Arm USB/GPIO executable; high-impedance
  outputs on disconnect, timeout, close or protocol failure.
- `code/rust/atpu_c5`: Windows serial host, exact invocation binding,
  recording/replay, circuit oracle, actual Lean comparison and fault tests.
- `code/rust/atpu_c5/lean`: seven circuit theorems and a 512-row executable.
  The gate also translates the actual TSV into Lean and checks an eighth,
  generated equality theorem. Exact signatures and axiom sets are in
  [the current circuit receipt](review/circuit_lean_receipt.json).

The source-bound [S3 regression receipt](review/s3_regression_lean_receipt.json)
checks the modified S2 source closure without replacing earlier S3/S4 evidence.
Direct library callers must successfully check HELLO identity before arming;
this requirement is enforced by Client as well as the CLI workflow.

## Build and check

From the repository root, with Rust and the pinned Lean 4.33.0 toolchain:

```powershell
# One-time setup; later commands are locked and offline.
rustup target add thumbv8m.main-none-eabihf
cargo fetch --locked --manifest-path code/rust/Cargo.toml
cargo build --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5 -- --include-ignored --test-threads=1
cargo build --offline --locked --manifest-path code/rust/Cargo.toml -p omega_atpu_c5_firmware --features device --target thumbv8m.main-none-eabihf --release
lake build
cargo test --offline --locked --manifest-path code/rust/Cargo.toml --workspace
```

The firmware binary is feature-gated out of ordinary host tests.
[firmware/review/manifest.json](firmware/review/manifest.json) binds the corrected UF2 and ELF
hashes, source/build fingerprint, compiler and conversion tool. The UF2 and its
identity file are in [firmware/review/](firmware/review/). The earlier firmware
is preserved but superseded; do not flash it. The ordinary S4 gate recomputes
the bundle's source/build fingerprint and checks image/identity hashes, rejecting
the stale original image and mutated inputs. This is artifact consistency,
not a proof of binary correctness. A source fingerprint is not device
attestation. The Arm execution mode does not install secure-boot keys or OTP.

Conversion uses the official [picotool 2.3.1 Windows archive](https://github.com/raspberrypi/pico-sdk-tools/releases/download/v2.3.1-0/picotool-2.3.1-x64-win.zip).
After verifying its SHA-256 against the manifest:

```powershell
picotool uf2 convert code/rust/target/thumbv8m.main-none-eabihf/release/atpu-c5-firmware -t elf atpu-c5.uf2 -t uf2
picotool info -a atpu-c5.uf2 -t uf2
```

Copy the `firmware-identity.json` from the corresponding Arm Cargo build output,
not a host build output. Different compiler, flags or sources can change the
fingerprint/image; always keep the image, identity and manifest together.

## Handoff and limits

Start with [the physical testing plan](PHYSICAL_TEST_PLAN.md), then the
[parts list](PARTS.md), [assembly/acceptance guide](ASSEMBLY.md), and
[wire protocol](PROTOCOL.md) when physical testing is agreed. The protocol
returns GPIO samples, never calculated expected outputs. Bench mode compares
all 512 inputs twice. Manual mode exposes one offered bit once per armed
session and keeps GP6 electrically disabled. AutoP returns a checked plan;
it does not physically apply it.

Trust assumptions remain explicit: honest firmware/adapter, correct wiring,
valid logic levels, a fixed hidden switch during each trial, and adequate
settling. Three stable samples cannot establish those assumptions. CRC32,
source hashes and session binding detect specified mistakes; they do not
authenticate a board or prove physical truth. Failed/timeout observations
have no accepted evidence and may have an unknown sample count. No retries
are automatic. Saved replay checks frame integrity/binding and is labelled
`RecordedReplay`, never a new live authority.

Formal results concern a finite Boolean circuit. They do not verify machine
code, electrical thresholds, analog settling, optimal hardware, general
computation or GPU performance. The planned equipment total is $220 within
the $300 cap; no FPGA or new component physics is required. Physical S4 and
any later slice still need their own results/review.
