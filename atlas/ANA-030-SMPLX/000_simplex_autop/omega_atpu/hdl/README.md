# ATPU hardware v0: a rank-certificate checker on a $70-class FPGA

Date: 2026-11-11. AuthorityEffect: None. This is a proposal with simulation evidence. Nothing here has run on a physical board yet.

## What it is

The first ATPU kernel in hardware is the **checker**, not the solver. It is the hardware twin of `omega_atpu::modp::check_rank_certificate_for`.

Given an integer matrix A (m × n), a prime p, and a certificate from any engine, it accepts "rank(A mod p) = r" only when both bounds hold:

- **r ≤ rank.** The certificate supplies X (r × m) and pivot columns c₁ < … < c_r. The checker verifies (X·A)[i][c_j] = [i = j] mod p, which says X·A·Y = I_r.
- **rank ≤ r.** The certificate supplies n − r kernel vectors v_t, each equal to the unit vector on the free columns. The checker verifies A·v_t = 0 mod p. The vectors are independent, so nullity ≥ n − r.

It never eliminates. It only multiplies, reduces mod p and compares, so it stays small and its logic is easy to audit. A wrong or tampered certificate can produce a rejection, never an acceptance. That is the same proposer/checker split the Rust crate already uses, now in silicon.

The checker runs the checks in the Rust checker's order, so it gives the same verdict code and the same failing indices (i, j) or (t, row).

**Why this kernel first:** it is fixed-size, exact and integer-only. It is also the trust anchor: if the checker is right, any proposer (CPU, CUDA, a future ASIC, an analog toy) can be wrong without harm.

## Declared envelope

Outside this envelope the device answers `BUDGET_HW_LIMIT` (0x30). That is a stop with no evidence, never a guess.

| Limit | Hardware | Rust checker |
|---|---|---|
| matrix side m, n | ≤ 16 | any |
| modulus p | prime, < 2^16 | prime, < 2^31 |
| A entries | i32 | i64 (the frame encoder refuses anything wider than i32) |
| frame length | ≤ 827 words (the longest in-envelope certificate) | — |

`hardware_envelope()` in the generator states the exact rule. The modulus binding and the 2^31 bound agree with Rust. Next, p ≥ 2^16 is a budget stop. Then primality agrees with Rust. Then a side above 16, or a frame longer than 827 words, is a budget stop. Every later check agrees verdict for verdict.

**Acceptance invariant.** HWAccept(F) ⇒ Complete(F) ∧ WellFormed(F) ∧ Prime(p) ∧ LowerValid ∧ UpperValid:

- *Complete:* every word parsed, with `s_last` on exactly the final word.
- *WellFormed:* shapes, counts, pivot order and entry ranges all checked.
- *Prime(p):* trial division up to √p.
- *LowerValid:* (X·A)[i][c_j] = [i = j] for all i, j.
- *UpperValid:* every v_t is unit on the free columns and A·v_t = 0.

Today this is **tested, not proved**: 1080 vectors and 13 mutants (below). A SymbiYosys proof is deferred (next steps).

## Verdict codes

| Code | Meaning | a, b |
|---|---|---|
| 01 | ACCEPT | rank, 0 |
| 10 | modulus mismatch (certificate is for another p) | |
| 11 | modulus ≥ 2^31 (refused) | |
| 12 | modulus not prime (refused; trial division in hardware) | |
| 20 / 21 / 23 | shape: matrix / rank counts / vector lengths | |
| 22 | pivot columns not strictly increasing, or past the end | |
| 24 | certificate entry not reduced (≥ p) | |
| 25 | (X·A)[i][c_j] ≠ [i = j] | i, j |
| 26 | kernel vector not unit on the free columns | t |
| 27 | A·v_t ≠ 0 in row `row` | t, row |
| 30 | hardware budget limit (no evidence) | |
| 31 | malformed frame (no evidence) | |
| 32 | UART overrun in this request, UART build only (no evidence) | |
| 33 | UART receive timeout: request truncated or abandoned (no evidence) | |

## Files

| Path | What |
|---|---|
| `rtl/atpu_modred.v` | exact x mod m, one bit per clock (restoring division, 40 clocks) |
| `rtl/atpu_rank_check.v` | the checker: frame parser, primality test, checks in Rust order |
| `rtl/atpu_uart.v`, `rtl/atpu_uart_top.v` | serial wrapper: PC sends tagged frames, board replies with verdict, tag and CRC; watchdog recovery |
| `rtl/atpu_demo_top.v` | no-PC demo: 4 frames in block RAM, one button press each |
| `boards/icebreaker/` | iCEBreaker pin file and top-level wrappers |
| `tb/` | testbenches (all vectors, serial protocol and recovery, demo button) and `mutants.sh` |
| `vectors/` | produced by `cargo run -p omega_atpu --bin atpu_hdl_vectors` |
| `host/atpu_send.py` | streams frames to the board, checks tag and CRC, compares, writes a receipt |
| `../../tests/omega_atpu/atpu_hdl_vectors_pin.rs` | `cargo test`: committed vectors equal regenerated ones |

The reference vectors come from `src/bin/atpu_hdl_vectors.rs`. It builds certificates with `CpuEngine`, tampers with them in 12 ways plus random corruptions, and asks the Rust checker for each verdict.

The fixtures are:

- the sphere and RP² boundaries at p = 2, 3, 5 and 65521. RP² ∂₂ has rank 9 mod 2 and rank 10 mod 3, which is the Z/2 torsion;
- 48 random matrices from 0×0 to 16×16, a rank-deficient matrix, two over-limit matrices and nine bad moduli;
- extremes: 16×16 matrices full of i32::MIN, i32::MAX and i32::MIN + 1 at p = 2, 3 and 65521 (the largest prime below 2^16), a full-rank 16×16, the edge shapes 1×16, 16×1, 0×16 and 16×0, and a zero 16×16 whose kernel list is padded past 827 words (hardware 30, Rust 21);
- four transport defects: truncated, trailing word, bad magic, and a vector length of 2^32 − 1 in a short frame.

Some tampering leaves a certificate valid. The hardware must then accept it too, and it does.

`frames.hex` and `expected.hex` (1080 frames, 224,428 words, about 2.2 MB) are gitignored and regenerated by `make vectors`. `manifest.json` pins their SHA-256, and `--check` fails on drift.

The board host checks both files against the manifest before opening the serial
port. Empty frames, malformed words, count mismatches and a missing bitstream
file are refused. Receipts hash the bytes loaded before transmission. Supply the
bitstream file you flashed; its hash records that local file, not a firmware
attestation from the board. A reply counts only if its TAG and CRC-32 equal
the request's. After a timeout, or a reply not bound to its request, the run
stops; the board's receive watchdog closes the open request after 100 ms, so a
new run needs no reset. `make test-host` exercises these boundaries with a fake
serial port and makes no physical-board measurement.

## Run it

Use Linux, or WSL2 Ubuntu on Windows:

```bash
sudo apt install iverilog verilator yosys nextpnr-ice40 fpga-icestorm
cd omega_engine/crates_rs/omega_atpu/hdl
make vectors        # Rust writes the reference frames
make check          # cargo pin test, lint, all sims, serial CRCs vs zlib, 13 mutants
make sim-gate       # synthesized netlist on all 1080 frames, about 20 min
make bit-demo bit-uart   # iCEBreaker bitstreams
```

## Serial protocol (UART build)

One request at a time, all fields little-endian:

```text
host -> board   N (u32, frame words)  TAG (u32, host's choice)  N frame words
board -> host   'V'  code (u8)  a (u16)  b (u16)  TAG (u32)  CRC-32 (u32)    14 bytes
```

The CRC is the zlib CRC-32 of every request byte: N, TAG and the frame. `atpu_send.py` credits a reply only if TAG and CRC both equal its own request's, so a verdict cannot be pinned on the wrong frame. CRC-32 stops mix-ups and line errors. **It does not stop a forger**: an unforgeable receipt needs a device key and a MAC, which this design does not have.

Bounded recovery, with no power cycle:

| Fault | Reply | Then |
|---|---|---|
| N = 0 | 0x31 at once | ready |
| N > 827 | 0x30 at once | discards until the line is idle for the timeout |
| request stops early, or mid-word | 0x33 after 100 ms of silence; checker and FIFO reset | ready |
| a word lost to FIFO overflow | 0x32 | ready; overrun is cleared when the next request starts |
| bytes sent before the reply | first reply unchanged; the extra bytes are discarded | ready after an idle gap |
| a frame longer than its own counts claim | core stops at word 828 with 0x30 | ready |

The watchdog is 1,200,000 clocks (100 ms at 12 MHz). The checker's longest compute is under 60,000 clocks, so a slow verdict is never cut off.

## Evidence

Every row below was run in the cloud container on 2026-11-11, as a local receipt (this project uses no hosted CI), with Icarus Verilog 12.0, Verilator 5.020, Yosys 0.33, nextpnr-ice40 (Ubuntu 24.04 packages) and rustc 1.99.0.

| Check | Result | Kind |
|---|---|---|
| `make sim`: 1080 frames with random stream gaps | 1080/1080 verdicts equal to Rust (142 accepts; every core code 01–31 exercised) | **simulated, RTL** |
| `make sim-uart`: 40 frames over the serial pin, then truncated, cut mid-word, oversized, N = 0, overrun and double-send faults, each followed by a normal request | all replies right, with tag and CRC; recovery without reset every time | **simulated, RTL** |
| serial CRCs against Python `zlib.crc32` | 46/46 equal | **simulated, cross-checked** |
| `make sim-demo`: 5 button presses | accept, accept, reject, stop, accept; all match Rust | **simulated, RTL** |
| `make sim-gate`: synthesized iCE40 netlist (Yosys cells, DSP-mapped multiplier) on all 1080 frames | 1080/1080 equal to Rust, same 6,795,362 cycles as RTL; 21 min in Icarus | **simulated, post-synthesis** |
| `make mutants`: 13 one-line bugs (below) | 13/13 killed | **simulated, RTL** |
| `cargo test --test atpu_hdl_vectors_pin` | committed vectors equal regenerated; a one-byte change fails | deterministic |
| Verilator `-Wall` lint, core and UART top | 0 warnings | static |
| iCEBreaker place and route, demo build | 3,476 / 5,280 logic cells (65%), 14 / 30 RAM, 2 / 8 DSP; 18.4 MHz estimated, needs 12 | **tool estimate** |
| iCEBreaker place and route, UART build | 4,167 / 5,280 logic cells (78%), 6 / 30 RAM, 2 / 8 DSP; 18.3 MHz estimated | **tool estimate** |
| All 1080 frames in simulation | 6,795,362 clock cycles, about 0.57 s at 12 MHz | **simulated count** |
| Anything on a real board | **not done** | — |

**Mutation check.** `tb/mutants.sh` makes 13 one-line bugs, one at a time, and requires the testbench to fail on each. A mutant that does not apply as exactly one changed line counts as a failure of the check.

| Mutant | Caught as |
|---|---|
| kernel-row test skipped | frame 11: hw ACCEPT, Rust 27:2:0 |
| pivot-order check skipped | frame 4: hw 25, Rust 22 |
| left-entry range check skipped | frame 7: hw ACCEPT, Rust 24 |
| identity diagonal wrong | frame 0: hw 25:0:1, Rust ACCEPT |
| ACCEPT without `s_last` on the final word | frame 1077: verdict before its last word |
| negative entries left unreduced | frame 16: hw 25:2:0, Rust ACCEPT |
| primality test skipped | frame 960: hw 25, Rust 12 |
| frame-word budget removed | frame 1075: hw 21, envelope 30 |
| receive watchdog removed | truncated request never answered |
| overrun made sticky | the request after the overrun answered 32 |
| N > 827 not refused | answered 33 instead of 30 |
| TAG not echoed | tag 0 in the first reply |
| CRC skips N | CRC differs from the request's |

**Simulation scope.** These runs establish agreement on these 1080 frames and these fault sequences, not on every input. They say nothing about the physical board: power, the clock, or the USB-UART bridge. Those are measured only when `host/atpu_send.py` runs against a flashed board and writes its receipt.

**Pins.** `boards/icebreaker/icebreaker.pcf` was checked pin by pin on 2026-11-11 against the YosysHQ reference file (`icestorm/examples/icebreaker/icebreaker.pcf`). An earlier version had the five break-off LEDs in the wrong order. Board revisions can differ, so compare with your revision's pcf before flashing.

## Bill of materials for the home breadboard

Prices are rough estimates, not checked today. Buying is your call.

| Item | Est. | Notes |
|---|---|---|
| **iCEBreaker** (Lattice iCE40UP5K), 1BitSquared | ~$70–80 | Recommended. Every tool above targets it today. It has a built-in USB programmer and serial port, two LEDs, a button and PMOD headers. |
| Half-size solderless breadboard | ~$5 | |
| Male–female and male–male jumper wires | ~$5 | PMOD header to breadboard |
| 4 LEDs: green, red, yellow, blue | ~$1 | accept, reject, stop, busy |
| 4 × 330 Ω resistors | <$1 | about 4 mA per LED at 3.3 V; blue will be dim |
| 1 tactile push button | <$1 | to GND; internal pull-up enabled in the wrapper |
| USB cable for the board | have one? | |

**Cheaper alternative.** The **Sipeed Tang Nano 9K** (Gowin GW1NR-9, ~$15–25) has an open flow (Yosys `synth_gowin` plus Apicula/nextpnr). It is not tried here and needs its own pin file and top, a small port.

**Too small.** The Lattice **iCEstick** (HX1K, 1,280 cells) cannot hold this design, which needs about 3.5k cells.

### Wiring, PMOD1A on the iCEBreaker

PMOD pins 1–4 and 7–10 are signals, 5 and 11 are GND, 6 and 12 are 3.3 V.

```text
P1A1 (pin 1) ── 330Ω ──►|── GND rail   green  ACCEPT
P1A2 (pin 2) ── 330Ω ──►|── GND rail   red    REJECT
P1A3 (pin 3) ── 330Ω ──►|── GND rail   yellow STOP (budget / malformed)
P1A4 (pin 4) ── 330Ω ──►|── GND rail   blue   busy
P1A7 (pin 7) ── button ──── GND rail   next frame (or use the on-board button)
GND  (pin 5) ────────────── GND rail
```

The LED's long leg (anode) goes toward the resistor and the FPGA pin.

The on-board green LED means "hardware verdict equals the Rust verdict". The on-board red LED means it does not.

**The demo, press by press:**

1. RP² mod 3 → ACCEPT, rank 10.
2. RP² mod 2 → ACCEPT, rank 9. The drop is the Z/2 torsion.
3. The same mod-2 certificate with one kernel entry bumped → REJECT.
4. A prime above 2^16 → STOP. The hardware says it cannot decide, instead of guessing.

## Free and online options, before buying anything

- **This flow, locally:** WSL2 Ubuntu with the apt line above. Everything in the Evidence table except the board rows runs there.
- **EDA Playground** (edaplayground.com, free account). Paste `rtl/atpu_modred.v`, `rtl/atpu_rank_check.v`, `tb/tb_rank_check.v`, `vectors/counts.vh`, `vectors/demo_frames.hex` and `vectors/demo_expected.hex`. Run Icarus with `-DDEMO_VECTORS`. These are the 4 demo frames, small enough for a browser.
- **DigitalJS Online** (Yosys in the browser). Shows `atpu_modred.v` as a circuit you can step.

No free remote real-FPGA service is vouched for here. A physical board is the only way to turn the simulated rows into measured ones.

## Next steps, smallest first

1. If you buy a board: run `make prog-demo`, press the button, then run `make prog-uart` and `python host/atpu_send.py --port COMx --receipt run.json`. That turns 1080 simulated verdicts into measured ones.
2. Port to the Tang Nano 9K, the ~$20 path.
3. Add a GF(2) persistence checker: R = D·V, V unitriangular, distinct lows. This is XOR only and smaller than the mod-p unit.
4. Stream columns instead of holding A in block RAM, so the 16 × 16 limit becomes a RAM-size limit.
5. Prove the acceptance invariant above with SymbiYosys, instead of sampling it.
6. A device key and MAC on each reply, so a board receipt is unforgeable and not only bound to its request.
7. An HDL lane in `scripts/pr_fast_gate.py` that runs `make check`, if you want it in the fast gate.
