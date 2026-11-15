# Physical S4 testing plan

This is the next experiment plan, not a measurement report. No parts have been
ordered and no device has been flashed. The target is one **non-wireless Pico 2
with fitted headers**, four **SN74HC86N DIP-14** chips in the circuit, two spare
chips, and the existing laptop. The total delivered equipment cap is **$300**.

## Buy and prepare first

Buy the first five rows of [PARTS.md](PARTS.md): controller/data cable $15,
six XOR chips $12, two full breadboards and wire $22, passives/switch/J1 $12,
and the Olimex 9205 meter with probes and 9 V battery $22. Total allowance:
**$83 before fees**. Use the $60 contingency for shipping, tax and replacements.
The later analyser/soldering/USB-meter allowance is $77; the complete planned
total remains $220. The parts list links inspected supplier listings.

Print or keep open the [schematic](../atpu_c5_schematic.svg),
[pin-level table](../HARDWARE.md), and [assembly guide](ASSEMBLY.md). Label the
boards, chips and rails. Make a fresh run folder and a worksheet with date,
part markings, firmware hash, board/wiring revision, photographs, rail/output
voltages and pass/fail notes. Keep failed records.

## First bench session: rail and one gate

Estimated human time: 45–90 minutes, excluding delivery and unfamiliar-tool
setup. This is a planning allowance, not a performed duration.

1. **USB unplugged:** inspect part markings and notch orientation. Learn the
   breadboard's connected row groups and split rails using the meter's
   continuity mode. Put the black lead in COM and red in V/ohms, not a current
   jack. Confirm the meter beeps with probes touching. Disconnect power before
   continuity checks or wire changes.
2. **Pico only, no ICs/GPIO wiring:** connect physical pin 36 (3V3 OUT) to the
   positive rail and pin 38 (GND) to ground. Check for a rail short, then power
   via USB. Select DC volts and measure the rails. Target approximately 3.3 V;
   use 3.1–3.5 V as an initial diagnostic window, not a device certification.
   Record the value and unplug. If outside it, investigate before fitting ICs.
   The logic rail never connects to VBUS/5 V.
3. **One XOR IC:** fit U1 across the centre gap. Pin 14 goes to 3V3 and pin 7
   to GND; put 100 nF close across those pins and 10 microfarads across the
   rails with correct polarity. Ground unused inputs 4,5,9,10,12,13; leave
   unused outputs 6,8,11 unconnected. Pins 1 and 2 are the first gate's inputs;
   pin 3 is its output. GPIO remains disconnected.
4. With USB unplugged between wiring changes, set inputs 1/2 to 00,01,10,11
   using GND/3V3 jumpers, power and measure pin 3 each time. Expect
   **low, high, high, low**. Record actual voltages. Near-rail readings
   (initial diagnostic targets below 0.3 V or above 3.0 V on a measured 3.3 V
   rail) support proceeding; intermediate values require investigation.
5. Stop the first session with that table and clear photographs of the wiring.
   Successful one-gate measurements are the checkpoint before full assembly.

The [Pico pinout](https://pip-assets.raspberrypi.com/categories/1005-raspberry-pi-pico-2/documents/RP-008301-DS-1-Pico-2-Pinout.pdf)
and [TI datasheet](https://www.ti.com/lit/ds/symlink/sn74hc86.pdf) define the
electrical pinning. GPIO labels and physical header numbers are different.

## Full circuit, firmware, acceptance

Allow roughly 4–8 further human hours for careful assembly, recording and
diagnostics; debugging can require revising that estimate. Automated sweeps
and evidence checks are run by the host. No new language/compiler work is
required for this physical slice.

| Stage | Action | Required result before proceeding |
|---|---|---|
| Full network | Follow ASSEMBLY.md: 15 active gates across U1–U4, four decouplers, nine 10 kohm pulldowns, eight sampled outputs, one J1 shunt | Pin-by-pin continuity and photographs agree with the preserved netlist; unused U4 inputs grounded |
| Firmware | Verify the review bundle's UF2 SHA-256 against its manifest, then use BOOTSEL drag-and-drop and identify the COM port | Corrected image and matching identity file retained together; USB enumeration recorded |
| Bench | Power off to put J1 at 1–2; run the documented bench command | All 1,024 trials complete with no mismatch/instability; each 512-trial sweep has 16 zero-residual and 128 flat-face inputs |
| Manual | Power off to move J1 to 2–3; run 20 recorded trials, ten at each hidden switch value in mixed order | Public input stays fixed except independent trial/version IDs; one charged left-face read and one permitted edit plan each; switch 0 gives mask 4, switch 1 gives mask 1 |
| Fault diagnostics | Record controlled reset/unplug and a disconnected-input experiment after the passing baseline | Failures remain failures, raw logs retained, no automatic retry or fabricated sample count; a stable false input is explicitly possible |
| Optional soldering | Move to perfboard only after breadboard acceptance | Repeat the complete bench/manual checks and photographs on the new wiring revision |

Use only [firmware/review/atpu-c5.uf2](firmware/review/atpu-c5.uf2) and its
[identity/manifest](firmware/review/manifest.json). The original image remains
as history but has the reviewed startup output-enable defect. The corrected
image SHA-256 is
`52cc4da60d3cdf34469f97ef58c5581184fb5af4838685fde977338c88c3ac68`.
The CLI automatically performs HELLO before arming; an identity mismatch must
stop the experiment. Do not change expected identity merely to suppress it.

The manual switch value goes in the operator worksheet, never in solver input
or a request ID derived from that value. Keep it fixed until the run closes.
The software proposes a repair; it does not actuate one. Preserve the full
transcript and serialized receipt for every trial, including failures.

A meter cannot establish the absence of short startup glitches. Add the
3.3 V-compatible logic analyser for GPIO startup/idle/timeout diagnostics;
keep GP6 physically isolated with J1 during manual tests. Record capture
bandwidth and probe loading. Neither those captures nor three stable samples
prove all analog timing or energy behavior.

Physical acceptance remains open until actual observations support these
checks. The intended result is a tested finite circuit and observation path;
no GPU throughput, energy advantage, new physics or later swarm slice follows
from these acceptance counts.
