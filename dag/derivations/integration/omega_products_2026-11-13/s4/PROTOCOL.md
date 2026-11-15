# C5 S4 wire protocol v1

USB CDC is a byte stream. Every frame is exactly 128 bytes, little-endian;
USB packets need not align with frames. The host sets CDC line coding to
115200, but this is not a UART bandwidth measurement.

| Offset / bytes | Field |
|---|---|
| 0 / 4 | ASCII `C5S4` |
| 4 / 1 | Version 1 |
| 5 / 1 | Command; response is command OR 0x80 |
| 6 / 1 | Payload length, 0–64 |
| 7 / 1 | Reserved, zero |
| 8 / 16 | Fresh host session token |
| 24 / 4 | Sequence number |
| 28 / 32 | SHA-256 request context |
| 60 / 64 | Payload, zero padded after declared length |
| 124 / 4 | CRC-32/ISO-HDLC of bytes 0–123 |

CRC uses reflected polynomial 0xEDB88320, initial/final XOR 0xffffffff.
Unknown magic/version, invalid padding, length or checksum is refused.
A partial frame expires 2 seconds after its first byte, regardless of drips.

## Commands

| Code | Command / request payload | Successful response payload |
|---:|---|---|
| 1 | HELLO; empty, all header context/session/sequence zero | status, 32-byte source/build fingerprint, u32 wiring revision |
| 2 | ARM_BENCH; outer u8, offers mask u8 | status |
| 3 | ARM_MANUAL; outer u8, offers mask u8 | status |
| 4 | BENCH; edge word u8 (0–31), label word u8 (0–15) | status, output u8, sample count u8, elapsed µs u64, echoed edge/label bytes |
| 5 | OBSERVE; instrument u8, request ID u64 | status, selected Boolean u8, sample count u8, elapsed µs u64, echoed request ID u64 |
| 6 | CLOSE; empty | status |

Every response echoes command, session, sequence and context. Exact successful
lengths are 37, 1, 1, 13, 19 and 1 bytes respectively. Failure replies contain
one status byte: 1 state, 2 context, 3 sequence, 4 shape, 5 mode, 6 unoffered
instrument, 7 instability, 8 I/O. Zero is success. Malformed undecodable
frames need not receive a reply; host timeout is an explicit failure.

HELLO is allowed only while idle. The host Client requires a successful HELLO
matching the expected fingerprint and wiring revision before either ARM; a
skipped/failed identity check cannot issue a command or accepted reading.
This is a host invariant, not device authentication: the raw firmware state
machine still trusts its caller and does not attest the host. ARM requires sequence 1 and nonzero session
and context. After ARM, sequence starts at 2 and must increase exactly once.
There is one armed session; mode cannot change while armed. CLOSE or any
firmware command error releases all drive pins and invalidates that session. A firmware reset,
USB deconfiguration, DTR drop, two seconds of inactivity, or partial-frame
expiry also releases pins. The host uses one absolute two-second deadline per
exchange, records partial received bytes and invalidates its live ledger on
failure. It never automatically retries.
Local host refusal does not itself send a release command; if already armed,
the device's DTR/inactivity/reset path releases outputs.

## Sampling and modes

Drive positions 0–8 are GP2–GP10: h01,h13,h32,h20,h03,u0,u1,u2,u3.
Output bits 0–7 are GP11–GP18: r01,r13,r32,r20,r03,sL,sR,sO.
In bench mode all nine drivers are enabled. Manual mode holds labels at zero
and disables the GP6 driver; the physical J1 isolation is also required.

After setting inputs, wait 1000 µs, sample, wait 100 µs, sample, wait 100 µs,
sample. Bench requires agreement of all eight bits. Manual requires agreement
of the selected bit only: instruments 0/1/2/3 select chord/left/right/outer
(bits 4/5/6/7). Other bits are masked before comparison and are not returned.
This does not prevent physical or privileged firmware access to those pins.

A manual session permits exactly one OBSERVE attempt. The attempt is consumed
before I/O. Successful replies report three GPIO samples and the MCU sampling
interval (at least 1200 µs); host exchange time is separate. An error can
occur after sampling starts. Error replies do not report sample count or
intermediate values; timeout and failed-attempt sample counts are **unknown**,
never treated as zero or as an uncharged fresh opportunity. Preserve the
failure and start a new explicitly recorded physical trial.

## Evidence binding

Manual context is SHA-256 of the canonical JSON tuple containing the context
domain tag, public BoardSnapshot, exact offers/prices, AutoP contract/source/
input hashes, entry/request ID/fuel, actual S1 ReadRequest, expected firmware
fingerprint and wiring revision. The host arms only after S1 preparation and
budget preflight select a permitted observation. A random 16-byte session
is fresh for each client. Freshness is not authentication.

Only a reading actually issued through that live capability can verify its
AutoP receipt. Serialization/reparse is tested before live verification.
Closing or invalidating the client ends that authority. Saved transcripts
can be replayed only as integrity/binding records, not as live readings.

Bench context includes wiring revision, netlist digest and the fixed
canonical-plus-LCG-shuffle corpus description. The report records every
commanded input, expected output, sampled result, elapsed time and raw frames.
Synthetic tests carry a synthetic origin label.

No cryptographic device authentication, latch, electrical self-test, transport
attestation or hostile-host isolation is claimed. Honest but incorrectly wired
stable readings may still pass manual logical checks; bench ground truth and
the later physical diagnostics address a different obligation.
