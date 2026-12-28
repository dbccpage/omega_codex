"""Stream the Rust reference frames to the iCEBreaker UART build and compare.

Usage:
    python host/atpu_send.py --port COM5 [--baud 115200] [--limit N]
        [--bitstream build/icebreaker_uart.bin] [--receipt run.json]
    python host/atpu_send.py --check-sim-log build/uart_crc.log

Needs pyserial (pip install pyserial). Reads vectors/frames.hex and
vectors/expected.hex (make vectors). Exit status: 0 only if every frame got a
reply equal to the Rust verdict; 1 on any mismatch or timeout; 2 on bad input.

Request: N, TAG, N frame words (little-endian u32). Reply, 14 bytes: 'V',
code, a (u16), b (u16), TAG (u32), CRC-32 of the request bytes (u32). A reply
counts only if its TAG and CRC equal the request's, so it cannot be credited
to the wrong frame. CRC-32 detects mix-ups and line errors. Default serial runs
record the board replies and host timings. Caller-supplied transports record
their replies, requested connection settings and input bitstream hash in a
separate receipt. The protocol supplies no device signature.

--check-sim-log compares the reply CRCs that the serial simulation
(tb/tb_uart_top.v) received with zlib.crc32 of the same requests.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import struct
import sys
import time
import zlib
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
VEC = HERE / "vectors"


def load_frames(text: str) -> list[list[int]]:
    frames: list[list[int]] = []
    cur: list[int] = []
    for line in text.split():
        if not re.fullmatch(r"[01][0-9a-fA-F]{8}", line):
            raise ValueError("frames.hex requires 33-bit words with an explicit last bit")
        v = int(line, 16)
        cur.append(v & 0xFFFF_FFFF)
        if v >> 32 & 1:
            frames.append(cur)
            cur = []
    if cur:
        raise ValueError("frames.hex ends inside a frame")
    if not frames:
        raise ValueError("frames.hex contains no frames")
    return frames


def load_vectors(directory: Path) -> tuple[list[list[int]], list[str], dict[str, str]]:
    """Bind the exact bytes sent and compared to the generated Rust manifest."""
    manifest = json.loads((directory / "manifest.json").read_text(encoding="utf-8"))
    if manifest.get("schema") != "omega_atpu.hdl_vectors.v1":
        raise ValueError("unsupported vector manifest schema")
    files = {name: (directory / name).read_bytes() for name in ("frames.hex", "expected.hex")}
    hashes = {name: hashlib.sha256(data).hexdigest() for name, data in files.items()}
    for name, digest in hashes.items():
        if manifest["sha256"][name] != digest:
            raise ValueError(f"{name} does not match the Rust vector manifest")
    frames = load_frames(files["frames.hex"].decode("ascii"))
    expected = files["expected.hex"].decode("ascii").split()
    if any(not re.fullmatch(r"[0-9a-f]{10}", word) for word in expected):
        raise ValueError("expected.hex requires 40-bit hexadecimal verdicts")
    if len(expected) != len(frames) or manifest["frames"] != len(frames):
        raise ValueError("vector files and manifest disagree on the frame count")
    if manifest["words"] != sum(map(len, frames)):
        raise ValueError("frames.hex and manifest disagree on the word count")
    return frames, expected, hashes


def request_bytes(frame: list[int], tag: int) -> bytes:
    return struct.pack("<II", len(frame), tag) + struct.pack(f"<{len(frame)}I", *frame)


def parse_reply(reply: bytes, payload: bytes, tag: int) -> tuple[int, int, int] | None:
    """(code, a, b) if the reply is well formed and bound to this request."""
    if len(reply) != 14 or reply[0] != 0x56:
        return None
    code, va, vb, rtag, rcrc = struct.unpack("<BHHII", reply[1:])
    if rtag != tag or rcrc != zlib.crc32(payload):
        return None
    return code, va, vb


def check_sim_log(log: Path) -> int:
    """Compare the reply CRCs from tb_uart_top.v with zlib.crc32."""
    try:
        frames, _, _ = load_vectors(VEC)
        rows = [ln.split() for ln in log.read_text(encoding="ascii").splitlines() if ln.strip()]
        checked = [(int(f), int(t), int(c, 16)) for f, t, c in rows]
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        print(f"invalid simulation log input: {error}", file=sys.stderr)
        return 2
    bad = 0
    for f, t, c in checked:
        want = zlib.crc32(request_bytes(frames[f], t))
        if want != c:
            bad += 1
            print(f"frame {f} tag {t}: simulated CRC {c:08x}, zlib {want:08x}")
    print(f"sim CRCs checked={len(checked)} mismatches={bad}")
    return 0 if checked and bad == 0 else 1


def main(argv: list[str] | None = None, *, open_serial=None) -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--port", default="")
    ap.add_argument("--check-sim-log", default="")
    # Default: from the clock, so a stale reply from an earlier run cannot match.
    ap.add_argument("--tag-base", type=int, default=-1)
    ap.add_argument("--baud", type=int, default=115200)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--timeout-ms", type=int, default=5000)
    ap.add_argument("--bitstream", default=str(HERE / "build" / "icebreaker_uart.bin"))
    ap.add_argument("--receipt", default="")
    a = ap.parse_args(argv)
    if a.check_sim_log:
        return check_sim_log(Path(a.check_sim_log))
    if not a.port:
        ap.error("--port is required")

    if a.limit < 0 or a.baud <= 0 or a.timeout_ms <= 0 or a.tag_base > 0xFFFF_FFFF:
        ap.error(
            "limit must be nonnegative; baud and timeout-ms must be positive; "
            "tag-base must fit in 32 bits"
        )
    try:
        frames, expected, hashes = load_vectors(VEC)
        bitstream_sha = hashlib.sha256(Path(a.bitstream).read_bytes()).hexdigest()
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as error:
        print(f"invalid run input: {error}", file=sys.stderr)
        return 2
    if open_serial is None:
        from serial import Serial

        open_serial = Serial
        provenance = {
            "schema": "omega_atpu.hdl_board_run.v2",
            "kind": "measured_on_board",
            "port": a.port,
            "baud": a.baud,
            "bitstream_sha256": bitstream_sha,
        }
        reply_source = "board"
        summary_prefix = ""
    else:
        provenance = {
            "schema": "omega_atpu.hdl_injected_transport_run.v1",
            "kind": "injected_transport",
            "requested_port": a.port,
            "requested_baud": a.baud,
            "input_bitstream_sha256": bitstream_sha,
        }
        reply_source = "injected transport"
        summary_prefix = "kind=injected_transport "

    n = len(frames) if a.limit == 0 else min(a.limit, len(frames))
    tag0 = a.tag_base if a.tag_base >= 0 else (time.time_ns() // 1_000_000) & 0xFFFF_0000

    mismatches, timeouts, rows = 0, 0, []
    with open_serial(a.port, a.baud, timeout=a.timeout_ms / 1000) as port:
        port.reset_input_buffer()
        for i in range(n):
            tag = (tag0 + i) & 0xFFFF_FFFF
            payload = request_bytes(frames[i], tag)
            t0 = time.perf_counter_ns()
            port.write(payload)
            reply = port.read(14)
            elapsed = time.perf_counter_ns() - t0
            verdict = parse_reply(reply, payload, tag)
            if verdict is None:
                timeouts += 1
                rows.append(
                    {"frame": i, "tag": tag, "reply": reply.hex(), "ok": False, "ns": elapsed}
                )
                print(f"frame {i}: no valid reply bound to this request ({reply.hex()})")
                # Stop the run. The board's receive watchdog closes the
                # request after 100 ms, so a new run needs no reset.
                break
            code, va, vb = verdict
            got = f"{code:02x}{va:04x}{vb:04x}"
            ok = got == expected[i]
            mismatches += 0 if ok else 1
            rows.append(
                {"frame": i, "tag": tag, "got": got, "want": expected[i], "ok": ok, "ns": elapsed}
            )
            if not ok:
                print(f"frame {i}: {reply_source} {got} rust {expected[i]}")

    receipt = {
        **provenance,
        "frames_sent": len(rows),
        "mismatches": mismatches,
        "timeouts": timeouts,
        "reply_binding": "tag and crc32 of the request; not a device signature",
        "frames_hex_sha256": hashes["frames.hex"],
        "expected_hex_sha256": hashes["expected.hex"],
        "host_wall_ns_total": sum(r["ns"] for r in rows),
        "unix_ns_end": time.time_ns(),
        "rows": rows,
    }
    if a.receipt:
        Path(a.receipt).write_text(
            json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8"
        )
    print(f"{summary_prefix}frames={len(rows)} mismatches={mismatches} timeouts={timeouts}")
    return 0 if mismatches == 0 and timeouts == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
