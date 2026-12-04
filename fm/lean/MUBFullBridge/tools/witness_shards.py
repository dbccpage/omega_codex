"""Materialize or read indexed MUBW1 witnesses from the pinned compact cover.

A shard contains one Zstandard frame. Its uncompressed format is "MUBWS1",
a little-endian uint32 count, count+1 little-endian uint32 byte offsets from
the start of the payload, and that many separate MUBW1 records in deposit order.
The deposited transport uses Zstandard CLI 1.5.7 at level 9 with one thread.
Both compressed and raw checksums are recorded. A full run checks each witness
in Rust before writing it and publishes the manifest after checking the row
sequence and endpoints of all eight arcs.

Run these commands from the package directory.
    python3 tools/export_witnesses.py /tmp/mub-witness-export
    python3 tools/witness_shards.py generate /tmp/mub-witness-export /tmp/mub-corpus
    python3 tools/witness_shards.py verify /tmp/mub-corpus
    python3 tools/witness_shards.py extract /tmp/mub-corpus 0 0 /tmp/cell.mubw
"""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

PACKAGE = Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(PACKAGE))
from pack_matrix_evidence import pack

DEPOSIT_SHA = "db548f56be67ffd6f3a056a890d1b49293d6d1cb3cd10ac53b8420cdde716ca7"
SOURCE = "177c6ee5b2a08698a94d2f17d5f92861bf8efade"
COUNTS = (5045, 5331, 5233, 4861, 5395, 4843, 5130, 5084)
SIZE = 64
MAGIC = b"MUBWS1"


def publish(path, body):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        if path.read_bytes() != body:
            raise ValueError(f"existing file differs: {path}")
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        f.write(body)
        tmp = Path(f.name)
    try:
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def write_shard(directory, arc, first, records):
    offsets = [0]
    for record in records:
        offsets.append(offsets[-1] + len(record))
    raw = (MAGIC + struct.pack(f"<{2+len(records)}I", len(records), *offsets)
           + b"".join(records))
    frame = subprocess.run(["zstd", "-q", "-9", "-T1", "-c"], input=raw,
                           stdout=subprocess.PIPE, check=True).stdout
    name = f"arc-{arc:02d}/{first:06d}.mubws.zst"
    publish(directory / name, frame)
    return {"file": name, "arc": arc, "first": first, "count": len(records),
            "bytes": len(frame), "sha256": sha256(frame).hexdigest(),
            "raw_bytes": len(raw), "raw_sha256": sha256(raw).hexdigest()}


def generate(args):
    deposit = PACKAGE / "certs/v_eq_iu_compact_cover.json"
    if sha256(deposit.read_bytes()).hexdigest() != DEPOSIT_SHA:
        raise ValueError("deposit SHA-256 differs")
    directory = args.directory
    manifest = {"schema": "MUBWS1", "record_schema": "MUBW1", "cells_per_shard": SIZE,
                "source_revision": SOURCE, "deposit_sha256": DEPOSIT_SHA,
                "arc_counts": list(COUNTS), "shards": []}
    count = 0
    with subprocess.Popen([str(args.exporter.resolve()), str(deposit), "all", "0", "all", "derived"],
                          stdout=subprocess.PIPE) as proc:
        try:
            for arc, rows in enumerate(COUNTS):
                last_hi = 0
                for first in range(0, rows, SIZE):
                    records = []
                    for index in range(first, min(first + SIZE, rows)):
                        line = proc.stdout.readline()
                        if not line:
                            raise ValueError(f"exporter ended before arc {arc} cell {index}")
                        row = json.loads(line)
                        if ((row["arc"], row["row"], row["lo"]) != (arc, index, last_hi)
                                or not last_hi < row["hi"] <= 32768):
                            raise ValueError(f"wrong index or endpoints at arc {arc} cell {index}")
                        last_hi = row["hi"]
                        records.append(pack(row))
                    entry = write_shard(directory, arc, first, records)
                    count += len(records)
                    manifest["shards"].append(entry)
                    print(f"{count}/{sum(COUNTS)} {entry['file']} {entry['bytes']}", flush=True)
                if last_hi != 32768:
                    raise ValueError(f"incomplete arc {arc}: {last_hi}")
            if proc.stdout.read(1) or proc.wait() != 0:
                raise ValueError("unexpected exporter termination")
        finally:
            if proc.poll() is None:
                proc.terminate()
    publish(directory / "manifest.json", (json.dumps(manifest, indent=2) + "\n").encode())


def read_manifest(directory):
    manifest = json.loads((directory / "manifest.json").read_bytes())
    if (manifest["schema"], manifest["record_schema"], manifest["deposit_sha256"],
        manifest["source_revision"], manifest["arc_counts"], manifest["cells_per_shard"]) != (
            "MUBWS1", "MUBW1", DEPOSIT_SHA, SOURCE, list(COUNTS), SIZE):
        raise ValueError("manifest identifies another cover")
    expected = [(a, i) for a, count in enumerate(COUNTS) for i in range(0, count, SIZE)]
    if [(s["arc"], s["first"]) for s in manifest["shards"]] != expected:
        raise ValueError("missing, duplicate, or out-of-order shards in manifest")
    return manifest


def record_key(record):
    if bytes(record[:5]) != b"MUBW1":
        raise ValueError("bad record magic")
    pos = 5
    key = []
    for _ in range(4):
        number = 0
        for shift in range(0, 128, 7):
            if pos >= len(record):
                raise ValueError("truncated record key")
            byte = record[pos]
            pos += 1
            number |= (byte & 127) << shift
            if byte < 128:
                if (shift and byte == 0) or number.bit_length() > 128:
                    raise ValueError("noncanonical record key")
                break
        else:
            raise ValueError("record key too long")
        key.append(number)
    return tuple(key)


def deposit_endpoints():
    deposit = PACKAGE / "certs/v_eq_iu_compact_cover.json"
    if sha256(deposit.read_bytes()).hexdigest() != DEPOSIT_SHA:
        raise ValueError("deposit SHA-256 differs")
    # The pinned deposit writes exactly one complete scalar record per line.
    with deposit.open("rb") as source:
        for line in source:
            data = line.strip()
            if data.startswith(b'{"t_lo_num":'):
                row = json.loads(data.removesuffix(b","))
                endpoints = []
                for side in ("t_lo", "t_hi"):
                    n = int(row[side + "_num"])
                    d = int(row[side + "_den"])
                    q, r = divmod(16384 * (n + d), d)
                    if r:
                        raise ValueError("off-grid deposit endpoint")
                    endpoints.append(q)
                yield tuple(endpoints)


def read_shard(directory, entry):
    arc, first = entry["arc"], entry["first"]
    name = f"arc-{arc:02d}/{first:06d}.mubws.zst"
    if entry["file"] != name or entry["count"] != min(SIZE, COUNTS[arc] - first):
        raise ValueError("bad shard index")
    frame = (directory / name).read_bytes()
    if len(frame) != entry["bytes"] or sha256(frame).hexdigest() != entry["sha256"]:
        raise ValueError(f"shard differs: {name}")
    raw = subprocess.run(["zstd", "-q", "-d", "-c"], input=frame,
                         stdout=subprocess.PIPE, check=True).stdout
    if len(raw) != entry["raw_bytes"] or sha256(raw).hexdigest() != entry["raw_sha256"]:
        raise ValueError(f"decompressed shard differs: {name}")
    if raw[:len(MAGIC)] != MAGIC or struct.unpack_from("<I", raw, len(MAGIC))[0] != entry["count"]:
        raise ValueError("bad shard header")
    offsets = struct.unpack_from(f"<{entry['count']+1}I", raw, len(MAGIC)+4)
    payload = memoryview(raw)[len(MAGIC) + 4*(2 + entry["count"]):]
    if offsets[0] != 0 or offsets[-1] != len(payload) or any(a >= b for a,b in zip(offsets,offsets[1:])):
        raise ValueError("bad shard offsets")
    keys = []
    for i, (lo, hi) in enumerate(zip(offsets, offsets[1:])):
        a, r, left, right = record_key(payload[lo:hi])
        if (a, r) != (arc, first + i) or not 0 <= left < right <= 32768:
            raise ValueError(f"bad record key in {name} at slot {i}")
        if keys and left != keys[-1][1]:
            raise ValueError("gap or overlap between records")
        keys.append((left, right))
    if first == 0 and keys[0][0] != 0:
        raise ValueError("wrong first endpoint")
    if first + len(keys) == COUNTS[arc] and keys[-1][1] != 32768:
        raise ValueError("wrong last endpoint")
    return raw, offsets, payload, keys


def read(args):
    manifest = read_manifest(args.directory)
    if args.command == "verify":
        endpoints = deposit_endpoints()
        for entry in manifest["shards"]:
            _, _, _, keys = read_shard(args.directory, entry)
            for bounds in keys:
                if next(endpoints, None) != bounds:
                    raise ValueError(f"record endpoints differ from the deposit: {entry['file']}")
        if next(endpoints, None) is not None:
            raise ValueError("deposit has more cells than the manifest")
        print(f"Verified {len(manifest['shards'])} shards for {sum(COUNTS)} indexed witnesses.")
        return
    if not (0 <= args.arc < len(COUNTS) and 0 <= args.row < COUNTS[args.arc]):
        raise ValueError("arc or row out of range")
    first = args.row // SIZE * SIZE
    entry, = [s for s in manifest["shards"] if (s["arc"], s["first"]) == (args.arc, first)]
    raw, offsets, payload, _ = read_shard(args.directory, entry)
    if args.command == "unpack":
        publish(args.output, raw)
    else:
        i = args.row - first
        publish(args.output, bytes(payload[offsets[i]:offsets[i+1]]))


def reproduce(args):
    """Recompute one named shard using only the manifest, Rust and the scalar deposit."""
    manifest = read_manifest(args.directory)
    if not (0 <= args.arc < len(COUNTS) and 0 <= args.row < COUNTS[args.arc]):
        raise ValueError("arc or row out of range")
    first = args.row // SIZE * SIZE
    expected, = [s for s in manifest["shards"] if (s["arc"], s["first"]) == (args.arc, first)]
    n = min(SIZE, COUNTS[args.arc] - first)
    run = subprocess.run([str(args.exporter.resolve()), str(PACKAGE / "certs/v_eq_iu_compact_cover.json"),
                          str(args.arc), str(first), str(n), "derived"], check=True, stdout=subprocess.PIPE)
    lines = run.stdout.splitlines()
    if len(lines) != n:
        raise ValueError("incomplete Rust replay")
    records = []
    for index, line in enumerate(lines, first):
        row = json.loads(line)
        if (row["arc"], row["row"]) != (args.arc, index):
            raise ValueError("Rust row key differs")
        records.append(pack(row))
    with tempfile.TemporaryDirectory() as tmp:
        target = Path(tmp)
        actual = write_shard(target, args.arc, first, records)
        if actual["raw_sha256"] != expected["raw_sha256"]:
            raise ValueError("packed matrix evidence differs from manifest")
        if actual != expected:
            raise ValueError("compressed evidence differs; reproduce with the recorded Zstandard version")
        read_shard(target, actual)
        publish(args.output / actual["file"], (target / actual["file"]).read_bytes())
    print(f"Regenerated {expected['file']} from independent Rust witnesses.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    writer = commands.add_parser("generate", help="generate or compare every shard")
    writer.add_argument("exporter", type=Path)
    writer.add_argument("directory", type=Path)
    commands.add_parser("verify", help="verify all indexed frames").add_argument("directory", type=Path)
    for name, help_text in (("extract", "extract one addressed MUBW1 record"),
                            ("unpack", "unpack the MUBWS1 shard containing the addressed record")):
        reader = commands.add_parser(name, help=help_text)
        reader.add_argument("directory", type=Path)
        reader.add_argument("arc", type=int)
        reader.add_argument("row", type=int)
        reader.add_argument("output", type=Path)
    replay = commands.add_parser("reproduce", help="regenerate a single shard from the index and pinned Rust")
    replay.add_argument("directory", type=Path, help="directory containing manifest.json")
    replay.add_argument("exporter", type=Path)
    replay.add_argument("arc", type=int)
    replay.add_argument("row", type=int)
    replay.add_argument("output", type=Path, help="root directory for the verified compressed frame")
    args = parser.parse_args()
    if args.command == "generate":
        generate(args)
    elif args.command == "reproduce":
        reproduce(args)
    else:
        read(args)


if __name__ == "__main__":
    main()
