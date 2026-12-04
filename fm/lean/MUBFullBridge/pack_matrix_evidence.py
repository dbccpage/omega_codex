"""Pack one independently regenerated cell into the MUBW1 sparse integer format."""

import argparse
import json
from pathlib import Path


# H20, T and Q have unique deterministic formulas in W,V and are omitted.
SHAPES = {"W": (12, 8), "PA": (12, 4), "V": (28, 12), "PH": (28, 16),
          "L": (12, 70), "A0": (4, 12)}


def natural(value):
    if type(value) is not int or not 0 <= value < 2 ** 128:
        raise ValueError(f"invalid unsigned integer {value!r}")
    out = bytearray()
    while value >= 128:
        out.append(128 + value % 128)
        value //= 128
    out.append(value)
    return out


def signed(value):
    if type(value) is not int or not -(2 ** 127) <= value < 2 ** 127:
        raise ValueError(f"invalid fixed-point component {value!r}")
    return natural(2 * value if value >= 0 else -2 * value - 1)


def pack(row):
    out = bytearray(b"MUBW1")
    for key in ("arc", "row", "lo", "hi"):
        out.extend(natural(row[key]))
    selected = row["selected"]
    if len(selected) != 16 or len(set(selected)) != 16 or any(i >= 20 for i in selected):
        raise ValueError("invalid selected measurement rows")
    for value in selected:
        out.extend(natural(value))
    for name, (height, width) in SHAPES.items():
        values = row[name]
        if len(values) != height * width:
            raise ValueError(f"{name} has incorrect length")
        entries = []
        for i, (re, im) in enumerate(values):
            r, s = signed(re), signed(im)
            if re != 0 or im != 0:
                entries.append((i, r, s))
        out.extend(natural(len(entries)))
        cursor = 0
        for index, re, im in entries:
            out.extend(natural(index - cursor))
            out.extend(re)
            out.extend(im)
            cursor = index + 1
    for field in ("deltaA","roundA","pA","rhoAP","rhoAW","pH","rhoHP","rhoHV"):
        out.extend(natural(row[field]))
    if len(row["weights"]) != 16 or any(x <= 0 for x in row["weights"]):
        raise ValueError("invalid second-stage weights")
    for x in row["weights"]:
        out.extend(natural(x))
    return bytes(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path, help="one row from the Rust exporter")
    parser.add_argument("packed", type=Path)
    parser.add_argument("--check", action="store_true", help="compare with an existing file")
    args = parser.parse_args()
    body = pack(json.loads(args.record.read_bytes()))
    if args.check:
        if args.packed.read_bytes() != body:
            raise SystemExit("matrix evidence differs from the Rust export")
    else:
        args.packed.write_bytes(body)
    print(f"{len(body):,} packed bytes")


if __name__ == "__main__":
    main()
