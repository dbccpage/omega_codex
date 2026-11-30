"""Build the standalone review archive from a small, explicit file inventory."""

import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent.parent
REPO = HERE.parents[2]
CRATE = REPO / "code/rust/sciences/physics/relativity/null_cone_replay"
PREFIX = "null-cone-replay-0.2.3/"


def files():
    names = (
        "Cargo.toml",
        "Cargo.lock",
        "README.md",
        "LICENSE",
        "fixtures/gram_example.json",
        "lean/lean-toolchain",
        "lean/8_proofs.lean",
        "tests/replay.rs",
        "NATIVE_CALCULATIONS.md",
        "fixtures/native_cone.json",
        "verification/native-results.json",
        "src/main.rs",
        "src/analytic.rs",
        "src/geometry.rs",
        "src/finite.rs",
        "src/gram.rs",
        "src/source.rs",
        "verification/compare.py",
        "verification/mutations.py",
        "verification/mutation-results.txt",
        "verification/requirements.txt",
        "verification/reference_hashes.json",
        "verification/rust-results.json",
        "verification/lean-axioms.txt",
    )
    # Ship every Rust source and test, including both runnable examples.
    names = sorted(set(names).union(
        path.relative_to(CRATE).as_posix() for tree in ("src", "examples", "tests")
        for path in (CRATE / tree).rglob("*.rs")
    ))
    content = {name: (CRATE / name).read_bytes() for name in names}
    for copy, original in [
        ("lean/8_proofs.lean", HERE / "8_proofs.lean"),
        ("lean/lean-toolchain", REPO / "lean-toolchain"),
        ("fixtures/gram_example.json", HERE / "records/gram_example.json"),
        ("LICENSE", REPO / "LICENSE"),
    ]:
        if content[copy] != original.read_bytes():
            raise ValueError(f"source copy differs: {copy}")
    for name, digest in json.loads(content["verification/reference_hashes.json"]).items():
        data = (HERE / name).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Python comparison reference differs: {name}")
        content[f"verification/reference/{name}"] = data
    return content


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    content = files()
    content["SHA256SUMS"] = "".join(
        f"{hashlib.sha256(data).hexdigest()}  {name}\n" for name, data in sorted(content.items())
    ).encode()
    # Fixed ordering and ZIP metadata keep identical source packages reproducible.
    with ZipFile(output, "w") as archive:
        for name, data in sorted(content.items()):
            info = ZipInfo(PREFIX + name, date_time=(1980, 1, 1, 0, 0, 0))
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED)


if __name__ == "__main__":
    main()
