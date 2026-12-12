"""Freeze source persistence, exact metadata and Unicode path property contracts."""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import tempfile
import unicodedata
from pathlib import Path
from unittest.mock import patch

from omega_engine_woland.domain.circuit import validate_algorithm_metadata
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases import persistence as source


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--acceptance", action="store_true")
    later = parser.parse_args().acceptance
    root = next(p for p in Path(__file__).resolve().parents if (p / ".git").exists())
    if unicodedata.unidata_version != "15.0.0":
        raise RuntimeError("path property oracle requires Unicode 15.0.0")
    ranges = []
    low = high = None
    digest = hashlib.sha256()
    for point in range(0x110000):
        if 0xD800 <= point <= 0xDFFF:
            continue
        alnum = chr(point).isalnum()
        digest.update(point.to_bytes(4, "big"))
        digest.update(bytes([alnum]))
        if alnum:
            if low is None:
                low = high = point
            elif point == high + 1:
                high = point
            else:
                ranges.append((low, high))
                low = high = point
    if low is not None:
        ranges.append((low, high))
    data = [
        "//! Alphanumeric ranges frozen from the Python Unicode 15.0.0 oracle.",
        "pub(crate) const ALNUM: &[(u32, u32)] = &[",
    ]
    data.extend(f"    (0x{low:x}, 0x{high:x})," for low, high in ranges)
    data.append("];")
    (root / "omega_engine/crates_rs/omega_types/src/python_alnum_v1.rs").write_text(
        "\n".join(data) + "\n"
    )
    alnum_fixture = {
        "schema": "omega.python-alnum.v1",
        "freeze": "before-native-implementation",
        "unicode_version": "15.0.0",
        "scalar_sha256": digest.hexdigest(),
    }
    (root / "omega_engine/crates_rs/tests/omega_types/fixtures/python_alnum_v1.json").write_text(
        json.dumps(alnum_fixture, indent=2) + "\n"
    )

    names = []
    keys = [
        "",
        "safe",
        "A0_-",
        "../escape",
        "a/b",
        "a\\b",
        "a.b",
        ".",
        "..",
        "_",
        "-",
        "__--",
        " a ",
        "a\n\x00b",
        "é",
        "e\u0301",
        "😀",
        "汉字",
        "Ⅻ²",
        "\u0085\u00a0\u200b",
        "\U00011f02",
        "\U00001c89",
        "a" * 80 + "/" + "b",
        "é" * 85 + ".",
        "😀" * 85,
        "_" + "字" * 90 + "-",
        "x" * 81 + "/",
    ]
    for key in keys:
        try:
            output = {"kind": "ok", "value": source.run_directory_name(key, native_support=DefaultNativeOperationPort())}
        except (TypeError, ValueError) as exc:
            output = {"kind": "raised", "type": type(exc).__name__, "message": str(exc)}
        names.append({"input": key, "output": output})
    tapes = []
    step_variants = [
        {},
        {"letter": "C", "timestamp": "2026-10-05T01:02:03Z"},
        {"z": ["é", "e\u0301", "😀"], "a": {"y": "\x7f", "b": "\x00"}, "number": 1e-7},
        {"letter": "R", "after_class": "Checker_ACCEPTED", "phi_1": "0", "gamma_2": "0"},
        {"big": 2**512, "negative_zero": -0.0},
    ]
    for steps in [
        [],
        *[[item] for item in step_variants],
        step_variants,
        list(reversed(step_variants)),
        [step_variants[1]] * 3,
    ]:
        raw, head = source._dda_tape(steps, native_support=DefaultNativeOperationPort())
        tapes.append(
            {
                "steps": steps,
                "tape_hex": raw.hex(),
                "head": head,
                "trace_digest": source.ddc_trace_digest(steps, native_support=DefaultNativeOperationPort()),
            }
        )
    identities = []
    for novella, summary, tape in itertools.product(
        ["", "x", "x\n\n", "é e\u0301😀\r\n"],
        [{}, {"receipt_id": "discard", "z": "é", "a": [1, 2]}, {"exact": 2**512, "float": 1e16}],
        tapes[:3],
    ):
        identities.append(
            {
                "novella": novella,
                "summary": summary,
                "steps": tape["steps"],
                "receipt_id": source.content_addressed_receipt_id(novella, tape["steps"], summary, native_support=DefaultNativeOperationPort()),
            }
        )
    metadata = []
    combinations = itertools.product(
        [None, "sha256:" + "a" * 64, "bad", True],
        ["NOT_MEASURED", "OPEN_RESIDUAL", "ZERO_ON_DECLARED_CARRIER", "bad"],
        [
            (None, None),
            ("0", "0"),
            ("1/2", "0"),
            ("0", None),
            ("01", "0"),
            ("1/0", "0"),
            ("-1", "0"),
        ],
        [None, 0, 1, True, 1.0],
    )
    if later:
        combinations = [
            (None, "OPEN_RESIDUAL", pair, 1)
            for value in [True, False, 0, 1.0, [], {}]
            for pair in [(value, "0"), ("0", value)]
        ]
    for trace, status, values, degree in combinations:
        arguments = [trace, status, *values, degree]
        try:
            validate_algorithm_metadata(*arguments)
            output = {"kind": "ok"}
        except (TypeError, ValueError) as exc:
            output = {"kind": "raised", "type": type(exc).__name__, "message": str(exc)}
        metadata.append({"input": arguments, "output": output})
    bundles = []
    variants = [
        {},
        {"receipt": {"task_key": "r", "receipt_id": "id", "selected_candidate_id": "c"}},
        {"summary": {"task_key": "s", "receipt_id": "sid", "selected_candidate_id": "sc"}},
        {
            "receipt": {"task_key": "r", "receipt_id": None, "selected_candidate_id": ""},
            "summary": {"task_key": "s", "receipt_id": "sid", "selected_candidate_id": "sc"},
        },
        {
            "receipt": {"task_key": "r", "receipt_id": "id", "selected_candidate_id": "c"},
            "summary": {"task_key": "s", "receipt_id": "sid", "selected_candidate_id": "sc"},
        },
        {"receipt": {"ddc_trace_hash": "sha256:" + "f" * 64}},
        {"summary": {"ddc_trace_hash": "sha256:" + "f" * 64}},
        {"receipt": {"phi1": "0"}, "summary": {"phi1": "1"}},
        {"receipt": {"defect_count": 1}, "summary": {"defect_count": True}},
        {"summary": {"measurement_status": "MEASURED"}},
        {"summary": {"carrier_measurement": []}},
        {"summary": {"carrier_measurement": {"status": "MEASURED", "certificate_verified": False}}},
        {"summary": {"carrier_measurement": {"status": "NOT_MEASURED", "phi1": None}, "phi1": "0"}},
        {
            "receipt": {
                "lggr_joint_kernel_status": "ZERO_ON_DECLARED_CARRIER",
                "carrier_degree": 1,
                "phi1": "0",
                "gamma2": "0",
            },
            "summary": {
                "lggr_joint_kernel_status": "ZERO_ON_DECLARED_CARRIER",
                "carrier_degree": 1,
                "phi1": "0",
                "gamma2": "0",
                "measurement_status": "MEASURED",
                "carrier_measurement": {
                    "status": "MEASURED",
                    "certificate_verified": True,
                    "phi1": "0",
                    "gamma2": "0",
                    "defect_count": 0,
                },
                "defect_count": 0,
            },
            "steps": step_variants[3:4],
        },
        {"receipt": {"phi1": "1", "gamma2": "0"}, "steps": step_variants[3:4]},
        {"run_key": "../é/e\u0301😀"},
        {"run_key": ""},
    ]
    variants.extend(
        {"inject_write_failure": name}
        for name in ["novella.md", "dda_actions.jsonl", "ddc.jsonl", "summary.json", "receipt.json"]
    )
    variants.append({"existing": True})
    if later:
        variants = [
            {"steps": []},
            {"receipt": None},
            {"receipt": 42},
            {"receipt": {"task_key": True}, "summary": {"task_key": 1}},
            {"receipt": {"task_key": 1.0}, "summary": {"task_key": 1}},
            {
                "receipt": {"task_key": [False, {"a": 1, "z": 2}]},
                "summary": {"task_key": [0, {"z": 2, "a": True}]},
            },
            {
                "receipt": {"task_key": {"a": [False], "z": 2}},
                "summary": {"task_key": {"z": 2.0, "a": [0]}},
            },
        ]
    for index, variant in enumerate(variants):
        with tempfile.TemporaryDirectory(prefix="woland-persistence-oracle-") as temporary:
            output_root = Path(temporary)
            arguments = {
                "run_key": f"r-{index}",
                "receipt": {},
                "novella_md": "exact é e\u0301😀\n\n",
                "dda_steps": step_variants[:2],
                "summary_data": {"objective": "bounded", "authority_effect": "None"},
            }
            arguments.update(
                {
                    {"steps": "dda_steps", "summary": "summary_data"}.get(key, key): value
                    for key, value in variant.items()
                    if key not in {"existing", "inject_write_failure"}
                }
            )
            if variant.get("existing"):
                directory = output_root / "runs" / source.run_directory_name(arguments["run_key"], native_support=DefaultNativeOperationPort())
                directory.mkdir(parents=True)
                (directory / "keep").write_text("existing")
            writes = []
            original_write = Path.write_bytes

            def recording_write(path: Path, data: bytes) -> int:
                writes.append(path.name)
                if path.name == variant.get("inject_write_failure"):
                    raise OSError(f"injected {path.name} write")
                return original_write(path, data)

            with patch.object(Path, "write_bytes", recording_write):
                result = source.persist_bout_run_folder(output_root, **arguments, native_support=DefaultNativeOperationPort())
            if result.is_ok:
                folder = result.unwrap()
                files = {path.name: path.read_bytes().hex() for path in sorted(folder.iterdir())}
                outcome = {
                    "kind": "ok",
                    "directory": folder.name,
                    "files": files,
                    "recomputed_id": source.recompute_receipt_id(folder, native_support=DefaultNativeOperationPort()),
                }
            else:
                refusal = result.unwrap_err()
                outcome = {
                    "kind": "refused",
                    "code": refusal.code,
                    "message": refusal.message.replace(str(output_root), "$ROOT"),
                    "locus": refusal.locus,
                }
            leftovers = (
                [p.name for p in (output_root / "runs").iterdir()]
                if (output_root / "runs").exists()
                else []
            )
            bundles.append(
                {
                    "input": arguments,
                    "existing": bool(variant.get("existing")),
                    "inject_write_failure": variant.get("inject_write_failure"),
                    "writes": writes,
                    "leftovers": leftovers,
                    "output": outcome,
                }
            )
    payload = {
        "schema": "omega.woland.python-persistence.v1",
        "freeze": "before-native-implementation",
        "directory_names": names,
        "tapes": tapes,
        "identities": identities,
        "metadata": metadata,
        "bundles": bundles,
    }
    if later:
        payload.update(
            {
                "schema": "omega.woland.python-persistence-acceptance.v1",
                "freeze": "after-native-implementation",
                "directory_names": [],
                "tapes": [],
                "identities": [],
            }
        )
    filename = "python_persistence_acceptance_v1.json" if later else "python_persistence_v1.json"
    path = root / "omega_engine/crates_rs/tests/omega_woland/fixtures" / filename
    path.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(
        f"{'Later acceptance' if later else 'Frozen'} {len(payload['directory_names'])} directory names, {len(payload['tapes'])} tapes, {len(payload['identities'])} identities, {len(metadata)} metadata and {len(bundles)} bundles; sha256={hashlib.sha256(path.read_bytes()).hexdigest()}"
    )
    print(f"Frozen alphanumeric scalar fingerprint: {digest.hexdigest()}, {len(ranges)} ranges")


if __name__ == "__main__":
    main()
