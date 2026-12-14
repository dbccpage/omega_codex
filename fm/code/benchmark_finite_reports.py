"""Fit or replay the finite-report benchmark from the fm/lean package directory."""

import argparse
import hashlib
import json
import random
import re
import subprocess
import time
import tracemalloc
from itertools import combinations, product
from pathlib import Path

from finite_report_codec import InvalidInput, METHODS, TASKS, Unsupported, decode, encode, uint
from finite_report_ir import normalize, replay


REPO = Path(__file__).resolve().parents[2]
PACKAGE = REPO / "fm" / "lean"
HERE = PACKAGE / "verification"
READOUT_FORMAT = "aleph.finite-report.readouts.v1"
FAMILIES = ("single-class", "sparse-unique", "long-runs", "alternating", "late-duplicate", "permuted")
SPLITS = {"train": (371, 8, 23), "validation": (941, 24, 39), "held-out": (1879, 40, 63)}
THRESHOLDS = (2, 3, 4, 6, 8, 12)


def digest(value):
    return hashlib.sha256(json.dumps(value, separators=(",", ":"), sort_keys=True).encode()).hexdigest()


def corpus(split):
    seed, low, high = SPLITS[split]
    rng = random.Random(seed)
    samples = []
    for family in FAMILIES:
        for variant in range(8):
            n = rng.randint(low, high)
            classes = 2 + variant % 5
            if family == "single-class":
                sequence = [0] * n
            elif family == "sparse-unique":
                sequence = list(range(n))
            elif family == "long-runs":
                sequence = [i // (3 + 2 * variant) % classes for i in range(n)]
            elif family == "alternating":
                sequence = [i % classes for i in range(n)]
            elif family == "late-duplicate":
                sequence = list(range(n - 2)) + [0, 1]
            else:
                sequence = [i % classes for i in range(n)]
                rng.shuffle(sequence)

            stride = (1, 3, 131, 16391, 1 << 30, 1 << 46, 1 << 52, 1 << 55)[variant]
            base = rng.choice([0, 31, 130, 1 << 17])
            source_base = rng.choice([0, 121, 1 << 15])
            prior = {}
            rows = []
            for i, symbol in enumerate(sequence):
                value = base + stride * symbol
                seen = prior.setdefault(value, [])
                source = source_base + i
                if seen and (family == "late-duplicate" or rng.randrange(3) == 0):
                    source = rng.choice(seen)
                seen.append(source)
                rows.append([source, value])
            samples.append((family, rows))
    return samples


def choose(rows, threshold):
    runs = int(bool(rows)) + sum(a[1] != b[1] for a, b in zip(rows, rows[1:]))
    return "runs" if len(rows) >= threshold * runs else "packed"


def fit():
    train, valid = corpus("train"), corpus("validation")
    result = {"train_digest": digest(train), "validation_digest": digest(valid), "tasks": {}}
    for task in TASKS:
        def totals(samples, candidates):
            return {threshold: sum(len(encode(rows, task, choose(rows, threshold))) for _, rows in samples)
                    for threshold in candidates}
        train_scores = totals(train, THRESHOLDS)
        shortlist = sorted(THRESHOLDS, key=lambda threshold: (train_scores[threshold], threshold))[:2]
        valid_scores = totals(valid, shortlist)
        winner = min(shortlist, key=lambda threshold: (valid_scores[threshold], threshold))
        result["tasks"][task] = {"threshold": winner, "shortlist": shortlist,
                                 "train_bytes": train_scores, "validation_bytes": valid_scores}
    return json.loads(json.dumps(result))


def invoke(command, payload):
    result = subprocess.run(command, cwd=PACKAGE, input=json.dumps(payload), text=True,
                            capture_output=True, check=False)
    if result.returncode:
        raise RuntimeError(f"{command[0]} exited {result.returncode}: {result.stdout[-1500:]} {result.stderr[-1500:]}")
    return json.loads(result.stdout)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def expect(error, function, *args):
    try:
        function(*args)
    except error:
        return
    raise AssertionError(f"expected {error.__name__} from {function.__name__}")


def controls():
    packet = json.loads((HERE / "finite_report_v1.json").read_text())
    replay(packet)
    rows = [[7, 19], [8, 29], [9, 19]]
    literal = encode(rows, "equality", "literal")
    packed = encode(rows, "equality", "packed")
    raw = encode(rows, "exact", "raw")
    runs = encode(rows, "equality", "runs")
    exact = encode(rows, "exact", "literal")
    frames = {
        "truncated": literal[:-1], "extra byte": literal + b"\0",
        "first occurrence order": literal[:-3] + bytes([0, 1, 0]),
        "out of class range": literal[:-1] + bytes([2]),
        "inconsistent source": raw[:4] + raw[3:4] + raw[5:],
        "overlong count": raw[:2] + bytes([131, 0]) + raw[3:],
        "nonzero packed padding": packed[:-1] + bytes([packed[-1] | 128]),
        "zero length run": runs[:7] + bytes([0]) + runs[8:],
        "repeated dictionary entry": exact[:8] + exact[7:8] + exact[9:],
    }
    for name, data in frames.items():
        try:
            expect(InvalidInput, decode, data)
        except AssertionError as error:
            raise AssertionError(name) from error
    for data in [bytes([2]), bytes([1, 8])]:
        expect(Unsupported, decode, data)
    expect(InvalidInput, encode, [[3, 1], [3, 2]], "equality", "raw")
    expect(InvalidInput, encode, [[True, 1]], "exact", "raw")
    expect(InvalidInput, uint, 1 << 64)
    for task in TASKS:
        for method in METHODS:
            for control in [[], [[0, 7]], [[(1 << 64) - 1, (1 << 64) - 1]],
                            [[0, 1 << 53], [1, (1 << 53) + 1]], rows, rows[::-1]]:
                result = decode(encode(control, task, method))
                require(result.labels == normalize(control),
                        "control changed the class sequence")
                require(result.sources == [r[0] for r in control],
                        "control changed the source enumeration")
                if task == "exact":
                    require(result.values == [r[1] for r in control],
                            "control changed an exact value")
    frame = decode(literal)
    for i in [-1, True, 3]:
        expect(InvalidInput, frame.same, 0, i)
    expect(Unsupported, frame.value, 0)
    require(encode([[0, 7]], "equality", "packed") == encode([[0, 8]], "equality", "packed"),
            "singleton relabeling changed the equality bytes")
    require(encode([[0, 7]], "exact", "packed") != encode([[0, 8]], "exact", "packed"),
            "singleton relabeling lost an exact value")
    return packet, list(frames)


def small_wire_domain():
    alphabet = list(product(range(2), range(3)))
    counts = dict(valid_tables=0, invalid_tables=0, round_trips=0, invalid_encodings_refused=0)
    for n in range(6):
        for symbols in product(alphabet, repeat=n):
            rows = [list(symbol) for symbol in symbols]
            expected = normalize(rows)
            counts["valid_tables" if expected is not None else "invalid_tables"] += 1
            for task in TASKS:
                for method in METHODS:
                    if expected is None:
                        expect(InvalidInput, encode, rows, task, method)
                        counts["invalid_encodings_refused"] += 1
                    else:
                        frame = decode(encode(rows, task, method))
                        require(frame.labels == expected and frame.sources == [s for s, _ in rows],
                                "small-domain reconstruction changed a class or source")
                        require(frame.values == ([v for _, v in rows] if task == "exact" else None),
                                "small-domain reconstruction changed the permitted value readout")
                        counts["round_trips"] += 1
    return counts


def rust_replay(rust, samples, packet):
    requests, expected = [], []
    for _, rows in samples:
        labels = normalize(rows)
        values = [v for _, v in rows]
        sources = [s for s, _ in rows]
        for need in (values, [int(v == 0) for v in values], sources, list(range(len(rows)))):
            pairs = [[str(i), str(j)] for i, j in combinations(range(len(rows)), 2)
                     if values[i] == values[j] and need[i] != need[j]]
            requests.append({"rows": rows, "certificate": labels, "need": need})
            expected.append({"status": "Verified", "raw": pairs, "normalized": pairs})
    for case in packet["examples"]:
        rows, cert = case["rows"], case["certificate"]
        requests.append({"rows": rows, "certificate": cert, "need": [0] * len(rows)})
        if case["accepted"]:
            expected.append({"status": "Verified", "raw": [], "normalized": []})
        else:
            expected.append({"status": "InvalidInput" if normalize(rows) is None else "InvalidCertificate"})
    for request, answer in zip(requests, expected, strict=True):
        if answer["status"] == "Verified":
            answer["request_sha256"] = digest([READOUT_FORMAT, packet["provenance"]["sourceBlob"],
                                                request["rows"], request["certificate"], request["need"]])
    for bad in [{"rows": [[True, 1]], "certificate": [0], "need": [0]},
                {"rows": [[0, 1]], "certificate": [False], "need": [0]},
                {"rows": [[0, 1]], "certificate": [0], "need": [True]},
                {"rows": [[0, 1 << 64]], "certificate": [0], "need": [0]},
                {"rows": [[0, 1]], "certificate": [0], "need": []}, {"rows": None}]:
        requests.append(bad)
        expected.append({"status": "InvalidInput"})
    payload = {"format": READOUT_FORMAT, "requests": requests}
    result = invoke(rust, payload)
    require(result == {"status": "Verified", "answers": expected},
            "Rust witnesses, certificate verdicts or statement identities disagree with the original rows")
    calibration = {"rows": [[0, 7]], "certificate": [0], "need": [7]}
    changed = {"rows": [[0, 8]], "certificate": [0], "need": [7]}
    message = invoke(rust, {"format": READOUT_FORMAT, "requests": [calibration, changed]})
    first, second = message["answers"]
    require(first["raw"] == second["raw"] == [],
            "singleton calibration produced a witnessed pair")
    require(first["request_sha256"] != second["request_sha256"],
            "one stored receipt covers two distinct reports")
    require(invoke(rust, {"format": "unknown", "requests": []}) == {"status": "Unsupported"},
            "unknown readout format has the wrong verdict")
    require(invoke(rust, {"format": READOUT_FORMAT, "requests": None}) == {"status": "InvalidInput"},
            "malformed readout envelope has the wrong verdict")
    return {"requests": len(requests), "well_typed_mathematical_witnesses":
            sum(len(r.get("raw", [])) for r in expected),
            "compact_request_bytes": len(json.dumps(payload, separators=(",", ":")).encode()),
            "compact_response_bytes": len(json.dumps(result, separators=(",", ":")).encode())}


def measure(samples, task, method, threshold):
    def work():
        for _, rows in samples:
            if method in {"best_packed_or_runs", "best_of_four"}:
                candidates = ("packed", "runs") if method == "best_packed_or_runs" else METHODS
                data = min((encode(rows, task, m) for m in candidates), key=len)
            else:
                actual = choose(rows, threshold) if method == "selected" else method
                data = encode(rows, task, actual)
            decode(data)
    start = time.perf_counter_ns()
    work()
    elapsed = time.perf_counter_ns() - start
    tracemalloc.start()
    try:
        work()
        _, peak = tracemalloc.get_traced_memory()
    finally:
        tracemalloc.stop()
    return {"encode_decode_ns": elapsed, "peak_traced_python_bytes": peak}


def lean_sources(entry):
    roots = [PACKAGE, PACKAGE / "Math", PACKAGE / "AnomalonCosmos"]
    found = set()
    def locate(module):
        parts = [part.strip("«»") for part in re.findall(r"«[^»]+»|[^.]+", module)]
        rel = Path(*parts[:-1], parts[-1] + ".lean")
        matches = [root / rel for root in roots if (root / rel).is_file()]
        if len(matches) != 1:
            raise ValueError(f"ambiguous or missing source for {module}: {matches}")
        return matches[0]
    def visit(path):
        if path in found:
            return
        found.add(path)
        for module in re.findall(r"^import\s+(\S+)", path.read_text(), re.MULTILINE):
            if module.split(".")[0] not in {"Std", "Lean", "Init"}:
                visit(locate(module))
    visit(entry)
    return sorted(found)

def footprint():
    paths = {
        "lean_repository_proof_closure": lean_sources(PACKAGE / "Aleph/0.8.1.0.1.FiniteReportReadouts.lean"),
        "export_checker_encoder_decoder": [
            HERE / "FiniteReportReplay.lean",
            REPO / "fm" / "code" / "finite_report_ir.py",
            REPO / "fm" / "code" / "finite_report_codec.py",
        ],
        "experiment_and_reference_fixture": [Path(__file__), HERE / "finite_report_v1.json",
                                              HERE / "finite_report_benchmark.md"],
        "rust_adapter": [REPO / "code/rust/checks/normal_forms/examples/finite_report_readouts.rs"],
    }
    crate = REPO / "code/rust/checks/normal_forms"
    paths["existing_rust_library_source"] = [crate / "Cargo.toml"] + sorted(
        path for path in crate.rglob("*.rs") if path.relative_to(crate).parts[0] not in {"tests", "examples"})
    result = {}
    for label, files in paths.items():
        blobs = {str(path.relative_to(REPO)): hashlib.sha256(path.read_bytes()).hexdigest()
                 for path in files}
        result[label] = {"files": len(files), "bytes": sum(path.stat().st_size for path in files),
                         "source_set_digest": digest(blobs)}
    return result


def score(selection, lean, rust, timing):
    packet, mutations = controls()
    samples = corpus("held-out")
    controls_rows = [case["rows"] for case in packet["examples"]]
    extremes = [[0, 1 << 53], [1, (1 << 53) + 1], [2, (1 << 64) - 1], [0, 1 << 53]]
    rows_batch = [rows for _, rows in samples] + controls_rows + [extremes]
    native = invoke(lean, rows_batch)
    require(native == [normalize(rows) for rows in rows_batch],
            "native Lean words disagree with last-occurrence reconstruction")
    rust_checks = rust_replay(rust, samples + [("u64-boundaries", extremes)], packet)
    report = {"held_out_digest": digest(samples), "rows": sum(len(rows) for _, rows in samples),
              "samples": len(samples), "native_tables": len(native), "native_accepted": sum(word is not None for word in native),
              "rust_checks": rust_checks,
              "wire_mutations": mutations, "small_wire_domain": small_wire_domain(),
              "source_bytes": footprint(), "tasks": {}}
    for task in TASKS:
        threshold = selection["tasks"][task]["threshold"]
        costs = {name: 0 for name in (*METHODS, "selected", "best_packed_or_runs", "best_of_four")}
        by_family = {family: {key: 0 for key in costs} for family in FAMILIES}
        choices = {method: 0 for method in METHODS}
        comparisons = 0
        ties = 0
        for family, rows in samples:
            sources = [s for s, _ in rows]
            values = [v for _, v in rows]
            expected = normalize(rows)
            selected = choose(rows, threshold)
            choices[selected] += 1
            sizes = {}
            for method in METHODS:
                data = encode(rows, task, method)
                frame = decode(data)
                require(frame.sources == sources and frame.labels == expected,
                        "held-out frame changed its source enumeration or label word")
                for i, j in combinations(range(len(rows)), 2):
                    require(frame.same(i, j) == (values[i] == values[j]),
                            "held-out frame changed a pairwise equality")
                    comparisons += 1
                if task == "exact":
                    require([frame.value(i) for i in range(len(rows))] == values,
                            "held-out frame changed an exact readout")
                else:
                    expect(Unsupported, frame.value, len(rows) - 1)
                sizes[method] = len(data)
            best = min(sizes.values())
            ties += sum(size == best for size in sizes.values()) > 1
            sizes.update(selected=sizes[selected], best_packed_or_runs=min(sizes["packed"], sizes["runs"]),
                         best_of_four=best)
            for method, size in sizes.items():
                costs[method] += size
                by_family[family][method] += size
        task_result = {"wire_bytes": costs, "by_family": by_family, "selected_methods": choices,
                       "decoded_position_pairs": comparisons, "cases_tied_for_best_of_four": ties}
        if timing:
            task_result["host_measurements"] = {
                method: measure(samples, task, method, threshold) for method in costs}
        report["tasks"][task] = task_result
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--fit", action="store_true", help="emit the fitted policy without generating held-out rows")
    group.add_argument("--score", type=Path, help="score only against the recorded train/validation selection")
    parser.add_argument("--lean-binary", type=Path, help="use direct Lean with a preconfigured LEAN_PATH")
    parser.add_argument("--rust-binary", type=Path, help="use the prebuilt normal_forms example")
    parser.add_argument("--measure", action="store_true", help="also time and trace allocations on this host")
    args = parser.parse_args()
    selection = fit()
    output = {"selection": selection}
    if args.score:
        if json.loads(args.score.read_text())["selection"] != selection:
            raise SystemExit("frozen selection differs from the train/validation replay")
        lean = [str(args.lean_binary)] if args.lean_binary else ["lake", "env", "lean"]
        lean += ["--run", "verification/FiniteReportReplay.lean", "--batch"]
        rust = [str(args.rust_binary)] if args.rust_binary else [
            "cargo", "run", "--quiet", "--locked", "--manifest-path", str(REPO / "code/rust/Cargo.toml"),
            "-p", "normal_forms", "--example", "finite_report_readouts"]
        output["score"] = score(selection, lean, rust, args.measure)
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
