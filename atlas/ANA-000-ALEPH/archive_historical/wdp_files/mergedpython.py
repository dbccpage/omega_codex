"""Fail-closed paths shared by deposit verification, manifests and ZIP assembly."""

from __future__ import annotations

import hashlib
import os
import re
import stat
from pathlib import Path, PurePosixPath


def _link(path: Path) -> bool:
    return path.is_symlink() or bool(getattr(path, "is_junction", lambda: False)())


def safe_path(root: Path, relative: str) -> Path:
    pure = PurePosixPath(relative)
    reserved = {
        "CON",
        "PRN",
        "AUX",
        "NUL",
        *(f"COM{i}" for i in range(1, 10)),
        *(f"LPT{i}" for i in range(1, 10)),
    }
    if (
        not relative
        or not pure.parts
        or pure.is_absolute()
        or pure.as_posix() != relative
        or ".." in pure.parts
        or "\\" in relative
        or ":" in relative
        or any(ord(c) < 32 for c in relative)
        or any(p.rstrip(" .") != p or p.split(".")[0].upper() in reserved for p in pure.parts)
    ):
        raise ValueError(f"unsafe deposit path: {relative!r}")
    root = root.absolute()
    for ancestor in (root, *root.parents):
        if _link(ancestor):
            raise ValueError(f"symlink or junction in deposit root: {ancestor}")
    path = root
    for part in pure.parts:
        path = path / part
        if _link(path):
            raise ValueError(f"symlink or junction in deposit path: {relative}")
    if not path.resolve().is_relative_to(root.resolve()):
        raise ValueError(f"deposit path escapes root: {relative}")
    return path


def walk_files(
    root: Path, excluded_dirs: set[str], excluded_names: set[str], excluded_suffixes: set[str]
) -> list[Path]:
    safe_path(root, "__root_check__")
    files: list[Path] = []
    seen: set[str] = set()
    for directory, dirs, names in os.walk(root, followlinks=False):
        parent = Path(directory)
        for name in (*dirs, *names):
            if _link(parent / name):
                raise ValueError(f"symlink or junction in deposit: {parent / name}")
        dirs[:] = [
            name
            for name in dirs
            if name not in excluded_dirs
            and not name.startswith(".")
            and not name.endswith(".egg-info")
        ]
        for name in names:
            path = parent / name
            if name in excluded_names or path.suffix in excluded_suffixes:
                continue
            relative = path.relative_to(root).as_posix()
            safe_path(root, relative)
            if not stat.S_ISREG(path.stat().st_mode):
                raise ValueError(f"nonregular deposit file: {relative}")
            key = relative.casefold()
            if key in seen:
                raise ValueError(f"case-colliding deposit path: {relative}")
            seen.add(key)
            files.append(path)
    return sorted(files, key=lambda p: p.relative_to(root).as_posix())


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def read_manifest(root: Path, manifest: Path) -> list[tuple[str, str]]:
    safe_path(root, manifest.absolute().relative_to(root.absolute()).as_posix())
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for number, line in enumerate(manifest.read_text(encoding="utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        match = re.fullmatch(r"([a-fA-F0-9]{64})  (.+)", line)
        if match is None:
            raise ValueError(f"malformed manifest line {number}")
        digest, relative = match.groups()
        safe_path(root, relative)
        if relative.casefold() in seen:
            raise ValueError(f"duplicate or case-colliding manifest path: {relative}")
        if relative == manifest.name or relative.lower().endswith(".zip"):
            raise ValueError(f"circular manifest entry: {relative}")
        seen.add(relative.casefold())
        entries.append((relative, digest.lower()))
    return entries


"""Finite observational refinement for the WD2 manuscript.

Relations are the paper's horizon relations: R_0 is the kernel of the
observation, and R_{n+1} keeps two states together only when every one-step
update lands in one R_n class. Words are applied left to right.
"""

from __future__ import annotations

from typing import Callable, Hashable, Sequence


State = Hashable
Symbol = Hashable
Update = Callable[[State, Symbol], State]
Observe = Callable[[State], Hashable]
Report = Callable[[State, Symbol], Hashable]


class MooreMachine:
    """Finite deterministic Moore machine with a declared state tuple."""

    def __init__(
        self,
        states: Sequence[State],
        alphabet: Sequence[Symbol],
        update: Update,
        observe: Observe,
    ) -> None:
        self.states = tuple(states)
        self.alphabet = tuple(alphabet)
        self.update = update
        self.observe = observe

    def run(self, state: State, word: Sequence[Symbol]) -> State:
        current = state
        for symbol in word:
            current = self.update(current, symbol)
        return current

    def readout(self, state: State, word: Sequence[Symbol]) -> Hashable:
        return self.observe(self.run(state, word))


def horizon_signatures(machine: MooreMachine, steps: int) -> list[dict[State, tuple]]:
    """Return signatures for R_0 through R_steps."""
    signature = {state: (machine.observe(state),) for state in machine.states}
    history = [signature]
    for _ in range(steps):
        signature = {
            state: (machine.observe(state),)
            + tuple(signature[machine.update(state, symbol)] for symbol in machine.alphabet)
            for state in machine.states
        }
        history.append(signature)
    return history


def class_count(signature: dict[State, tuple], states: Sequence[State]) -> int:
    return len({signature[state] for state in states})


def same_partition(
    left: dict[State, tuple], right: dict[State, tuple], states: Sequence[State]
) -> bool:
    return all(
        (left[one] == left[other]) == (right[one] == right[other])
        for one in states
        for other in states
    )


def refinement_holds(history: Sequence[dict[State, tuple]], states: Sequence[State]) -> bool:
    """R_{n+1} is finer than R_n, and the first equality is permanent."""
    for index in range(len(history) - 1):
        finer = all(
            history[index + 1][one] != history[index + 1][other]
            or history[index][one] == history[index][other]
            for one in states
            for other in states
        )
        if not finer:
            return False
    for index in range(len(history) - 2):
        if same_partition(history[index], history[index + 1], states):
            if not same_partition(history[index], history[-1], states):
                return False
    return True


def stabilized(machine: MooreMachine) -> tuple[int, int, int]:
    """Return N, b_0, and the number of R_N classes."""
    steps = max(len(machine.states), 1)
    history = horizon_signatures(machine, steps)
    if not refinement_holds(history, machine.states):
        raise ValueError("horizon relations are not a refinement")
    initial = class_count(history[0], machine.states)
    for index in range(steps):
        if same_partition(history[index], history[index + 1], machine.states):
            return index, initial, class_count(history[index], machine.states)
    raise ValueError("finite machine did not stabilize")


def words(alphabet: Sequence[Symbol], length: int) -> tuple[tuple[Symbol, ...], ...]:
    if length == 0:
        return ((),)
    shorter = words(alphabet, length - 1)
    return tuple(prefix + (symbol,) for prefix in shorter for symbol in alphabet)


def word_kernel_agrees(machine: MooreMachine, horizon: int) -> bool:
    """Lemma L1 on this machine: R_horizon is the kernel of words of length at most horizon."""
    history = horizon_signatures(machine, horizon)
    signature = history[horizon]
    bundles: dict[tuple, list[State]] = {}
    for state in machine.states:
        bundles.setdefault(signature[state], []).append(state)
    readable = tuple(
        word
        for length in range(horizon + 1)
        for word in words(machine.alphabet, length)
    )
    for block in bundles.values():
        for word in readable:
            readouts = {machine.readout(state, word) for state in block}
            if len(readouts) != 1:
                return False
    for index, left in enumerate(machine.states):
        for right in machine.states[index + 1 :]:
            if signature[left] == signature[right]:
                continue
            if all(
                machine.readout(left, word) == machine.readout(right, word) for word in readable
            ):
                return False
    return True


def shortest_separating_length(machine: MooreMachine, left: State, right: State) -> int | None:
    """Length of a shortest separating word, or None when the states stay together."""
    horizon, _, _ = stabilized(machine)
    for length in range(horizon + 1):
        for word in words(machine.alphabet, length):
            if machine.readout(left, word) != machine.readout(right, word):
                return length
    return None


def sharp_chain(size: int) -> MooreMachine:
    """Manuscript sharpness witness: one symbol, a chain into the unique output 1."""
    if size < 0:
        raise ValueError("state count is non-negative")

    def update(state: State, symbol: Symbol) -> State:
        if symbol != "a" or not isinstance(state, int):
            raise ValueError("sharp chain has one symbol")
        return min(state + 1, size - 1) if size else state

    def observe(state: State) -> int:
        if not isinstance(state, int):
            raise ValueError("sharp chain states are integers")
        return 1 if size and state == size - 1 else 0

    return MooreMachine(tuple(range(size)), ("a",) if size else (), update, observe)


def sharp_profile(size: int) -> dict[str, object]:
    """Class counts of the sharpness witness through horizon size - 1."""
    machine = sharp_chain(size)
    history = horizon_signatures(machine, max(size, 1))
    horizon, initial, stable = stabilized(machine)
    counts = [class_count(history[index], machine.states) for index in range(size)]
    return {
        "states": size,
        "b0": initial,
        "N": horizon,
        "stable_classes": stable,
        "class_counts": counts,
        "bound": size - initial,
        "word_kernel": word_kernel_agrees(machine, horizon),
    }


def no_escape_profile() -> dict[str, object]:
    """Two states with equal output and update-stable classes. N is 0."""
    machine = MooreMachine((0, 1), ("a", "b"), lambda state, symbol: state, lambda state: 0)
    horizon, initial, stable = stabilized(machine)
    return {
        "N": horizon,
        "b0": initial,
        "stable_classes": stable,
        "separating": shortest_separating_length(machine, 0, 1),
        "word_kernel": word_kernel_agrees(machine, horizon),
    }


def factored_report_profile() -> dict[str, object]:
    """A report that factors through the two endpoint observations preserves R_n."""
    machine = sharp_chain(4)

    def report(state: State, symbol: Symbol) -> tuple:
        if not isinstance(state, int):
            raise ValueError("report state")
        return (machine.observe(state), symbol, machine.observe(machine.update(state, symbol)))

    history = horizon_signatures(machine, 2)
    preserved = True
    for length in range(3):
        for word in words(machine.alphabet, length):
            for left in machine.states:
                for right in machine.states:
                    if history[length][left] != history[length][right]:
                        continue
                    left_state: State = left
                    right_state: State = right
                    for symbol in word:
                        if report(left_state, symbol) != report(right_state, symbol):
                            preserved = False
                        left_state = machine.update(left_state, symbol)
                        right_state = machine.update(right_state, symbol)
    escape = shortest_separating_length(machine, 0, 1)
    return {"reports_preserved": preserved, "escape_length": escape}


"""Finite witnesses for the WD2 manuscript. The tests call the shipped checker."""

from finite_distinction import factored_report_profile, no_escape_profile, sharp_profile


def test_sharp_chain_class_counts() -> None:
    empty = sharp_profile(0)
    assert empty["N"] == 0
    assert empty["b0"] == 0
    assert empty["stable_classes"] == 0
    assert empty["class_counts"] == []
    assert empty["word_kernel"] is True

    one = sharp_profile(1)
    assert one["N"] == 0
    assert one["b0"] == 1
    assert one["class_counts"] == [1]

    pair = sharp_profile(2)
    assert pair["b0"] == 2
    assert pair["N"] == 0
    assert pair["class_counts"] == [2, 2]
    assert pair["bound"] == 0

    five = sharp_profile(5)
    assert five["b0"] == 2
    assert five["N"] == 3
    assert five["bound"] == 3
    assert five["stable_classes"] == 5
    assert five["class_counts"] == [2, 3, 4, 5, 5]
    assert five["word_kernel"] is True


def test_update_stable_pair_has_no_separating_word() -> None:
    profile = no_escape_profile()
    assert profile["N"] == 0
    assert profile["b0"] == 1
    assert profile["stable_classes"] == 1
    assert profile["separating"] is None
    assert profile["word_kernel"] is True


def test_factored_reports_preserve_the_horizon_and_the_escape_length_is_two() -> None:
    profile = factored_report_profile()
    assert profile["reports_preserved"] is True
    assert profile["escape_length"] == 2


#!/usr/bin/env python3
"""Capture Paper B's fresh theorem-level Lean axiom report."""

from __future__ import annotations

import sys
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from verify_deposit import AXIOM_REPORT, capture_axiom_report  # noqa: E402


def main() -> int:
    rendered, reports, problems = capture_axiom_report(ROOT)
    if problems:
        for problem in problems:
            print(f"FAIL: {problem}", file=sys.stderr)
        return 1
    destination = ROOT / AXIOM_REPORT
    destination.write_text(rendered, encoding="utf-8", newline="\n")
    print(
        f"wrote {destination.relative_to(ROOT)} with "
        f"{len(reports)} theorem-level reports"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


"""Compose P.14--P.16 admission, token frames and prices with actual Rust replay.

The bounded all-order certificate is deliberately exhaustive (at most 8 events
and 10000 schedules). A receipt is a proposal: verification reexecutes the
configured, source-bound omega_wdp owner. There is no Python execution fallback.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import stat
import subprocess
import sys
from pathlib import Path, PurePosixPath

if __package__:
    from .check_ideal_prices import ExactPrices, analyze_prices
else:  # Direct standalone invocation from the scripts directory.
    from check_ideal_prices import ExactPrices, analyze_prices


def _default_causal_native_env() -> None:
    names = ("WDP_CAUSAL_NATIVE_BIN", "WDP_CAUSAL_BUILD_RECEIPT", "WDP_CAUSAL_SOURCE_ROOT")
    if all(os.environ.get(n) for n in names):
        return
    suffix = ".exe" if sys.platform == "win32" else ""
    for root in Path(__file__).resolve().parents:
        receipt = root / "target_paper_rust/causal_adapter/native_build_receipt.json"
        for bin_rel in (
            f"target_paper_rust/debug/wdp_causal_replay{suffix}",
            f"target_paper_rust/causal_adapter/target/debug/wdp_causal_replay{suffix}",
        ):
            binary = root / bin_rel
            if receipt.is_file() and binary.is_file():
                os.environ.setdefault("WDP_CAUSAL_NATIVE_BIN", str(binary))
                os.environ.setdefault("WDP_CAUSAL_BUILD_RECEIPT", str(receipt))
                os.environ.setdefault("WDP_CAUSAL_SOURCE_ROOT", str(root))
                return


_default_causal_native_env()


class CertificateRefusal(ValueError):
    """Malformed, mismatched, illegal or unprotected certificate."""


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise CertificateRefusal(reason)


def encoded(value: object) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(value: object) -> str:
    return hashlib.sha256(encoded(value).encode()).hexdigest()


def same(left: object, right: object) -> bool:
    return encoded(left) == encoded(right)


def regular_path(path: Path) -> Path:
    path = path.absolute()
    for part in reversed((path, *path.parents)):
        mode = part.lstat()
        require(not stat.S_ISLNK(mode.st_mode)
                and not getattr(mode, "st_file_attributes", 0) & 0x400,
                f"linked custody path: {part}")
        require(stat.S_ISREG(mode.st_mode) if part == path else stat.S_ISDIR(mode.st_mode),
                f"nonregular custody path: {part}")
    return path


def sha(path: Path) -> str:
    return hashlib.sha256(regular_path(path).read_bytes()).hexdigest()


def read_json(path: Path) -> dict:
    def object_pairs(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, f"duplicate key: {key}")
            result[key] = value
        return result

    def bad_number(value):
        raise CertificateRefusal(f"nonintegral JSON number: {value}")

    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=object_pairs,
                      parse_float=bad_number, parse_constant=bad_number)


def fields(value: object, names: set[str], where: str) -> None:
    require(type(value) is dict and set(value) == names, f"{where}: field mismatch")


def natural(value: object, where: str) -> int:
    require(type(value) is int and value >= 0, f"{where}: expected natural integer")
    return value


def integer_text(value: object) -> int:
    require(type(value) is str and len(value) < 1000, "expected canonical integer string")
    try:
        result = int(value)
    except ValueError as exc:
        raise CertificateRefusal("invalid integer string") from exc
    require(str(result) == value, "noncanonical integer string")
    return result


class NativeOwner:
    """Explicit executable plus independently supplied build/source custody."""

    def __init__(self, binary: Path, build_receipt: Path, source_root: Path):
        self.binary = regular_path(binary)
        self.source_root = source_root.absolute()
        self.build = read_json(regular_path(build_receipt))
        require(self.build.get("schema") == "wdp-causal-native-build-v1", "unknown native build")
        require(self.build.get("authority_effect") == "None", "native build authority")
        sources = self.build.get("sources")
        require(type(sources) is dict and bool(sources), "native sources absent")
        required = (
            "omega_engine/crates_rs/omega_wdp/src/genesis_source_execution.rs",
            "vendor/engine/engine_wdp/src/genesis_source_execution.rs",
        )
        require(any(r in sources for r in required), "actual Source25 native owner not bound")
        self.verify_custody()
        self.calls = 0

    def verify_custody(self) -> None:
        require(sha(self.binary) == self.build["binary_sha256"], "native executable changed")
        for name, expected in self.build["sources"].items():
            require(type(name) is str, "native source path must be text")
            pure = PurePosixPath(name)
            require(bool(pure.parts) and not pure.is_absolute()
                    and pure.as_posix() == name and ".." not in pure.parts
                    and "\\" not in name and ":" not in pure.parts[0],
                    "native source path is not canonical relative text")
            path = self.source_root / name
            require(sha(path) == expected, f"native dependency changed: {name}")
        adapter = Path(__file__).resolve().parent.parent / "code/causal_certificates/native/main.rs"
        require(sha(adapter) == self.build["adapter_sha256"], "native adapter changed")
        require(sha(adapter.with_name("build_native.py")) == self.build["adapter_builder_sha256"],
                "native builder changed")

    @property
    def binding(self) -> dict:
        return {"build_sha256": digest(self.build), "binary_sha256": self.build["binary_sha256"],
                "sources_sha256": digest(self.build["sources"])}

    def replay(self, initial: dict, changes: list[dict]) -> dict:
        self.calls += 1
        try:
            process = subprocess.run([str(self.binary)], input=encoded({"initial": initial, "changes": changes}),
                                     check=False, capture_output=True, text=True, timeout=30)
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise CertificateRefusal(f"native transport unavailable: {exc}") from exc
        try:
            output = json.loads(process.stdout)
        except ValueError as exc:
            raise CertificateRefusal("native response is not JSON") from exc
        require(process.returncode == 0 and output.get("status") == "PASS",
                f"native refusal: {output.get('reason', process.stderr)}")
        require(output.get("schema") == "wdp-source25-native-v1"
                and output.get("authority_effect") == "None", "native response protocol mismatch")
        run = output["run"]
        require(same(run["changes"], changes), "native descriptor binding mismatch")
        require(len(run["states"]) == len(changes) + 1, "native states omitted")
        return run


PRICES = {"term_additions", "assertion_additions", "source_size_delta", "plain_cost_delta",
          "assertion_source_size_fee"}


def admit_problem(problem: dict) -> tuple[list[dict], list[int]]:
    fields(problem, {"schema", "initial", "initial_tokens", "events", "protected_prices"}, "problem")
    require(problem["schema"] == "wdp-causal-problem-v1", "unknown problem")
    initial = problem["initial"]
    fields(initial, {"terms", "r", "s", "filled"}, "initial state")
    require(type(initial["terms"]) is list and len(initial["terms"]) <= 32, "carrier bound")
    n = len(initial["terms"])
    require(initial["terms"] == [f"t{i}" for i in range(n)], "noncanonical initial labels")
    for name in ("r", "s"):
        require(type(initial[name]) is list and len(initial[name]) == n * n, "count-table shape")
        require(all(integer_text(x) >= 0 for x in initial[name]), "negative count")
    require(type(initial["filled"]) is list, "face array missing")
    tokens = problem["initial_tokens"]
    require(type(tokens) is list and len(tokens) == n and all(type(t) is str and t for t in tokens),
            "initial token domain mismatch")
    require(len(set(tokens)) == n, "duplicate initial token")
    events = problem["events"]
    require(type(events) is list and len(events) <= 8, "event bound: at most eight")
    tags, births = {}, {}
    for e, event in enumerate(events):
        require(type(event) is dict, "event object required")
        kind = event.get("kind")
        expected = {"tag", "kind", "predecessors"}
        if kind == "add_term":
            expected.add("birth")
        elif kind in ("identify", "fill", "remove", "add_assertion"):
            expected.add("tokens")
            if kind in ("remove", "add_assertion"):
                expected.add("relation")
        else:
            raise CertificateRefusal("unknown native edit kind")
        fields(event, expected, "event")
        tag = event["tag"]
        require(type(tag) is str and bool(tag) and tag not in tags, "duplicate/invalid occurrence tag")
        tags[tag] = e
        if kind == "add_term":
            token = event["birth"]
            require(type(token) is str and token and token not in tokens and token not in births,
                    "duplicate/invalid birth name")
            births[token] = e
    before = []
    for e, event in enumerate(events):
        pred = event["predecessors"]
        require(type(pred) is list and all(type(t) is str and t in tags for t in pred),
                "invalid precedence occurrence")
        require(len(set(pred)) == len(pred) and event["tag"] not in pred, "duplicate/self precedence")
        before.append(sum(1 << tags[t] for t in pred))
    for _ in events:
        for e in range(len(events)):
            for p in range(len(events)):
                if before[e] & (1 << p):
                    before[e] |= before[p]
    require(all(not p & (1 << e) for e, p in enumerate(before)), "cyclic precedence")
    for e, event in enumerate(events):
        if event["kind"] == "add_term":
            continue
        refs = event["tokens"]
        expected = 3 if event["kind"] == "fill" else 2
        require(type(refs) is list and len(refs) == expected
                and all(type(t) is str and (t in tokens or t in births) for t in refs), "invalid named endpoints")
        require(all(t not in births or before[e] & (1 << births[t]) for t in refs), "birth-before-use missing")
        if event["kind"] in ("remove", "add_assertion"):
            require(event["relation"] in ("r", "s"), "unknown relation")
    prices = problem["protected_prices"]
    require(type(prices) is list and bool(prices) and all(type(p) is str and p in PRICES for p in prices),
            "unknown protected price")
    require(len(set(prices)) == len(prices), "duplicate price")
    return events, before


def schedules(before: list[int]) -> list[list[int]]:
    result = []
    full = (1 << len(before)) - 1

    def visit(prefix, ideal):
        if ideal == full:
            result.append(prefix)
            require(len(result) <= 10000, "schedule enumeration bound exceeded")
            return
        for e, required in enumerate(before):
            if not ideal & (1 << e) and not required & ~ideal:
                visit(prefix + [e], ideal | (1 << e))

    visit([], 0)
    require(bool(result), "no poset schedule")
    return result


def descriptors(problem: dict, order: list[int]) -> tuple[list[dict], list[dict[str, int]]]:
    labels = dict(zip(problem["initial_tokens"], range(len(problem["initial_tokens"]))))
    maps, changes = [labels.copy()], []
    size = len(labels)
    for e in order:
        event = problem["events"][e]
        kind = event["kind"]
        change = {"kind": kind}
        if kind == "add_term":
            labels[event["birth"]] = size
            size += 1
        else:
            values = [labels[t] for t in event["tokens"]]
            if kind == "identify":
                x, y = sorted(values)
                change.update(x=x, y=y)
                # Label bookkeeping only. Native execution, including the
                # x==y refusal, occurs before any certificate is accepted.
                if x != y:
                    labels = {t: x if a == y else a - (a > y) for t, a in labels.items()}
                    size -= 1
            elif kind == "fill":
                k = values.index(min(values))
                values = values[k:] + values[:k]
                change.update(zip(("x", "y", "z"), values))
            else:
                change.update(relation=event["relation"], x=values[0], y=values[1])
        changes.append(change)
        maps.append(labels.copy())
    return changes, maps


def frame(state: dict, labels: dict[str, int], ideal: int) -> dict:
    n = len(state["terms"])
    groups = [sorted(t for t, label in labels.items() if label == i) for i in range(n)]
    require(all(groups), "native token map not surjective")
    ordered = sorted(groups, key=lambda ts: ts[0])
    alignment = [ordered.index(group) for group in groups]
    require(sorted(alignment) == list(range(n)), "token alignment not bijective")
    moved = {}
    for name in ("r", "s"):
        output = ["0"] * (n * n)
        for i in range(n):
            for j in range(n):
                output[alignment[i] * n + alignment[j]] = state[name][i * n + j]
        moved[name] = output
    faces = []
    for face in state["filled"]:
        values = [alignment[i] for i in face]
        k = values.index(min(values))
        faces.append(values[k:] + values[:k])
    return {"ideal": ideal, "token_to_native": dict(sorted(labels.items())),
            "native_to_frame": alignment,
            "boundary": {"ideal": ideal, "token_classes": ordered, **moved, "filled": sorted(faces),
                         "source_size": state["source_size"], "plain_state_cost": state["plain_state_cost"]}}


def execute_order(problem: dict, order: list[int], native: NativeOwner) -> dict:
    changes, maps = descriptors(problem, order)
    run = native.replay(problem["initial"], changes)
    frames, ideal = [], 0
    for i, (state, labels) in enumerate(zip(run["states"], maps)):
        frames.append(frame(state, labels, ideal))
        if i < len(order):
            ideal |= 1 << order[i]
    prices = []
    for i, e in enumerate(order):
        kind = problem["events"][e]["kind"]
        before, after = run["states"][i:i + 2]
        values = {"term_additions": int(kind == "add_term"),
                  "assertion_additions": int(kind == "add_assertion"),
                  "source_size_delta": integer_text(after["source_size"]) - integer_text(before["source_size"]),
                  "plain_cost_delta": integer_text(after["plain_state_cost"]) - integer_text(before["plain_state_cost"]),
                  "assertion_source_size_fee": integer_text(before["source_size"]) if kind == "add_assertion" else 0}
        prices.append([values[p] for p in problem["protected_prices"]])
    expected_additions = [str(sum(change["kind"] == name for change in changes))
                          for name in ("add_term", "add_assertion")]
    require(same(run["addition_price"], expected_additions), "native additions inconsistent")
    return {"order": order, "occurrences": [problem["events"][e]["tag"] for e in order],
            "native": run, "frames": frames, "edge_prices": prices,
            "protected_total": [sum(value[j] for value in prices) for j in range(len(problem["protected_prices"]))]}


def produce_certificate(problem: dict, native: NativeOwner) -> dict:
    events, before = admit_problem(problem)
    orders = schedules(before)
    histories, boundaries, weights = [], {}, {}
    for order in orders:
        history = execute_order(problem, order, native)
        histories.append(history)
        for framed in history["frames"]:
            j = framed["ideal"]
            boundary = framed["boundary"]
            require(j not in boundaries or same(boundaries[j], boundary), "native ideal boundaries disagree")
            boundaries[j] = boundary
        for i, e in enumerate(order):
            edge = (history["frames"][i]["ideal"], e)
            value = tuple(history["edge_prices"][i])
            require(edge not in weights or weights[edge] == value, "price is history dependent")
            weights[edge] = value
    price = analyze_prices(before, weights)
    require(isinstance(price, ExactPrices), "protected price has nonzero diamond curl")
    if not events:
        price = ExactPrices({0: (0,) * len(problem["protected_prices"])})
    native.verify_custody()
    return {"schema": "wdp-causal-execution-v1", "authority_effect": "None",
            "problem_sha256": digest(problem), "native_binding": native.binding,
            "event_tags": [event["tag"] for event in events], "predecessors": before,
            "histories": histories,
            "price_potential": {str(j): list(p) for j, p in price.potential.items()},
            "scope": "all linear extensions of this supplied finite event family"}


def verify_certificate(problem: dict, certificate: dict, native: NativeOwner) -> dict:
    """Reexecute against independent problem input; never repair submitted data."""
    expected = produce_certificate(problem, native)
    require(same(certificate, expected), "execution certificate differs from fresh native replay")
    return {"status": "PASS", "authority_effect": "None", "certificate_sha256": digest(certificate),
            "histories": len(expected["histories"]), "fresh_native_replay": True}


def arguments(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--native-bin", type=Path, required=True)
    parser.add_argument("--native-build-receipt", type=Path, required=True)
    parser.add_argument("--source-root", type=Path, required=True)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=("create", "check"))
    parser.add_argument("problem", type=Path)
    parser.add_argument("certificate", type=Path)
    arguments(parser)
    args = parser.parse_args()
    owner = NativeOwner(args.native_bin, args.native_build_receipt, args.source_root)
    problem = read_json(args.problem)
    if args.command == "create":
        require(not args.certificate.exists(), "refusing to overwrite submitted certificate")
        args.certificate.write_text(json.dumps(produce_certificate(problem, owner), indent=2, sort_keys=True) + "\n",
                                    encoding="utf-8", newline="\n")
    else:
        print(encoded(verify_certificate(problem, read_json(args.certificate), owner)))


if __name__ == "__main__":
    main()


"""Replay selected P.17 backtrack, square and braid certificates on native runs.

Each submitted replacement preserves two fixed, proof-relevant history
boundaries. All intermediate orders have fresh Rust execution evidence. Distinct
3-certificates are retained; this checker supplies no equivalence of them.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path

if __package__:
    from .check_causal_execution import (
        NativeOwner,
        admit_problem,
        arguments,
        digest,
        fields,
        natural,
        read_json,
        require,
        same,
        verify_certificate,
    )
else:
    from check_causal_execution import (
        NativeOwner,
        admit_problem,
        arguments,
        digest,
        fields,
        natural,
        read_json,
        require,
        same,
        verify_certificate,
    )


def replay_word(problem: dict, execution: dict, source: list[int], word: list[int]) -> dict:
    events, before = admit_problem(problem)
    require(type(word) is list and len(word) <= 1000, "swap-word bound")
    histories = {tuple(h["order"]): h for h in execution["histories"]}
    require(type(source) is list and all(type(e) is int for e in source), "source order type")
    current = list(source)
    require(tuple(current) in histories, "source order has no native history")
    orders, swaps = [current.copy()], []
    for position in word:
        natural(position, "swap position")
        require(position + 1 < len(current), "swap position outside history")
        left, right = current[position:position + 2]
        ideal = sum(1 << e for e in current[:position])
        require(not (before[left] & ~ideal or before[right] & ~ideal),
                "swap involves comparable/unavailable occurrences")
        old = histories[tuple(current)]
        current[position], current[position + 1] = right, left
        require(tuple(current) in histories, "intermediate order lacks native admissibility")
        new = histories[tuple(current)]
        require(same(old["frames"][position]["boundary"], new["frames"][position]["boundary"]),
                "swap source frame changed")
        require(same(old["frames"][position + 2]["boundary"], new["frames"][position + 2]["boundary"]),
                "swap target frame changed")
        require(same(old["protected_total"], new["protected_total"]), "swap changes protected price")
        swaps.append({"position": position, "ideal": ideal,
                      "occurrences": [events[left]["tag"], events[right]["tag"]],
                      "source_history_sha256": digest(old), "target_history_sha256": digest(new),
                      "source_frame": old["frames"][position]["boundary"],
                      "target_frame": old["frames"][position + 2]["boundary"]})
        orders.append(current.copy())
    return {"word": word, "orders": orders, "swaps": swaps,
            "source_history_sha256": digest(histories[tuple(source)]),
            "target_history_sha256": digest(histories[tuple(current)])}


def replacement_kind(before: list[int], after: list[int]) -> str:
    require(type(before) is list and type(after) is list, "replacement sides must be arrays")
    for value in before + after:
        natural(value, "replacement generator")
    short, long = sorted((before, after), key=len)
    if not short and len(long) == 2 and long[0] == long[1]:
        return "backtrack"
    if len(before) == len(after) == 2 and abs(before[0] - before[1]) > 1 and after == before[::-1]:
        return "square"
    if len(before) == len(after) == 3 and before[0] == before[2] and abs(before[0] - before[1]) == 1:
        if after == [before[1], before[0], before[1]]:
            return "braid"
    raise ValueError("not a declared P.17 local relation")


def assemble_three(problem: dict, request: dict, replacements: list[dict], execution: dict) -> dict:
    """Construct proposed evidence; acceptance additionally calls native replay."""
    fields(request, {"schema", "source_order", "target_order", "source_word", "target_word"}, "3-boundary request")
    require(request["schema"] == "wdp-causal-three-request-v1", "unknown 3-boundary request")
    require(type(request["target_order"]) is list and all(type(e) is int for e in request["target_order"]),
            "target order type")
    require(type(replacements) is list and len(replacements) <= 1000, "replacement bound")
    current = request["source_word"]
    proof = replay_word(problem, execution, request["source_order"], current)
    require(same(proof["orders"][-1], request["target_order"]), "source proof changes fixed boundary history")
    first_boundary = (proof["source_history_sha256"], proof["target_history_sha256"])
    proofs = [proof]
    for replacement in replacements:
        fields(replacement, {"kind", "offset", "before", "after"}, "local replacement")
        offset = natural(replacement["offset"], "replacement offset")
        before, after = replacement["before"], replacement["after"]
        require(replacement_kind(before, after) == replacement["kind"], "replacement kind mismatch")
        require(offset <= len(current) and offset + len(before) <= len(current), "replacement offset outside word")
        require(same(current[offset:offset + len(before)], before), "replacement offset does not match submitted side")
        current = current[:offset] + after + current[offset + len(before):]
        proof = replay_word(problem, execution, request["source_order"], current)
        require(same(proof["orders"][-1], request["target_order"]), "replacement changes target history")
        require((proof["source_history_sha256"], proof["target_history_sha256"]) == first_boundary,
                "replacement changes actual framed boundaries")
        proofs.append(proof)
    require(same(current, request["target_word"]), "replacement sequence misses target proof")
    return {"schema": "wdp-causal-three-v1", "authority_effect": "None",
            "problem_sha256": digest(problem), "request_sha256": digest(request),
            "execution": execution, "replacements": replacements, "proofs": proofs,
            "source_history_sha256": first_boundary[0], "target_history_sha256": first_boundary[1],
            "scope": "selected local 3-witness; distinct certificates are not identified"}


def verify_three(problem: dict, request: dict, certificate: dict, native: NativeOwner) -> dict:
    require(type(certificate) is dict and "execution" in certificate and "replacements" in certificate,
            "3-certificate missing evidence")
    execution_receipt = verify_certificate(problem, certificate["execution"], native)
    expected = assemble_three(problem, request, certificate["replacements"], certificate["execution"])
    require(same(certificate, expected), "3-certificate differs from checked replacement replay")
    return {"status": "PASS", "authority_effect": "None", "certificate_sha256": digest(certificate),
            "replacements": len(certificate["replacements"]), "fresh_native_replay": True,
            "native_histories": execution_receipt["histories"]}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("problem", type=Path)
    parser.add_argument("request", type=Path)
    parser.add_argument("certificate", type=Path)
    arguments(parser)
    args = parser.parse_args()
    native = NativeOwner(args.native_bin, args.native_build_receipt, args.source_root)
    receipt = verify_three(read_json(args.problem), read_json(args.request), read_json(args.certificate), native)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    main()


"""Replay P.18 guarded-history coherence certificates against an explicit owner.

A ``wdp-guarded-coherence-v1`` certificate is a proposal produced elsewhere; it
is never trusted. From the separately supplied problem file this checker
recomputes the legal/refused partition of every linear extension, the
legal-swap graph with its square and hexagon faces and components, kind
compatibility, and each component's rational H1 rank by exact elimination. A
submitted star base is checked; when none is submitted, the checker confirms
that no legal order is one. It replays every submitted local 3-witness and any
separating cocycle with exact rationals.

Legality comes from a supplied oracle. The command line builds that oracle
only from the configured native owner (explicit binary, build receipt and
source root); there is no discovery and no Python transition fallback.
AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
import sys
from collections.abc import Callable
from fractions import Fraction
from itertools import permutations
from math import gcd
from pathlib import Path

if __package__:
    from .check_causal_execution import (
        CertificateRefusal,
        NativeOwner,
        admit_problem,
        arguments,
        descriptors,
        digest,
        encoded,
        execute_order,
        fields,
        natural,
        read_json,
        require,
        same,
        schedules,
    )
    from .check_causal_three_cells import replacement_kind
else:  # Direct standalone invocation from the scripts directory.
    from check_causal_execution import (
        CertificateRefusal,
        NativeOwner,
        admit_problem,
        arguments,
        descriptors,
        digest,
        encoded,
        execute_order,
        fields,
        natural,
        read_json,
        require,
        same,
        schedules,
    )
    from check_causal_three_cells import replacement_kind

SCHEMA = "wdp-guarded-coherence-v1"
CERTIFICATE_FIELDS = {
    "schema", "authority_effect", "problem_file_sha256", "event_count", "linear_extensions",
    "legal_orders", "refused_orders", "edges", "squares", "hexagons", "components",
    "kind_compatible", "star_base", "coherence_witnesses", "separating_cocycle",
}
COCYCLE_FIELDS = {"component", "root_order", "target_order", "word_a", "word_b", "edge_values",
                  "value_a", "value_b"}
WITNESS_FIELDS = {"source_order", "target_order", "source_word", "target_word", "replacements"}
KIND_RANK = {"add_term": 0, "add_assertion": 1, "fill": 1, "identify": 2, "remove": 3}
WORD_BOUND = 1000
# Per-witness replacement budget; equals MAX_REPLACEMENTS in omega_wdp::genesis_guarded_history.
REPLACEMENT_BOUND = 250_000
WITNESS_BOUND = 1000
_RATIONAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?")
_HEX = re.compile(r"[0-9a-f]{64}")
_NATIVE_SCHEMA = "wdp-source25-native-v1"

Order = tuple[int, ...]
Edge = tuple[Order, int]
Face = tuple[str, Order, list[int]]
Legality = Callable[[Order], "str | None"]
EdgeCheck = Callable[[Order, int], None]


def swap(order: Order, position: int) -> Order:
    items = list(order)
    items[position], items[position + 1] = items[position + 1], items[position]
    return tuple(items)


def order_of(value: object, n: int, where: str) -> Order:
    require(type(value) is list and len(value) == n and all(type(e) is int for e in value),
            f"{where}: expected an order of {n} event indices")
    require(sorted(value) == list(range(n)), f"{where}: not a permutation of the events")
    return tuple(value)


def rational(value: object, where: str) -> Fraction:
    """Exact rational from canonical "p" or reduced "p/q" with q > 1."""
    require(type(value) is str and len(value) <= 1000 and _RATIONAL.fullmatch(value) is not None,
            f"{where}: expected exact rational string p or p/q")
    numerator, _, denominator = value.partition("/")
    require(numerator != "-0", f"{where}: negative zero")
    p = int(numerator)
    if not denominator:
        return Fraction(p)
    q = int(denominator)
    require(q > 1 and gcd(abs(p), q) == 1,
            f"{where}: rational not reduced with denominator above one")
    return Fraction(p, q)


def replay_legal(source: Order, word: object, legal: set[Order], where: str) -> Order:
    """Apply adjacent swaps; every intermediate order must be legal."""
    require(type(word) is list and len(word) <= WORD_BOUND,
            f"{where}: swap word must be an array within bound")
    require(source in legal, f"{where}: source order {list(source)} is not legal")
    current = source
    for step, position in enumerate(word):
        natural(position, f"{where}: swap position")
        require(position + 1 < len(current), f"{where}: swap position {position} outside history")
        current = swap(current, position)
        require(current in legal,
                f"{where}: intermediate order {list(current)} after step {step} is not legal")
    return current


def cochain_value(values: dict[Edge, Fraction], start: Order, word: list[int]) -> Fraction:
    """phi along a word; edge (h,p) is keyed by its lexicographically smaller end."""
    total, current = Fraction(0), start
    for position in word:
        target = swap(current, position)
        if current < target:
            total += values.get((current, position), Fraction(0))
        else:
            total -= values.get((target, position), Fraction(0))
        current = target
    return total


def legal_complex(legal_orders: list[Order],
                  n: int) -> tuple[list[Edge], dict[frozenset[Order], Face]]:
    """Realized swap edges and vertex-set-deduplicated faces with one boundary word."""
    legal = set(legal_orders)
    edges: list[Edge] = []
    faces: dict[frozenset[Order], Face] = {}
    for h in legal_orders:
        for p in range(n - 1):
            g = swap(h, p)
            if g in legal and h < g:
                edges.append((h, p))
        for i in range(n - 1):
            hi = swap(h, i)
            for j in range(i + 2, n - 1):
                square = frozenset((h, hi, swap(h, j), swap(hi, j)))
                if square <= legal:
                    faces.setdefault(square, ("square", h, [i, j, i, j]))
        for i in range(n - 2):
            hexagon = frozenset(h[:i] + perm + h[i + 3:] for perm in permutations(h[i:i + 3]))
            if hexagon <= legal:
                faces.setdefault(hexagon, ("hexagon", h, [i, i + 1] * 3))
    return edges, faces


def face_boundary(start: Order, word: list[int]) -> dict[Edge, int]:
    """Signed edge incidences of a face boundary, edges keyed as in cochain_value."""
    boundary: dict[Edge, int] = {}
    current = start
    for position in word:
        target = swap(current, position)
        key, sign = ((current, position), 1) if current < target else ((target, position), -1)
        boundary[key] = boundary.get(key, 0) + sign
        current = target
    return {edge: sign for edge, sign in boundary.items() if sign}


def rational_rank(rows: list[dict[Edge, int]]) -> int:
    """Rank over Q of sparse integer rows by exact Gaussian elimination."""
    pivots: dict[Edge, dict[Edge, Fraction]] = {}
    rank = 0
    for row in rows:
        vector = {key: Fraction(value) for key, value in row.items()}
        while vector:
            lead = min(vector)
            pivot = pivots.get(lead)
            if pivot is None:
                pivots[lead] = vector
                rank += 1
                break
            factor = vector[lead] / pivot[lead]
            for key, value in pivot.items():
                updated = vector.get(key, Fraction(0)) - factor * value
                if updated:
                    vector[key] = updated
                else:
                    vector.pop(key, None)
    return rank


def components_of(legal_orders: list[Order], edges: list[Edge]) -> list[frozenset[int]]:
    index = {h: k for k, h in enumerate(legal_orders)}
    parent = list(range(len(legal_orders)))

    def root(k: int) -> int:
        while parent[k] != k:
            parent[k] = parent[parent[k]]
            k = parent[k]
        return k

    for h, p in edges:
        a, b = root(index[h]), root(index[swap(h, p)])
        if a != b:
            parent[max(a, b)] = min(a, b)
    groups: dict[int, set[int]] = {}
    for k in range(len(legal_orders)):
        groups.setdefault(root(k), set()).add(k)
    return [frozenset(group) for group in groups.values()]


def _partition(certificate: dict, orders: list[Order], legality: Legality,
               n: int) -> list[Order]:
    verdict: dict[Order, str | None] = {}
    for order in orders:
        reason = legality(order)
        require(reason is None or (type(reason) is str and bool(reason)),
                "legality oracle returned neither None nor a refusal reason")
        verdict[order] = reason
    require(any(reason is None for reason in verdict.values()), "no legal complete execution")
    listed = certificate["legal_orders"]
    require(type(listed) is list and len(listed) <= len(orders),
            "legal_orders must be a bounded array")
    legal_orders = [order_of(value, n, "legal order") for value in listed]
    require(legal_orders == sorted(set(legal_orders)),
            "legal_orders not lexicographically sorted and duplicate-free")
    for order in legal_orders:
        require(order in verdict, f"legal order {list(order)} is not a linear extension")
    refused = certificate["refused_orders"]
    require(type(refused) is list and len(refused) <= len(orders),
            "refused_orders must be a bounded array")
    seen: set[Order] = set()
    for item in refused:
        fields(item, {"order", "reason"}, "refused order")
        order = order_of(item["order"], n, "refused order")
        require(order in verdict, f"refused order {list(order)} is not a linear extension")
        require(order not in seen, f"refused order {list(order)} listed twice")
        seen.add(order)
        require(verdict[order] is not None, f"legal order {list(order)} listed as refused")
        require(type(item["reason"]) is str and item["reason"] == verdict[order],
                f"refusal reason for {list(order)} differs from the owner")
    for order in legal_orders:
        require(verdict[order] is None,
                f"order {list(order)} listed legal but refused: {verdict[order]}")
    listed_legal = set(legal_orders)
    for order, reason in verdict.items():
        if reason is None:
            require(order in listed_legal, f"legal order {list(order)} omitted")
        else:
            require(order in seen, f"refused order {list(order)} omitted")
    return legal_orders


def _components(certificate: dict, legal_orders: list[Order], edges: list[Edge],
                faces: dict[frozenset[Order], Face]) -> list[frozenset[int]]:
    index = {h: k for k, h in enumerate(legal_orders)}
    actual = components_of(legal_orders, edges)
    owner = {k: c for c, members in enumerate(actual) for k in members}
    edge_counts, face_counts = [0] * len(actual), [0] * len(actual)
    boundaries: list[list[dict[Edge, int]]] = [[] for _ in actual]
    for h, _ in edges:
        edge_counts[owner[index[h]]] += 1
    for vertices, (_, start, word) in faces.items():
        c = owner[index[next(iter(vertices))]]
        face_counts[c] += 1
        boundaries[c].append(face_boundary(start, word))
    listed = certificate["components"]
    require(type(listed) is list and 0 < len(listed) <= len(legal_orders),
            "components must be a bounded array")
    declared: list[frozenset[int]] = []
    for item in listed:
        fields(item, {"vertices", "edges", "faces", "h1_rank"}, "component")
        vertices = item["vertices"]
        require(type(vertices) is list and bool(vertices),
                "component vertices must be a nonempty array")
        for k in vertices:
            natural(k, "component vertex")
            require(k < len(legal_orders), "component vertex outside legal_orders")
        require(len(set(vertices)) == len(vertices), "component vertex listed twice")
        declared.append(frozenset(vertices))
    require(sum(len(c) for c in declared) == len(legal_orders) and set(declared) == set(actual),
            "component vertex sets differ from the legal-swap graph")
    for item, vertices in zip(listed, declared):
        c = actual.index(vertices)
        require(natural(item["edges"], "component edges") == edge_counts[c],
                "component edge count mismatch")
        require(natural(item["faces"], "component faces") == face_counts[c],
                "component face count mismatch")
        rank = natural(item["h1_rank"], "component h1_rank")
        cycles = edge_counts[c] - len(vertices) + 1
        require(max(0, cycles - face_counts[c]) <= rank <= cycles,
                "component h1_rank outside cycle-rank bounds")
        # dim H1 = dim Z1 - rank of the face boundary map; Z1 has dimension E - V + 1.
        require(rank == cycles - rational_rank(boundaries[c]),
                "component h1_rank differs from the exact rational rank")
    return declared


def _replace(current: list[int], replacement: dict, step: str) -> list[int]:
    fields(replacement, {"kind", "offset", "before", "after"}, step)
    offset = natural(replacement["offset"], f"{step} offset")
    before, after = replacement["before"], replacement["after"]
    try:
        kind = replacement_kind(before, after)
    except ValueError as exc:
        raise CertificateRefusal(f"{step}: {exc}") from exc
    require(kind == replacement["kind"], f"{step}: replacement kind mismatch")
    require(offset + len(before) <= len(current), f"{step}: replacement offset outside word")
    require(same(current[offset:offset + len(before)], before),
            f"{step}: replacement offset does not match submitted side")
    return current[:offset] + after + current[offset + len(before):]


def _witnesses(certificate: dict, legal: set[Order], n: int) -> int:
    witnesses = certificate["coherence_witnesses"]
    require(type(witnesses) is list and len(witnesses) <= WITNESS_BOUND,
            "coherence_witnesses must be a bounded array")
    total = 0
    for w, witness in enumerate(witnesses):
        where = f"coherence witness {w}"
        fields(witness, WITNESS_FIELDS, where)
        source = order_of(witness["source_order"], n, f"{where} source")
        target = order_of(witness["target_order"], n, f"{where} target")
        for side in ("source_word", "target_word"):
            require(replay_legal(source, witness[side], legal, f"{where} {side}") == target,
                    f"{where}: {side} misses target order")
        replacements = witness["replacements"]
        require(type(replacements) is list and len(replacements) <= REPLACEMENT_BOUND,
                f"{where}: replacement bound")
        current = list(witness["source_word"])
        for r, replacement in enumerate(replacements):
            step = f"{where} replacement {r}"
            current = _replace(current, replacement, step)
            require(replay_legal(source, current, legal, step) == target,
                    f"{step}: replacement changes target order")
            total += 1
        require(same(current, witness["target_word"]),
                f"{where}: replacement sequence misses target word")
    return total


def _cocycle(certificate: dict, legal_orders: list[Order], declared: list[frozenset[int]],
             faces: dict[frozenset[Order], Face], n: int) -> bool:
    cocycle = certificate["separating_cocycle"]
    if cocycle is None:
        return False
    fields(cocycle, COCYCLE_FIELDS, "separating_cocycle")
    legal = set(legal_orders)
    index = {h: k for k, h in enumerate(legal_orders)}
    k = natural(cocycle["component"], "cocycle component")
    require(k < len(declared), "cocycle component outside components")
    require(certificate["components"][k]["h1_rank"] > 0,
            "separating cocycle on a component with zero h1_rank")
    root = order_of(cocycle["root_order"], n, "cocycle root")
    target = order_of(cocycle["target_order"], n, "cocycle target")
    require(root in legal and index[root] in declared[k], "cocycle root outside declared component")
    items = cocycle["edge_values"]
    require(type(items) is list and len(items) <= max(1, len(legal_orders) * n),
            "edge_values must be a bounded array")
    values: dict[Edge, Fraction] = {}
    for item in items:
        fields(item, {"order", "position", "value"}, "cocycle edge value")
        h = order_of(item["order"], n, "cocycle edge order")
        p = natural(item["position"], "cocycle edge position")
        require(p + 1 < n, "cocycle edge position outside history")
        g = swap(h, p)
        require(h in legal and g in legal, f"cocycle value on non-edge {list(h)} position {p}")
        require(h < g, f"cocycle edge key {list(h)} is not the lexicographically smaller endpoint")
        require((h, p) not in values, f"cocycle edge {list(h)} position {p} listed twice")
        require(index[h] in declared[k], "cocycle edge outside declared component")
        values[(h, p)] = rational(item["value"], "cocycle edge value")
    for kind, start, word in faces.values():
        require(cochain_value(values, start, word) == 0,
                f"cocycle not closed on {kind} at {list(start)} word {word}")
    for side in ("word_a", "word_b"):
        require(replay_legal(root, cocycle[side], legal, f"cocycle {side}") == target,
                f"cocycle {side} misses target order")
    value_a = rational(cocycle["value_a"], "value_a")
    value_b = rational(cocycle["value_b"], "value_b")
    require(cochain_value(values, root, cocycle["word_a"]) == value_a,
            "phi(word_a) differs from value_a")
    require(cochain_value(values, root, cocycle["word_b"]) == value_b,
            "phi(word_b) differs from value_b")
    require(value_a != value_b, "cocycle values do not separate the two words")
    return True


def _lower_cover_failure(e0: Order, legal_orders: list[Order], legal: set[Order],
                         n: int) -> tuple[Order, int] | None:
    """First legal (h, p) whose lower cover relative to e0 is refused, or None for a star base."""
    position = {e: k for k, e in enumerate(e0)}
    for h in legal_orders:
        for p in range(n - 1):
            if position[h[p]] > position[h[p + 1]] and swap(h, p) not in legal:
                return h, p
    return None


def _star_base(base: object, legal_orders: list[Order], n: int) -> None:
    legal = set(legal_orders)
    if base is None:
        for e0 in legal_orders:
            require(_lower_cover_failure(e0, legal_orders, legal, n) is not None,
                    f"star_base omitted although legal order {list(e0)} is a star base")
        return
    e0 = order_of(base, n, "star_base")
    require(e0 in legal, "star_base is not a legal order")
    failure = _lower_cover_failure(e0, legal_orders, legal, n)
    if failure is not None:
        h, p = failure
        raise CertificateRefusal(f"star_base lower-cover fails at {list(h)} position {p}")


def verify_guarded(problem: dict, problem_bytes: bytes, certificate: dict, legality: Legality,
                   edge_frames: EdgeCheck | None = None) -> dict:
    """Recompute the guarded certificate; never repair or trust submitted data."""
    fields(certificate, CERTIFICATE_FIELDS, "certificate")
    require(certificate["schema"] == SCHEMA, "unknown guarded certificate")
    require(certificate["authority_effect"] == "None", "certificate authority")
    require(type(problem_bytes) is bytes, "problem file bytes required")
    declared_sha = certificate["problem_file_sha256"]
    require(type(declared_sha) is str and _HEX.fullmatch(declared_sha) is not None,
            "problem_file_sha256 not lowercase hex")
    require(hashlib.sha256(problem_bytes).hexdigest() == declared_sha,
            "problem file bytes differ from certificate")
    try:
        bound = same(json.loads(problem_bytes), problem)
    except ValueError as exc:
        raise CertificateRefusal(f"problem file bytes are not JSON: {exc}") from exc
    require(bound, "supplied problem differs from the problem file bytes")
    events, before = admit_problem(problem)
    n = len(events)
    require(natural(certificate["event_count"], "event_count") == n, "event_count mismatch")
    orders = [tuple(order) for order in schedules(before)]
    require(natural(certificate["linear_extensions"], "linear_extensions") == len(orders),
            "linear extension count mismatch")
    legal_orders = _partition(certificate, orders, legality, n)
    edges, faces = legal_complex(legal_orders, n)
    squares = sum(kind == "square" for kind, _, _ in faces.values())
    hexagons = len(faces) - squares
    require(natural(certificate["edges"], "edges") == len(edges), "edge count mismatch")
    require(natural(certificate["squares"], "squares") == squares, "square count mismatch")
    require(natural(certificate["hexagons"], "hexagons") == hexagons, "hexagon count mismatch")
    declared = _components(certificate, legal_orders, edges, faces)
    compatible = all(KIND_RANK[events[p]["kind"]] <= KIND_RANK[events[e]["kind"]]
                     for e in range(n) for p in range(n) if before[e] >> p & 1)
    require(type(certificate["kind_compatible"]) is bool
            and certificate["kind_compatible"] == compatible,
            "kind_compatible differs from the precedence closure")
    base = certificate["star_base"]
    _star_base(base, legal_orders, n)
    if edge_frames is not None:
        for h, p in edges:
            edge_frames(h, p)
    replacements = _witnesses(certificate, set(legal_orders), n)
    separated = _cocycle(certificate, legal_orders, declared, faces, n)
    return {"schema": "wdp-guarded-coherence-receipt-v1", "status": "PASS",
            "authority_effect": "None", "certificate_sha256": digest(certificate),
            "problem_file_sha256": declared_sha, "event_count": n,
            "linear_extensions": len(orders), "legal_orders": len(legal_orders),
            "refused_orders": len(orders) - len(legal_orders), "edges": len(edges),
            "squares": squares, "hexagons": hexagons, "components": len(declared),
            "kind_compatible": compatible, "star_base_checked": True,
            "star_base_absence_checked": base is None,
            "coherence_witnesses": len(certificate["coherence_witnesses"]),
            "replacements_checked": replacements, "separating_cocycle_checked": separated,
            "h1_rank_recomputed": True,
            "framed_edges_checked": len(edges) if edge_frames is not None else 0,
            "fresh_native_replay": False,
            "scope": "every linear extension of this supplied finite event family; "
                     "rational H1 rank recomputed per component"}


def try_replay(owner: NativeOwner, initial: dict,
               changes: list[dict]) -> tuple[dict | None, str | None]:
    """NativeOwner.replay protocol, returning a native refusal reason instead of raising."""
    owner.calls += 1
    request = encoded({"initial": initial, "changes": changes})
    try:
        process = subprocess.run([str(owner.binary)], input=request, check=False,
                                 capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.TimeoutExpired) as exc:
        raise CertificateRefusal(f"native transport unavailable: {exc}") from exc
    try:
        output = json.loads(process.stdout)
    except ValueError as exc:
        raise CertificateRefusal("native response is not JSON") from exc
    require(type(output) is dict and output.get("schema") == _NATIVE_SCHEMA
            and output.get("authority_effect") == "None", "native response protocol mismatch")
    if output.get("status") == "REFUSE":
        require(process.returncode == 2
                and set(output) == {"schema", "status", "authority_effect", "reason"},
                "native refusal protocol mismatch")
        reason = output["reason"]
        require(type(reason) is str and bool(reason), "native refusal lacks a reason")
        return None, reason
    require(process.returncode == 0 and output.get("status") == "PASS",
            "native response status mismatch")
    run = output.get("run")
    require(type(run) is dict and same(run.get("changes"), changes),
            "native descriptor binding mismatch")
    require(type(run.get("states")) is list and len(run["states"]) == len(changes) + 1,
            "native states omitted")
    return run, None


class NativeLegality:
    """Legality oracle and framed histories backed only by the configured native owner."""

    def __init__(self, problem: dict, owner: NativeOwner):
        self.problem, self.owner = problem, owner
        self.runs: dict[Order, dict] = {}
        self.histories: dict[Order, dict] = {}

    def __call__(self, order: Order) -> str | None:
        changes, _ = descriptors(self.problem, list(order))
        run, reason = try_replay(self.owner, self.problem["initial"], changes)
        if run is not None:
            self.runs[order] = run
        return reason

    def history(self, order: Order) -> dict:
        if order not in self.histories:
            require(order in self.runs, f"legal order {list(order)} lacks a native run")
            history = execute_order(self.problem, list(order), self.owner)
            require(same(history["native"], self.runs[order]),
                    "native replay is not deterministic")
            self.histories[order] = history
        return self.histories[order]

    def edge_frames(self, order: Order, position: int) -> None:
        old, new = self.history(order), self.history(swap(order, position))
        for offset, side in ((0, "source"), (2, "target")):
            require(same(old["frames"][position + offset]["boundary"],
                         new["frames"][position + offset]["boundary"]),
                    f"swap {side} frame changed at {list(order)} position {position}")


def verify_native(problem: dict, problem_bytes: bytes, certificate: dict,
                  owner: NativeOwner) -> dict:
    owner.verify_custody()
    calls = owner.calls
    oracle = NativeLegality(problem, owner)
    receipt = verify_guarded(problem, problem_bytes, certificate, oracle,
                             edge_frames=oracle.edge_frames)
    owner.verify_custody()
    receipt.update(fresh_native_replay=True, native_binding=owner.binding,
                   native_calls=owner.calls - calls)
    return receipt


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=("check",))
    parser.add_argument("problem", type=Path)
    parser.add_argument("certificate", type=Path)
    arguments(parser)
    args = parser.parse_args(argv)
    try:
        owner = NativeOwner(args.native_bin, args.native_build_receipt, args.source_root)
        receipt = verify_native(read_json(args.problem), args.problem.read_bytes(),
                                read_json(args.certificate), owner)
    except CertificateRefusal as exc:
        print(encoded({"status": "REFUSE", "authority_effect": "None", "reason": str(exc)}))
        return 2
    print(encoded(receipt))
    return 0


if __name__ == "__main__":
    sys.exit(main())


"""Exact integer price test on the order ideals of an admitted event poset.

This checks the price layer of Appendix P.15. It does not admit Source-25
edits or verify that every event schedule is legal; P.14 supplies that premise.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Mapping, Sequence


Vector = tuple[int, ...]
Edge = tuple[int, int]  # (order-ideal bitmask, newly executed event)


@dataclass(frozen=True)
class ExactPrices:
    potential: dict[int, Vector]


@dataclass(frozen=True)
class CurlWitness:
    ideal: int
    first: int
    second: int
    first_route: Vector
    second_route: Vector
    first_order: tuple[int, ...]
    second_order: tuple[int, ...]
    first_total: Vector
    second_total: Vector


def _sum(a: Vector, b: Vector) -> Vector:
    return tuple(x + y for x, y in zip(a, b))


def _extension(predecessors: tuple[int, ...], start: int, target: int) -> tuple[int, ...]:
    """Lexicographic legal continuation from one ideal to a larger ideal."""
    current = start
    order: list[int] = []
    while current != target:
        available = [
            e for e, before in enumerate(predecessors)
            if target & (1 << e) and not current & (1 << e) and before & ~current == 0
        ]
        if not available:
            raise ValueError("predecessors contain a cycle or target is not an ideal")
        e = available[0]
        order.append(e)
        current |= 1 << e
    return tuple(order)


def analyze_prices(
    predecessors: Sequence[int], weights: Mapping[Edge, Sequence[int]]
) -> ExactPrices | CurlWitness:
    """Return an integer potential, or two complete runs witnessing nonzero curl.

    `predecessors[e]` is a bitmask of required prior events. `weights[(J,e)]`
    is the integer-vector edge price. Every edge of the full ideal lattice
    must have one price; missing/extra edges and cyclic inputs are invalid.
    """
    before = tuple(predecessors)
    n = len(before)
    if n > 20:
        raise ValueError("resource cap: at most 20 events in this enumerating checker")
    full = (1 << n) - 1
    if any(type(p) is not int or p < 0 or p & ~full or p & (1 << e)
           for e, p in enumerate(before)):
        raise ValueError("invalid predecessor mask")
    _extension(before, 0, full)  # Refuse cycles before constructing an ideal lattice.

    ideals = [
        j for j in range(1 << n)
        if all(not j & (1 << e) or p & ~j == 0 for e, p in enumerate(before))
    ]
    edges = {
        (j, e) for j in ideals for e, p in enumerate(before)
        if not j & (1 << e) and p & ~j == 0
    }
    if any(type(edge) is not tuple or len(edge) != 2
           or any(type(index) is not int for index in edge) for edge in weights):
        raise ValueError("edge identifiers must be pairs of integers")
    if set(weights) != edges:
        missing, extra = edges - set(weights), set(weights) - edges
        raise ValueError(f"edge domain mismatch: missing={sorted(missing)}, extra={sorted(extra)}")
    values: dict[Edge, Vector] = {}
    dimension: int | None = None
    for edge in sorted(edges):
        value = tuple(weights[edge])
        if not value or any(type(x) is not int for x in value):
            raise ValueError(f"edge {edge} needs a nonempty integer vector")
        if dimension is None:
            dimension = len(value)
        elif len(value) != dimension:
            raise ValueError("edge price dimensions differ")
        values[edge] = value
    zero = (0,) * (dimension or 0)

    def total(order: tuple[int, ...]) -> Vector:
        j, price = 0, zero
        for e in order:
            if (j, e) not in values:
                raise AssertionError("constructed an inadmissible schedule")
            price = _sum(price, values[(j, e)])
            j |= 1 << e
        if j != full:
            raise AssertionError("constructed an incomplete schedule")
        return price

    for j in ideals:
        available = [e for e in range(n) if (j, e) in edges]
        for i, e in enumerate(available):
            for f in available[i + 1:]:
                after = j | (1 << e) | (1 << f)
                ef = _sum(values[(j, e)], values[(j | (1 << e), f)])
                fe = _sum(values[(j, f)], values[(j | (1 << f), e)])
                if ef != fe:
                    prefix = _extension(before, 0, j)
                    suffix = _extension(before, after, full)
                    first = prefix + (e, f) + suffix
                    second = prefix + (f, e) + suffix
                    return CurlWitness(j, e, f, ef, fe, first, second,
                                       total(first), total(second))

    potential: dict[int, Vector] = {0: zero}
    for j in sorted(ideals, key=lambda ideal: (ideal.bit_count(), ideal)):
        for e in range(n):
            if (j, e) not in edges:
                continue
            target = j | (1 << e)
            candidate = _sum(potential[j], values[(j, e)])
            if target in potential and potential[target] != candidate:
                raise AssertionError("zero square curls gave inconsistent potential")
            potential[target] = candidate
    if len(potential) != len(ideals):
        raise AssertionError("potential did not reach every ideal")
    return ExactPrices(potential)


def strict_json(text: str):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key: {key}")
            result[key] = value
        return result

    def refuse_number(value):
        raise ValueError(f"expected integer JSON number: {value}")

    return json.loads(text, object_pairs_hook=unique,
                      parse_float=refuse_number, parse_constant=refuse_number)


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog='Input: {"predecessors":[0,0],"weights":'
               '[{"ideal":0,"event":0,"value":[1]}, ...]}; '
               'supply exactly one entry for every ideal cover.',
    )
    parser.add_argument("input", type=Path, help="JSON with predecessors and edge weights")
    args = parser.parse_args()
    payload = strict_json(args.input.read_text(encoding="utf-8"))
    weights: dict[Edge, Vector] = {}
    for item in payload["weights"]:
        edge = (item["ideal"], item["event"])
        if edge in weights:
            raise ValueError(f"duplicate edge {edge}")
        weights[edge] = tuple(item["value"])
    result = analyze_prices(payload["predecessors"], weights)
    if isinstance(result, ExactPrices):
        report = {"status": "EXACT", "potential": {str(j): v for j, v in result.potential.items()}}
    else:
        report = {"status": "CURL", **result.__dict__}
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()


"""Minimum adjacent-swap receipt for two admitted causal event schedules.

This checks the poset layer of Appendix P.16. The caller must separately
establish P.14's all-order native Source-25 admission criterion.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Sequence


@dataclass(frozen=True)
class Swap:
    ideal: int
    left: int
    right: int
    position: int


@dataclass(frozen=True)
class SwapReceipt:
    start_ideal: int
    end_ideal: int
    source: tuple[int, ...]
    target: tuple[int, ...]
    inversion_count: int
    swaps: tuple[Swap, ...]


def _validate_poset(predecessors: tuple[int, ...]) -> None:
    n = len(predecessors)
    if n > 20:
        raise ValueError("resource cap: at most 20 events")
    full = (1 << n) - 1
    for e, before in enumerate(predecessors):
        if type(before) is not int or before < 0 or before & ~full or before & (1 << e):
            raise ValueError("invalid predecessor mask")
    reached = 0
    while reached != full:
        choices = [
            e for e, before in enumerate(predecessors)
            if not reached & (1 << e) and before & ~reached == 0
        ]
        if not choices:
            raise ValueError("predecessors contain a cycle")
        reached |= 1 << choices[0]


def _validate_order(
    label: str, order: tuple[int, ...], before: tuple[int, ...], start: int, end: int
) -> None:
    if any(type(event) is not int for event in order):
        raise ValueError(f"{label} needs integer event identifiers")
    remaining = end & ~start
    if len(order) != remaining.bit_count() or set(order) != {
        e for e in range(len(before)) if remaining & (1 << e)
    }:
        raise ValueError(f"{label} is not a permutation of the interval events")
    current = start
    for e in order:
        if before[e] & ~current:
            raise ValueError(f"{label} executes event {e} before its predecessors")
        current |= 1 << e
    if current != end:
        raise AssertionError("validated interval order missed its endpoint")


def minimum_swap_receipt(
    predecessors: Sequence[int], start_ideal: int, end_ideal: int,
    source: Sequence[int], target: Sequence[int],
) -> SwapReceipt:
    """Construct a shortest swap path and give each diamond's prefix ideal."""
    before = tuple(predecessors)
    _validate_poset(before)
    full = (1 << len(before)) - 1
    if any(type(x) is not int or x < 0 or x & ~full for x in (start_ideal, end_ideal)):
        raise ValueError("invalid ideal bitmask")
    if start_ideal & ~end_ideal:
        raise ValueError("start ideal is not contained in end ideal")
    for name, ideal in (("start", start_ideal), ("end", end_ideal)):
        if any(ideal & (1 << e) and required & ~ideal
               for e, required in enumerate(before)):
            raise ValueError(f"{name} is not an order ideal")
    first, last = tuple(source), tuple(target)
    _validate_order("source", first, before, start_ideal, end_ideal)
    _validate_order("target", last, before, start_ideal, end_ideal)

    rank = {event: i for i, event in enumerate(last)}
    inversions = sum(
        rank[first[i]] > rank[first[j]]
        for i in range(len(first)) for j in range(i + 1, len(first))
    )
    current = list(first)
    swaps: list[Swap] = []
    for i, wanted in enumerate(last):
        position = current.index(wanted)
        while position > i:
            k = position - 1
            left, right = current[k], current[position]
            ideal = start_ideal
            for event in current[:k]:
                ideal |= 1 << event
            if (before[left] & ~ideal) or (before[right] & ~ideal):
                raise AssertionError("adjacent swap did not form an available-event diamond")
            swaps.append(Swap(ideal, left, right, k))
            current[k], current[position] = current[position], current[k]
            position = k
    if tuple(current) != last or len(swaps) != inversions:
        raise AssertionError("bubble certificate failed its inversion bound")
    return SwapReceipt(start_ideal, end_ideal, first, last, inversions, tuple(swaps))


def strict_json(text: str):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError(f"duplicate JSON key: {key}")
            result[key] = value
        return result

    def refuse_number(value):
        raise ValueError(f"expected integer JSON number: {value}")

    return json.loads(text, object_pairs_hook=unique,
                      parse_float=refuse_number, parse_constant=refuse_number)


def main() -> None:
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog='Input: {"predecessors":[0,0],"start_ideal":0,'
               '"end_ideal":3,"source":[0,1],"target":[1,0]}.',
    )
    parser.add_argument("input", type=Path, help="JSON causal schedule pair")
    args = parser.parse_args()
    payload = strict_json(args.input.read_text(encoding="utf-8"))
    result = minimum_swap_receipt(
        payload["predecessors"], payload["start_ideal"], payload["end_ideal"],
        payload["source"], payload["target"],
    )
    print(json.dumps({
        "status": "SWAP_RECEIPT",
        "start_ideal": result.start_ideal,
        "end_ideal": result.end_ideal,
        "source": result.source,
        "target": result.target,
        "inversion_count": result.inversion_count,
        "swaps": [swap.__dict__ for swap in result.swaps],
    }, sort_keys=True))


if __name__ == "__main__":
    main()


"""Inspect, snapshot or check WDP. A changed baseline never approves its own diff."""
from __future__ import annotations

import argparse
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "code"))

from paper_contract.audit import (  # noqa: E402
    AuditReport,
    PaperBaseline,
    compare,
    fingerprint,
    integrity_issues,
)
from paper_contract.inventory import BASELINE, worktree_snapshot  # noqa: E402
from paper_contract.models import ResearchPaper  # noqa: E402


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("command", choices=["inspect", "snapshot", "schema", "baseline", "check"])
    parser.add_argument("--paper-root", type=Path, default=ROOT)
    parser.add_argument("--repository", default="dbccpage/the_symbol_game")
    parser.add_argument("--output", type=Path)
    parser.add_argument("--trusted-baseline", type=Path, help="Required for check; obtain independently from the reviewed base commit")
    args = parser.parse_args(argv)
    try:
        if args.command == "schema":
            import json
            payload = json.dumps(ResearchPaper.model_json_schema(), indent=2) + "\n"
            status = 0
        else:
            paper = worktree_snapshot(args.paper_root, repository=args.repository)
            issues = integrity_issues(paper)
            if args.command == "check":
                if args.trusted_baseline is None:
                    parser.error("check requires --trusted-baseline; no automatic use of an edited local baseline")
                baseline = PaperBaseline.model_validate_json(args.trusted_baseline.read_bytes())
                report = compare(baseline, paper)
                candidate_baseline = args.paper_root / BASELINE
                if not candidate_baseline.is_file() or candidate_baseline.read_bytes() != args.trusted_baseline.read_bytes():
                    report = AuditReport(matches_baseline=False, changes=report.changes,
                                         issues=(*report.issues, "candidate baseline missing/changed relative to independently trusted baseline"))
                payload, status = report.model_dump_json(indent=2) + "\n", 0 if report.matches_baseline else 1
            elif args.command in {"baseline", "snapshot"}:
                if args.output is None:
                    parser.error("baseline/snapshot requires an explicit --output")
                if issues:
                    raise ValueError("refuse a baseline/snapshot with integrity issues: " + "; ".join(issues))
                obj = fingerprint(paper) if args.command == "baseline" else paper
                payload, status = obj.model_dump_json(indent=2) + "\n", 0
            else:
                import json
                payload = json.dumps({
                    "authority_effect": "None", "files": len(paper.artifacts()),
                    "sections": len(paper.manuscript.sections), "equations": len(paper.manuscript.equations),
                    "canonical_claims": sum(c.register_kind == "canonical" for c in paper.claim_ledger.records),
                    "supplement_claims": sum(c.register_kind != "canonical" for c in paper.claim_ledger.records),
                    "issues": issues,
                }, indent=2) + "\n"
                status = int(bool(issues))
        if args.output:
            args.output.write_text(payload, encoding="utf-8")
        else:
            print(payload, end="")
        return status
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print(f"paper contract refused: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())


"""Check the WDP contents and optionally export the manuscript as Markdown sections."""

from __future__ import annotations

import argparse
import os
import re
from pathlib import Path
from urllib.parse import urlsplit

import yaml

ROOT = Path(__file__).resolve().parents[1]
CONTENTS = ROOT / "contents.yaml"
CONTENTS_MD = ROOT / "CONTENTS.md"
SECTION_ID = re.compile(r"[a-z][a-z0-9-]*")
HTML_ANCHOR = re.compile(r'<a id="([^"]+)"></a>')
MARKDOWN_LINK = re.compile(r"(\]\()([^()\s]+)(\))")
SECTION_HEADING = re.compile(
    r"## (?:Chapter \d+[A-Z]? — |Appendix [A-Z](?: —|\.) |"
    r"Theorem map — local acceptance|Limitations & Explicit Nonclaims)"
    r"|### P\.\d+ "
)


def load_sections(manuscript: Path, entries: list[dict]) -> list[str]:
    lines = manuscript.read_bytes().decode("utf-8").splitlines(keepends=True)
    headings: dict[str, int] = {}
    for number, line in enumerate(lines):
        line = line.rstrip("\r\n")
        if line.startswith("#"):
            if line in headings and SECTION_HEADING.match(line):
                raise ValueError(f"Duplicate heading: {line}")
            headings[line] = number

    headings_in_contents = {entry["heading"] for entry in entries if "heading" in entry}
    headings_in_manuscript = {line for line in headings if SECTION_HEADING.match(line)}
    if headings_in_contents != headings_in_manuscript:
        changed = sorted(headings_in_contents ^ headings_in_manuscript)
        raise ValueError(f"Update the contents for these headings: {changed}")

    starts = [0]
    for entry in entries[1:]:
        heading = entry["heading"]
        start = headings[heading]
        declared_start = entry.get("starts_at")
        if declared_start:
            start = headings[declared_start]
            if start >= headings[heading]:
                raise ValueError(f"Expected a part heading before {heading}")
        elif start >= 2 and not lines[start - 1].strip() and HTML_ANCHOR.fullmatch(lines[start - 2].strip()):
            start -= 2
        if start <= starts[-1]:
            raise ValueError(f"Section out of manuscript order: {heading}")
        starts.append(start)
    starts.append(len(lines))
    return ["".join(lines[start:end]) for start, end in zip(starts, starts[1:])]


def relative_link(path: Path, parent: Path) -> str:
    return Path(os.path.relpath(path, parent)).as_posix()


def render_index(contents: dict, output: Path | None = None) -> str:
    manuscript = contents["manuscript"]
    source_link = manuscript if output is None else relative_link(ROOT / manuscript, output)
    yaml_link = "contents.yaml" if output is None else relative_link(CONTENTS, output)
    lines = [
        "# Witnessed Difference Programme contents",
        "",
        f"[Full manuscript]({source_link}) · [YAML contents]({yaml_link})",
        "",
    ]
    for group in contents["reading_order"]:
        lines.extend([f"## {group['title']}", "", group["summary"], ""])
        for entry in group["entries"]:
            link = f"{manuscript}#{entry['anchor']}" if output is None else f"{entry['id']}.md"
            lines.append(f"- [{entry['title']}]({link})")
        lines.append("")

    supplement = contents["supplement"]
    companion_link = supplement["source"] if output is None else f"{supplement['id']}.md"
    lines.extend([
        "## Companion paper and supporting material",
        "",
        f"- [{supplement['title']}]({companion_link}) — {supplement['summary']}",
    ])
    for item in contents["supporting_material"]:
        path = item["path"]
        if output is not None:
            path = relative_link(ROOT / path, output)
        lines.append(f"- [{item['title']}]({path}) — {item['summary']}")
    return "\n".join(lines) + "\n"


def rebase_links(text: str, source: Path, output: Path) -> str:
    def replace(match: re.Match) -> str:
        destination = match[2]
        if destination.startswith("#"):
            destination = relative_link(source, output) + destination
        elif not destination.startswith("/") and not urlsplit(destination).scheme:
            path, separator, fragment = destination.partition("#")
            destination = relative_link(source.parent / path, output) + separator + fragment
        return match[1] + destination + match[3]

    return MARKDOWN_LINK.sub(replace, text)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update-contents", action="store_true", help="refresh the linked Markdown contents")
    parser.add_argument("--output-dir", type=Path, help="write reading copies to a new directory")
    args = parser.parse_args()

    contents = yaml.safe_load(CONTENTS.read_text(encoding="utf-8"))
    manuscript = ROOT / contents["manuscript"]
    entries = [entry for group in contents["reading_order"] for entry in group["entries"]]
    supplement = contents["supplement"]
    identifiers = [entry["id"] for entry in entries] + [supplement["id"]]
    if len(set(identifiers)) != len(identifiers) or not all(SECTION_ID.fullmatch(i) for i in identifiers):
        raise ValueError("Contents identifiers must be unique lowercase slugs")
    supplement_source = ROOT / supplement["source"]
    if not supplement_source.is_file():
        raise ValueError(f"Missing companion manuscript: {supplement['source']}")
    for item in contents["supporting_material"]:
        if not (ROOT / item["path"]).exists():
            raise ValueError(f"Missing contents target: {item['path']}")

    sections = load_sections(manuscript, entries)
    index = render_index(contents)
    if args.update_contents:
        CONTENTS_MD.write_text(index, encoding="utf-8")
    elif CONTENTS_MD.read_text(encoding="utf-8") != index:
        raise ValueError("CONTENTS.md is out of date. Run again with --update-contents.")

    output = args.output_dir
    if output is not None:
        output = output.resolve()
        if output.exists():
            parser.error("--output-dir must name a new directory")
        sources = [(entry["id"], manuscript, section) for entry, section in zip(entries, sections, strict=True)]
        sources.append((supplement["id"], supplement_source, supplement_source.read_text(encoding="utf-8")))
        output.mkdir(parents=True)
        for section_id, source, section in sources:
            (output / f"{section_id}.md").write_text(rebase_links(section, source, output), encoding="utf-8", newline="")
        (output / "README.md").write_text(render_index(contents, output), encoding="utf-8")
        print(f"Exported {len(sources)} reading files to {output}")
    print(f"Checked {len(sections)} monograph sections and the WD2 supplement")


if __name__ == "__main__":
    main()


#!/usr/bin/env python3
"""Profile exact bit-length growth under projective coordinate scaling (homogeneous integer arithmetic).

Evaluates whether clearing denominators avoids Phase 1 common denominator swell.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import random
import sys
import time
from fractions import Fraction
from pathlib import Path

# Add code/ to sys.path
CODE_DIR = Path(__file__).resolve().parent.parent / "code"
if str(CODE_DIR) not in sys.path:
    sys.path.insert(0, str(CODE_DIR))

from witnessed_difference.cochains import FiniteComplex
from witnessed_difference.obstruction import (
    DEFAULT_PIVOT_BUDGET,
    d0_matrix,
    solve_standard_lp,
    verify_standard_lp,
)
from witnessed_difference.outcomes import Accepted


def max_matrix_bitlength(matrix: list[list[Fraction]]) -> int:
    max_b = 0
    for row in matrix:
        for val in row:
            if val != 0:
                max_b = max(max_b, val.numerator.bit_length(), val.denominator.bit_length())
    return max_b


def run_projective_profile(n: int, bit_len: int, seed: int = 42) -> dict:
    rng = random.Random(seed + n * 1000 + bit_len)
    vertices = tuple(f"v{i}" for i in range(n))
    edges = tuple((f"v{i}", f"v{j}") for i in range(n) for j in range(i + 1, n))
    comp = FiniteComplex(vertices, edges)
    m = len(edges)
    width = len(vertices)
    w = (Fraction(1),) * m

    cochain = [
        Fraction(rng.randint(-(1 << bit_len), 1 << bit_len), rng.randint(1, 1 << bit_len))
        for _ in edges
    ]
    d = d0_matrix(comp)

    # 1. Standard formulation
    rows_std = [
        list(row) + [-entry for entry in row] + [Fraction(int(i == k)) for k in range(m)]
        + [-Fraction(int(i == k)) for k in range(m)]
        for i, row in enumerate(d)
    ]
    costs = [Fraction(0)] * (2 * width) + list(w) + list(w)

    std_phase1_sum = sum((abs(x) for x in cochain), start=Fraction(0))
    std_phase1_bits = max(std_phase1_sum.numerator.bit_length(), std_phase1_sum.denominator.bit_length())

    # 2. Projective row-wise denominator clearing
    rows_proj = []
    cochain_proj = []
    for i in range(m):
        q_i = cochain[i].denominator
        rows_proj.append([q_i * val for val in rows_std[i]])
        cochain_proj.append(cochain[i].numerator)

    proj_phase1_sum = sum((abs(b.numerator) for b in cochain), start=0)
    proj_phase1_bits = proj_phase1_sum.bit_length()

    # Time and solve both
    t0_std = time.perf_counter()
    sol_std = solve_standard_lp(costs, rows_std, cochain, max_pivots=DEFAULT_PIVOT_BUDGET)
    t1_std = time.perf_counter()

    t0_proj = time.perf_counter()
    sol_proj = solve_standard_lp(costs, rows_proj, cochain_proj, max_pivots=DEFAULT_PIVOT_BUDGET)
    t1_proj = time.perf_counter()

    assert isinstance(sol_std, Accepted)
    assert isinstance(sol_proj, Accepted)
    assert verify_standard_lp(costs, rows_std, cochain, sol_std.value)
    assert verify_standard_lp(costs, rows_proj, cochain_proj, sol_proj.value)
    assert sol_std.value.value == sol_proj.value.value

    return {
        "n": n,
        "edges_m": m,
        "input_bits": bit_len,
        "std_phase1_bits": std_phase1_bits,
        "proj_phase1_bits": proj_phase1_bits,
        "reduction_factor": round(std_phase1_bits / max(1, proj_phase1_bits), 2),
        "std_pivots": sol_std.value.pivots,
        "proj_pivots": sol_proj.value.pivots,
        "std_time_sec": round(t1_std - t0_std, 4),
        "proj_time_sec": round(t1_proj - t0_proj, 4),
        "exact_match": True,
    }


def main():
    print("# Exact Projective Coordinate Scaling Bit-Length Growth Profile")
    print("AuthorityEffect: None.\n")

    test_configs = [
        (4, 16), (4, 32), (4, 64),
        (6, 16), (6, 32), (6, 64),
        (8, 16), (8, 32), (8, 64),
        (10, 16), (10, 32), (10, 64),
        (12, 16), (12, 32), (12, 64),
    ]

    print("| n | Edges (m) | Input Bits | Std Phase 1 Bits | Proj Phase 1 Bits | Reduction Factor | Std Pivots | Proj Pivots | Std Time (s) | Proj Time (s) |")
    print("|---|-----------|------------|------------------|-------------------|------------------|------------|-------------|--------------|---------------|")

    records = []
    for n, bits in test_configs:
        res = run_projective_profile(n, bits)
        records.append(res)
        print(
            f"| {res['n']:2d} | {res['edges_m']:9d} | {res['input_bits']:10d} | "
            f"{res['std_phase1_bits']:16d} | {res['proj_phase1_bits']:17d} | "
            f"{res['reduction_factor']:15.1f}x | {res['std_pivots']:10d} | "
            f"{res['proj_pivots']:11d} | {res['std_time_sec']:12.4f} | {res['proj_time_sec']:13.4f} |"
        )

    out_path = Path(__file__).resolve().parent.parent / "evidence" / "projective_scaling_profile.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(
            {
                "authority_effect": "None",
                "claim": "WDP-CH04-P04",
                "description": "Projective row-wise denominator clearing eliminates Phase 1 common denominator swell",
                "records": records,
            },
            f,
            indent=2,
        )
    print(f"\nProfile evidence written to: {out_path}")


if __name__ == "__main__":
    main()


#!/usr/bin/env python3
"""Deterministically (re)generate or verify the deposit checksum manifest.

AuthorityEffect: None. A hash match is not a proof of any mathematical claim;
it certifies only that the bytes on disk are the bytes that were hashed.
"""

from __future__ import annotations

import hashlib
import os
import stat
import sys
from pathlib import Path

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git",
    ".venv",
    "venv",
    "__pycache__",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
    ".ipynb_checkpoints",
    ".lake",
    ".hypothesis",
    "dist",
    "build",
    "htmlcov",
    "target",
    "node_modules",
    # Lake writes object code, IR and traces into the package's `buildDir`,
    # which `lean4/lakefile.lean` sets to "b". Those are build outputs, not
    # deposit members. `scratch/` is pytest's tmp area.
    "b",
    "scratch",
}
ROOT_SCOPED_DIRS = {"b", "build", "dist", "node_modules", "target"}
EXCLUDED_DIR_PATHS = (
    ROOT_SCOPED_DIRS
    | {f"lean4/{name}" for name in ROOT_SCOPED_DIRS}
    | {f"code/rust/{name}" for name in ROOT_SCOPED_DIRS}
    | {"code/coda_application/build", "code/coda_application/dist"}
)
EXCLUDED_SUFFIXES = {
    ".pyc",
    ".pyo",
    ".tmp",
    ".zip",
    ".aux",
    ".toc",
    ".out",
    ".synctex.gz",
    ".log",
}
EXCLUDED_NAMES = {
    ".coverage",
    "coverage.json",
    "coverage.xml",
    "mutation-results.xml",
    ".DS_Store",
    "Thumbs.db",
    "DEPOSIT_CHECKLIST.md",
    "STAGE_1_REPORT.md",
    "STAGE_2_REPORT.md",
    "paper_composition_manifest.json",
    "paper_composition_manifest.yaml",
    "paper_composition_receipt.json",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    out: list[Path] = []
    _regular(root, directory=True)
    for control in (root / MANIFEST_NAME, root / SUMS_NAME):
        if control.exists() or control.is_symlink():
            _regular(control)
    for directory, names, filenames in os.walk(root, onerror=_traversal_error, followlinks=False):
        current = Path(directory)
        kept = []
        for name in names:
            child = current / name
            _regular(child, directory=True)
            relative = child.relative_to(root).as_posix()
            if (
                name not in EXCLUDED_DIRS - ROOT_SCOPED_DIRS
                and relative not in EXCLUDED_DIR_PATHS
                and not name.endswith(".egg-info")
            ):
                kept.append(name)
        names[:] = kept
        for name in filenames:
            p = current / name
            _regular(p)
            if (p.relative_to(root).as_posix() not in {"witnessed_difference_programme.aux", "witnessed_difference_programme.toc", "witnessed_difference_programme.log"}
                    and any(p.name.endswith(suffix) for suffix in EXCLUDED_SUFFIXES)):
                continue
            if p.name in EXCLUDED_NAMES or p.name.startswith(".coverage"):
                continue
            # Only the root control files are excluded. Archived packages under
            # docs/ carry their own MANIFEST.sha256 and SHA256SUMS as payload.
            if current == root and name in (MANIFEST_NAME, SUMS_NAME):
                continue
            out.append(p)
    out.sort(key=lambda p: p.relative_to(root).as_posix().encode("utf-8"))
    return out


def _regular(path: Path, directory: bool = False) -> None:
    metadata = path.lstat()
    expected = stat.S_ISDIR if directory else stat.S_ISREG
    if not expected(metadata.st_mode) or getattr(metadata, "st_file_attributes", 0) & 0x400:
        raise ValueError(f"non-regular checksum entry: {path}")


def _traversal_error(error: OSError) -> None:
    raise ValueError(f"checksum traversal failed: {error}") from error


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def render(root: Path) -> str:
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    return "\n".join(lines) + "\n"


def render_sums(root: Path, manifest: Path) -> str:
    """SHA256SUMS = every deposit file, plus MANIFEST.sha256 itself."""
    lines = [f"{sha256_of(p)}  {p.relative_to(root).as_posix()}" for p in iter_files(root)]
    lines.append(f"{sha256_of(manifest)}  {MANIFEST_NAME}")
    lines.sort(key=lambda s: s.partition("  ")[2])
    return "\n".join(lines) + "\n"


def main(argv: list[str]) -> int:
    root = package_root()
    manifest = root / MANIFEST_NAME
    sums = root / SUMS_NAME
    fresh = render(root)
    if "--check" in argv:
        problems: list[str] = []
        if not manifest.is_file():
            problems.append(f"{MANIFEST_NAME} is missing from {root}")
        elif manifest.read_bytes().decode("utf-8") != fresh:
            problems.append(f"{MANIFEST_NAME} does not match tree")
        if not sums.is_file():
            problems.append(f"{SUMS_NAME} is missing from {root}")
        elif not problems:
            if sums.read_bytes().decode("utf-8") != render_sums(root, manifest):
                problems.append(f"{SUMS_NAME} does not match tree")
        for p in problems:
            print(f"FAIL: {p}")
        if problems:
            return 1
        n = fresh.count("\n")
        print(f"OK: {MANIFEST_NAME} ({n} files) and {SUMS_NAME} ({n + 1}) match the tree")
        return 0
    manifest.write_bytes(fresh.encode("utf-8"))
    sums.write_bytes(render_sums(root, manifest).encode("utf-8"))
    print(
        f"wrote {MANIFEST_NAME} ({fresh.count(chr(10))} entries) "
        f"and {SUMS_NAME} ({fresh.count(chr(10)) + 1} entries)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))


"""Compile the new core-only proof spine and verify source-bound axiom receipts.

This does not rebuild or change the historical Mathlib 202-declaration census.
The printed declarations are the selected audit surface of each complete source.
"""

from __future__ import annotations

import argparse
import hashlib
import os
import re
import shutil
import stat
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = (
    "RefinementFactorization",
    "BehavioralQuotient",
    "SemiringCoarseGraining",
    "ContextReflection",
    "RelationalRetention",
    "RetentionChoices",
    "FunctionalClassification",
    "SelfReferenceBridges",
    "ObserverDescent",
    "ReconstructionClassification",
    "RationalPhaseBoundary",
    "InstrumentRepeatability",
    "EmpiricalRepair",
    "LegacyObserverAdapters",
    "FiniteRouting",
    "ObserverAdapterCompleteness",
    "OriginalGenesisObserver",
    "PolicyObserverAdapter",
    "ProposalAdmissionBridge",
    "FoundationalBridges",
    "PrimitiveAdmissionFloor",
    "CochainTransport",
    "Source25PairTransport",
    "AdmissionCount",
    "PrimitiveContextFloor",
    "RootGaugeNormalization",
    "MarkedGaugeTransport",
    "ComplexTensorBalancing",
    "DyadicPresentation",
    "FaithfulRepresentation",
    "FiniteConstraintRepresentation",
    "CertifiedProgress",
    "BeliefGameQuotient",
    "ExactProgressQuotient",
    "LocalObservationCompletion",
    "TrotterObservableFiltering",
    "CARResponseWitness",
    "GenerativeHistoryCompression",
    "AdditiveTensorCompletion",
    "DaggerObserverPairing",
    "FiniteHermitianization",
    "CertifiedPreservers",
    "RationalUnitaryReachability",
    "ProjectiveFrameRigidity",
    "FiniteStateEffectReadout",
    "FiniteProcessComposition",
    "DistinctImageCompletion",
    "ToricSyndromeCorrespondence",
    "GuardedHistoryCoherence",
    "NativeFutureCompression",
)
ALLOWED_AXIOMS = frozenset({"Classical.choice", "Quot.sound", "propext"})


def regular(path: Path) -> bytes:
    for parent in path.parents:
        metadata = parent.lstat()
        if not stat.S_ISDIR(metadata.st_mode) or getattr(metadata, "st_file_attributes", 0) & 0x400:
            raise ValueError(f"non-regular proof directory: {parent}")
    metadata = path.lstat()
    if not stat.S_ISREG(metadata.st_mode) or getattr(metadata, "st_file_attributes", 0) & 0x400:
        raise ValueError(f"non-regular proof/control file: {path}")
    return path.read_bytes()


def receipt_for(name: str) -> Path:
    filename = re.sub(r"(?<!^)(?=[A-Z])", "_", name).lower() + "_axioms.txt"
    candidate = ROOT / "lean4" / "axioms" / filename
    if candidate.exists() or candidate.is_symlink():
        return candidate
    return ROOT / "lean4" / filename


def contains_admission(output: str) -> bool:
    return "sorryAx" in output or bool(re.search(r"declaration uses [`'‘]sorry[`'’]", output))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=shutil.which("lean"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if not args.lean:
        parser.error("provide the Lean 4.33.1 binary using --lean")
    sources = [ROOT / "lean4" / "WitnessedDifference" / f"{name}.lean" for name in MODULES]
    sources.extend(
        [
            ROOT / "lean4" / "WitnessedDifference" / "FiniteDerivations.lean",
            Path(__file__).absolute(),
        ]
    )
    source_snapshot = {path: hashlib.sha256(regular(path)).hexdigest() for path in sources}
    for name in MODULES:
        receipt = receipt_for(name)
        if not args.write or receipt.exists() or receipt.is_symlink():
            regular(receipt)
    version = subprocess.run(
        [args.lean, "--version"], check=True, text=True, capture_output=True
    ).stdout
    if "version 4.33.1" not in version:
        raise SystemExit("the standalone proof spine requires Lean 4.33.1")
    declarations = 0
    with tempfile.TemporaryDirectory(prefix="wdp-core-proofs-") as temporary:
        directory = Path(temporary)
        (directory / "WitnessedDifference").mkdir()
        environment = os.environ.copy()
        environment["LEAN_PATH"] = str(directory)
        for name in MODULES:
            source = ROOT / "lean4" / "WitnessedDifference" / f"{name}.lean"
            digest = source_snapshot[source]
            for attempt in range(5):
                result = subprocess.run(
                    [
                        args.lean,
                        "-o",
                        str(directory / "WitnessedDifference" / f"{name}.olean"),
                        f"WitnessedDifference/{name}.lean",
                    ],
                    cwd=ROOT / "lean4",
                    env=environment,
                    text=True,
                    capture_output=True,
                    check=False,
                )
                output = result.stdout + result.stderr
                if "failed to read file" in output and attempt < 4:
                    time.sleep(0.5)
                    continue
                break
            if result.returncode or contains_admission(output):
                raise SystemExit(f"{name}: proof compilation failed\n{output}")
            audit_lines = re.findall(
                r"'[^']+' (?:depends on axioms:|does not depend on any axioms)", output
            )
            if not audit_lines:
                raise SystemExit(f"{name}: no printed declaration audit")
            axioms = set()
            for group in re.findall(r"depends on axioms:\s*\[([^]]*)\]", output):
                axioms.update(x.strip() for x in group.split(",") if x.strip())
            if not axioms <= ALLOWED_AXIOMS:
                raise SystemExit(f"{name}: unexpected axioms {sorted(axioms - ALLOWED_AXIOMS)}")
            receipt = receipt_for(name)
            body = (
                f"Lean 4.33.1 standalone {name} selected declaration audit\n"
                f"Source SHA-256: {digest}\n"
                f"Declarations audited: {len(audit_lines)}\n"
                "Compilation exit code: 0\n"
                f"Axiom union: {', '.join(sorted(axioms)) or 'none'}\n\n{output}"
            )
            if args.write:
                receipt.write_text(body, encoding="utf-8", newline="\n")
            elif regular(receipt).decode("utf-8").replace("\r\n", "\n") != body:
                raise SystemExit(f"{receipt.relative_to(ROOT)} is absent or stale; run --write")
            declarations += len(audit_lines)
            print(f"{name}: {len(audit_lines)} selected declarations checked")
        aggregate = subprocess.run(
            [args.lean, "WitnessedDifference/FiniteDerivations.lean"],
            cwd=ROOT / "lean4",
            env=environment,
            text=True,
            capture_output=True,
            check=False,
        )
        if aggregate.returncode or contains_admission(aggregate.stdout + aggregate.stderr):
            raise SystemExit(f"finite import spine failed\n{aggregate.stdout}{aggregate.stderr}")
    if {path: hashlib.sha256(regular(path)).hexdigest() for path in sources} != source_snapshot:
        raise SystemExit("proof sources or verifier changed during compiler subprocesses")
    print(
        f"{len(MODULES)} core-only modules; {declarations} selected declarations; no admitted-proof diagnostics in the compiled modules"
    )


if __name__ == "__main__":
    main()


"""Build or independently replay exact finite guarded-schedule certificates.

The checker reconstructs every declared cell, verifies d*d=0, replays supplied
integer matrix operations without rank search, and compares all cells with a
direct all-word/all-refinement baseline. Native replay is separately configured
by an explicit binary, build receipt, and source root. AuthorityEffect: None.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import platform
import stat
import sys
from datetime import datetime, timezone
from pathlib import Path

PACKAGE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PACKAGE / "code"))
sys.path.insert(0, str(PACKAGE))

from guarded_schedule_topology.experiment import (  # noqa: E402
    build_certificate,
    check_certificate,
    encoded,
    read_certificate_data,
    source_hashes,
)
from guarded_schedule_topology.model import TopologyRefusal  # noqa: E402


def regular_path(path: Path, *, may_be_missing: bool = False) -> Path:
    path = path.absolute()
    for part in reversed((path, *path.parents)):
        if not part.exists() and not part.is_symlink():
            if may_be_missing:
                continue
            raise TopologyRefusal(f"missing input: {part}")
        info = part.lstat()
        if stat.S_ISLNK(info.st_mode):
            raise TopologyRefusal(f"linked artifact path: {part}")
        if (part == path and not stat.S_ISREG(info.st_mode)
                or part != path and not stat.S_ISDIR(info.st_mode)):
            raise TopologyRefusal(f"nonregular artifact path: {part}")
    return path


def check_output(path: Path, protected: list[Path]) -> None:
    path = regular_path(path, may_be_missing=True)
    for other in protected:
        if path.resolve() == other.resolve() or (path.exists() and other.exists() and path.samefile(other)):
            raise TopologyRefusal(f"output aliases a protected input: {other}")


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("build", "check"))
    parser.add_argument("--certificate", type=Path, required=True)
    parser.add_argument("--receipt", type=Path)
    parser.add_argument("--native-bin", type=Path)
    parser.add_argument("--native-build-receipt", type=Path)
    parser.add_argument("--source-root", type=Path)
    args = parser.parse_args(argv)
    try:
        native_args = (args.native_bin, args.native_build_receipt, args.source_root)
        if any(value is not None for value in native_args) and any(value is None for value in native_args):
            raise TopologyRefusal("native replay needs binary, build receipt, and source root together")
        before = source_hashes(PACKAGE)
        protected = [regular_path(PACKAGE / name) for name in before]
        owner = None
        if args.native_bin is not None:
            from scripts.check_causal_execution import NativeOwner
            owner = NativeOwner(*native_args)
            protected.extend([regular_path(args.native_bin), regular_path(args.native_build_receipt)])
            protected.extend(regular_path(args.source_root / name) for name in owner.build["sources"])
            protected.extend([PACKAGE / "code/causal_certificates/native/main.rs",
                              PACKAGE / "code/causal_certificates/native/build_native.py"])
        if args.mode == "build":
            check_output(args.certificate, protected)
        else:
            protected.append(regular_path(args.certificate))
        if args.receipt:
            check_output(args.receipt, [*protected, args.certificate])
        if args.mode == "build":
            certificate = build_certificate(PACKAGE)
            certificate_bytes = encoded(certificate) + b"\n"
        else:
            certificate, certificate_bytes = read_certificate_data(args.certificate)
        checked = check_certificate(PACKAGE, certificate)
        native = {"fresh_native_replay": False, "scope": "native replay was not requested"}
        if owner is not None:
            from guarded_schedule_topology.native import replay_native
            native = replay_native(owner)
        if source_hashes(PACKAGE) != before:
            raise TopologyRefusal("checker sources changed during verification")
        if args.mode == "build":
            check_output(args.certificate, protected)
            args.certificate.parent.mkdir(parents=True, exist_ok=True)
            args.certificate.write_bytes(certificate_bytes)
        elif read_certificate_data(args.certificate)[1] != certificate_bytes:
            raise TopologyRefusal("certificate input changed during verification")
        receipt = {"schema": "wdp-guarded-schedule-topology-validation-v1", "status": "PASS",
                   "authority_effect": "None", "utc": datetime.now(timezone.utc).isoformat(),
                   "python": platform.python_version(), "mode": args.mode, "sources": before,
                   "certificate_sha256": hashlib.sha256(certificate_bytes).hexdigest(),
                   "checks": checked, "native": native}
        if args.receipt:
            check_output(args.receipt, [*protected, args.certificate])
            args.receipt.parent.mkdir(parents=True, exist_ok=True)
            args.receipt.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n", encoding="utf-8")
        if source_hashes(PACKAGE) != before:
            raise TopologyRefusal("checker sources changed during artifact writing")
        if read_certificate_data(args.certificate)[1] != certificate_bytes:
            raise TopologyRefusal("certificate changed during artifact writing")
        if owner is not None:
            owner.verify_custody()
        print(json.dumps({"status": "PASS", "cases": len(checked["cases"]),
                          "fresh_native_replay": native["fresh_native_replay"],
                          "certificate_sha256": receipt["certificate_sha256"]}, sort_keys=True))
        return 0
    except (ValueError, TypeError, KeyError, IndexError, OSError, RecursionError) as error:
        print(f"REFUSED: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())


"""Verify the exact original observer corpus retained for offline review.

A source digest verifies custody, not a mathematical adapter theorem. The
separate source-family index records lexical review cues, not a proof that a
finite table implements an arbitrary history function or operator gauge.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import stat
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SHA256 = re.compile(r"[0-9a-f]{64}")


def regular(path: Path) -> bytes:
    path = path.absolute()
    for parent in path.parents:
        info = parent.lstat()
        if not stat.S_ISDIR(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise ValueError(f"non-regular source directory: {parent}")
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
        raise ValueError(f"non-regular source file: {path}")
    return path.read_bytes()


def verify(root: Path = ROOT) -> dict[str, object]:
    provenance = json.loads(regular(root / "source_provenance.json").decode("utf-8"))
    inv_path = root / "docs" / "01_substantiated" / "legacy_observer_inventory.json"
    if not inv_path.exists():
        inv_path = root / "docs" / "legacy_observer_inventory.json"
    inventory = json.loads(regular(inv_path).decode("utf-8"))
    originals = provenance["files"]
    observed = inventory["original_files"]
    if len(observed) != len(originals):
        raise ValueError("original observer inventory count differs from provenance")
    paths: set[str] = set()
    total = 0
    lines = []
    for recorded, recovery in zip(originals, observed, strict=True):
        digest = recorded["sha256"]
        path = recorded["path"]
        size = recorded["bytes"]
        if not isinstance(digest, str) or SHA256.fullmatch(digest) is None:
            raise ValueError("invalid original source SHA-256")
        if not isinstance(path, str) or path in paths:
            raise ValueError("invalid or duplicate original source path")
        if type(size) is not int or size < 0:
            raise ValueError("invalid original byte count")
        paths.add(path)
        if recovery["recorded_path"] != path or recovery["recorded_sha256"] != digest:
            raise ValueError(f"original inventory identity drift: {path}")
        member = root / "docs" / "03_deletion_and_archive" / "source_archive" / "coda_original_source_snapshot" / f"{digest}.txt"
        if not member.exists() and not member.is_symlink():
            member = root / "docs" / "source_archive" / "coda_original_source_snapshot" / f"{digest}.txt"
        if member.is_symlink():
            raise ValueError(f"source archive member must be a regular file: {path}")
        data = regular(member)
        if len(data) != size or hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"source archive bytes differ from provenance: {path}")
        total += size
        lines.append((path, f"{path}\t{digest}\t{size}"))
    aggregate = hashlib.sha256("\n".join(line for _, line in sorted(lines)).encode()).hexdigest()
    snapshot = provenance["snapshot"]
    if (len(originals), total, aggregate) != (
        snapshot["file_count"], snapshot["total_bytes"], snapshot["sha256"]
    ):
        raise ValueError("original snapshot aggregate differs from provenance")
    families = inventory["identified_families"]
    genesis = [family for family in families if family["family"] == "six-component genesis"]
    if len(genesis) != 1 or genesis[0]["fields"] != ["M", "U", "p", "rho", "G", "T"]:
        raise ValueError("original Genesis six must retain its actual source vocabulary")
    expected = {
        ("original", "original44", item["path"]): (item["sha256"], item["bytes"])
        for item in originals
    }
    for block in provenance["absorbed_snapshots"]:
        expected.update({
            ("absorbed", block["id"], item["path"]): (item["sha256"], item["bytes"])
            for item in block["files"]
        })
    indexed = {}
    for item in inventory["source_family_index"]:
        key = (item["source_scope"], item["source_id"], item["recorded_path"])
        if key in indexed:
            raise ValueError("duplicate source-family index occurrence")
        indexed[key] = item
    if indexed.keys() != expected.keys() or any(
        (indexed[key]["recorded_sha256"], indexed[key]["bytes"]) != value
        for key, value in expected.items()
    ):
        raise ValueError("source-family index is not bound to every recorded occurrence")
    reviewed = {}
    for item in inventory["semantic_family_review"]:
        key = (item["source_scope"], item["source_id"], item["recorded_path"])
        if key in reviewed or key not in indexed:
            raise ValueError("duplicate or unknown semantic review occurrence")
        if item["recorded_sha256"] != indexed[key]["recorded_sha256"]:
            raise ValueError("semantic review is not bound to its source bytes")
        if item["reviewed_cue_lines"] != [cue["line"] for cue in indexed[key]["definition_cues"]]:
            raise ValueError("semantic review does not cover its indexed definition cues")
        reviewed[key] = item
    cue_records = {key for key, item in indexed.items() if item["definition_cues"]}
    if reviewed.keys() != cue_records:
        raise ValueError("semantic review must cover every indexed cue record")
    return {
        "status": "PASS", "authority_effect": "None", "original_files_checked": len(originals),
        "total_bytes": total, "snapshot_sha256": aggregate,
        "source_occurrences_indexed": len(indexed), "cue_records_reviewed": len(reviewed),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    print(json.dumps(verify(args.root), indent=2))


if __name__ == "__main__":
    main()


"""Build and replay the finite certificate refinement at explicit runtime paths.

The output directory retains exact generated obligations and command logs. PASS
means the scoped checks below ran on the bound inputs, not full crate, compiler,
serializer, solver-semantics or publication certification.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
from dataclasses import replace
from itertools import product
from pathlib import Path

PAPER = Path(__file__).resolve().parents[1]
ROOT = next(p for p in PAPER.parents if (p / "lean4/lakefile.lean").is_file())
sys.path.insert(0, str(PAPER / "code"))


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def subsets(items):
    return [tuple(x for x, keep in zip(items, mask) if keep)
            for mask in product((False, True), repeat=len(items))]


def verify(lake: Path, rustc: Path, out: Path) -> dict:
    if not __debug__:
        raise RuntimeError("optimized Python is not supported for verification")

    from witnessed_difference.reasoning import (
        Proof,
        ProofStep,
        Rule,
        Theory,
        graph_theory,
        solve,
    )
    from witnessed_difference.reasoning_refinement import (
        graph_module,
        proof_module,
        replay_in_lean,
    )

    if sys.version_info[:2] != (3, 12):
        raise RuntimeError("paper verification requires Python 3.12")
    out.mkdir(parents=True, exist_ok=True)
    lean = ROOT / "lean4"
    native = ROOT / "omega_engine/crates_rs"
    sources = [Path(__file__), PAPER / "code/witnessed_difference/reasoning.py",
               PAPER / "code/witnessed_difference/reasoning_refinement.py",
               lean / "lakefile.lean", lean / "lean-toolchain",
               *sorted((lean / "research_programs/wdp_reasoning").glob("*.lean")),
               native / "omega_wdp/src/witnessed_reasoning.rs",
               native / "omega_wdp/src/witnessed_reasoning_replay.rs",
               native / "omega_wdp/src/examples/witnessed_reasoning_replay.rs",
               native / "tests/omega_wdp/witnessed_reasoning.rs",
               native / "tests/omega_wdp/witnessed_reasoning_replay.rs"]
    bindings = {str(p.relative_to(ROOT)).replace("\\", "/"): sha(p) for p in sources}
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1", PYTHONIOENCODING="utf-8")
    env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]
    env["LEAN_PATH"] = str(lean / ".lake/build/lib/lean")
    lean_binary = lake.parent / ("lean.exe" if os.name == "nt" else "lean")
    checks = []

    def run(label, command, *, cwd=ROOT, reject=False, timeout=300):
        result = subprocess.run([str(x) for x in command], cwd=cwd, env=env,
                                capture_output=True, text=True, encoding="utf-8", timeout=timeout)
        output = result.stdout + result.stderr
        log = out / (label + ".log")
        log.write_bytes(output.encode("utf-8"))
        checks.append({"id": label, "command": [str(x) for x in command],
                       "cwd": str(cwd), "exit_code": result.returncode,
                       "expected_rejection": reject, "output_sha256": sha(log)})
        print(label, result.returncode, flush=True)
        if reject:
            assert result.returncode != 0 and "decide" in output and "error:" in output, output
        else:
            assert result.returncode == 0 and "warning:" not in output, output[-5000:]
        return output

    def kernel(label, source, *, reject=False, expected=1):
        path = out / (label + ".lean")
        path.write_bytes(source.encode("utf-8"))
        output = run(label, [lean_binary, path], cwd=lean, reject=reject)
        if not reject:
            rows = re.findall(r"'[^']+\.result' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", output)
            assert len(rows) == expected, (label, len(rows), expected, output[-1000:])
            assert all(not row or set(row.split(", ")) <= {"propext", "Quot.sound"} for row in rows)
        checks[-1]["source_sha256"] = sha(path)
        checks[-1]["theorems_checked"] = 0 if reject else expected

    run("lean-version", [lean_binary, "--version"])
    run("lean-build", [lake, "build", "WdpReasoning"], cwd=lean)
    audit = run("axioms", [lake, "env", "lean", "research_programs/wdp_reasoning/RefinementAxioms.lean"], cwd=lean)
    rows = re.findall(r"depends on axioms: \[([^]]*)\]", audit)
    assert len(rows) == 17 and all(set(row.split(", ")) <= {"propext", "Quot.sound"} for row in rows)

    corpus = []
    all_rules = tuple(Rule(p, q) for p in subsets((0, 1)) for q in (0, 1))
    cases = 0
    for rules in subsets(all_rules):
        for facts in subsets((0, 1)):
            task = Theory(("a", "b"), frozenset(facts), rules)
            models = [v for v in product((False, True), repeat=2)
                      if all(v[a] for a in facts) and
                      all(not all(v[a] for a in r.premises) or v[r.conclusion] for r in rules)]
            for goal in (0, 1):
                result = solve(task, goal)
                assert isinstance(result, Proof) == all(v[goal] for v in models)
                corpus.append(proof_module(task, goal, result, case_index=cases).split("\n", 1)[1])
                cases += 1
    assert cases == 2048
    for start in range(0, cases, 128):
        batch = corpus[start:start + 128]
        kernel("python-two-atom-" + str(start), "import ExecutableReasoning\n" +
               "\n".join(batch), expected=len(batch))

    graphs = ["import ExecutableReasoning\n"]
    graph_cases = 0
    for edges in subsets(tuple(product((0, 1), repeat=2))):
        for start, goal in product((0, 1), repeat=2):
            nodes = ("a", "b")
            result = solve(graph_theory(nodes, edges, start), goal)
            graphs.append(graph_module(nodes, edges, start, goal, result,
                                       case_index=graph_cases).split("\n", 1)[1])
            graph_cases += 1
    assert graph_cases == 64
    kernel("python-all-two-vertex-graphs", "\n".join(graphs), expected=graph_cases)

    task = Theory(('<>\n#eval panic! "data" λ🦀', "b", "c"), frozenset({0}), (Rule((0,), 1),))
    proof = solve(task, 1)
    model = solve(task, 2)
    kernel("python-unicode", proof_module(task, 1, proof))
    mutations = {
        "forward": (task, 1, replace(proof, steps=(proof.steps[0], ProofStep(1, 0, (1,))))),
        "missing-premise": (task, 1, replace(proof, steps=(proof.steps[0], ProofStep(1, 0, ())))),
        "forged-fact": (task, 1, replace(proof, steps=(ProofStep(1, None),))),
        "empty": (task, 1, replace(proof, steps=())),
        "rule-index": (task, 1, replace(proof, steps=(proof.steps[0], ProofStep(1, 99, (0,))))),
        "wrong-goal": (task, 2, proof),
        "carrier": (task, 1, replace(proof, steps=(ProofStep(99, None),))),
        "closure": (task, 2, replace(model, true_atoms=frozenset({0}))),
        "model-goal": (task, 2, replace(model, true_atoms=frozenset({0, 1, 2}))),
        "model-facts": (task, 2, replace(model, true_atoms=frozenset())),
    }
    for label, (t, goal, result) in mutations.items():
        kernel("python-reject-" + label, proof_module(t, goal, result), reject=True)
    live = replay_in_lean(task, 1, proof, lean_binary=lean_binary, lean_root=lean, temp_parent=out)
    assert live.status == "KERNEL_ACCEPTED" and live.judgment == "derivable", live
    live_log = out / "python-live-adapter.log"
    live_log.write_bytes(live.output.encode("utf-8"))
    checks.append({"id": "python-live-adapter", "status": live.status,
                   "judgment": live.judgment, "source_sha256": live.source_sha256,
                   "theory_digest": live.theory_digest, "goal": live.goal,
                   "output_sha256": sha(live_log)})

    run("rust-version", [rustc, "--version"])
    wrapper = out / "selected_native.rs"
    wrapper.write_bytes((
        '#[path = '+json.dumps(str(native / "omega_wdp/src/witnessed_reasoning.rs"))+']\n'
        'pub mod witnessed_reasoning;\n'
        '#[path = '+json.dumps(str(native / "omega_wdp/src/witnessed_reasoning_replay.rs"))+']\n'
        'pub mod witnessed_reasoning_replay;\n').encode("utf-8"))
    run("rust-module", [rustc, "--edition=2021", "--crate-type=lib", "--crate-name=omega_wdp",
                        wrapper, "--out-dir", out])
    extern = "omega_wdp=" + str(out / "libomega_wdp.rlib")
    suffix = ".exe" if os.name == "nt" else ""
    for target in ("witnessed_reasoning", "witnessed_reasoning_replay"):
        binary = out / (target + "_tests" + suffix)
        run("rust-build-" + target, [rustc, "--edition=2021", "--test",
            native / ("tests/omega_wdp/" + target + ".rs"), "--extern", extern, "-o", binary])
        output = run("rust-test-" + target, [binary])
        assert "2 passed; 0 failed" in output
    emitter = out / ("native_replay" + suffix)
    run("rust-emitter-build", [rustc, "--edition=2021",
        native / "omega_wdp/src/examples/witnessed_reasoning_replay.rs", "--extern", extern, "-o", emitter])
    native_out = out / "native-corpus"
    native_out.mkdir(exist_ok=True)
    run("rust-emitter", [emitter, native_out])
    native_cases = sorted(native_out.glob("*.lean"))
    assert len(native_cases) == 11
    for path in native_cases:
        kernel("native-" + path.stem, path.read_text(encoding="utf-8"), reject=path.stem.startswith("reject_"))
    assert bindings == {p: sha(ROOT / p) for p in bindings}, "source changed during verification"
    receipt = {"schema": "wdp-executable-refinement-v1", "authority_effect": "None",
               "status": "SCOPED_PASS", "base_commit": subprocess.check_output(
                   ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip(),
               "python": {"executable": sys.executable, "version": sys.version},
               "input_bindings": bindings, "checks": checks,
               "python_kernel_cases": cases, "graph_kernel_cases": graph_cases,
               "python_mutation_refusals": len(mutations), "native_kernel_cases": len(native_cases),
               "formal_declarations": 17,
               "limits": ["Lean executable checker refinement is proved for arbitrary finite inputs",
                          "Python/Rust serializers and source semantics are tested, not formally verified",
                          "Foreign solver termination and completeness are not formally refined here",
                          "Selected Rust modules only; no full crate or historical Mathlib build",
                          "Toolchain/runtime and compiler trust remain explicit; no publication or authority claim"]}
    (out / "refinement-verification.json").write_bytes((json.dumps(receipt, indent=2)+"\n").encode("utf-8"))
    return receipt


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake", required=True, type=Path)
    parser.add_argument("--rustc", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    result = verify(args.lake.resolve(), args.rustc.resolve(), args.output.resolve())
    print(result["status"], "17 formal declarations; 2048 Horn and 64 graph kernel cases; 11 native cases")


if __name__ == "__main__":
    main()


"""Verify the source snapshot manifest's canonical aggregate and optional bytes."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "source_provenance.json"
SHA256 = re.compile(r"[0-9a-f]{64}")
SHA1 = re.compile(r"[0-9a-f]{40}")


def _safe_relative(value: object, label: str) -> str:
    if not isinstance(value, str):
        raise ValueError(f"{label} must be a string")
    pure = PurePosixPath(value)
    if (
        not value
        or not pure.parts
        or "\\" in value
        or pure.is_absolute()
        or ".." in pure.parts
    ):
        raise ValueError(f"invalid {label}: {value!r}")
    return value


class _PathClaims:
    """Paths claimed so far, compared as a case-insensitive filesystem would see them.

    ``./code/a.py``, ``code//a.py``, and ``Code/A.py`` all name ``code/a.py``, and a
    file may not share a name with a directory that another path needs.
    """

    def __init__(self) -> None:
        self.files: set[str] = set()
        self.directories: set[str] = set()

    def claim(self, path: str) -> None:
        folded = tuple(part.casefold() for part in PurePosixPath(path).parts)
        key = "/".join(folded)
        ancestors = {"/".join(folded[:index]) for index in range(1, len(folded))}
        if key in self.files or key in self.directories or ancestors & self.files:
            raise ValueError(f"duplicate or case-colliding path: {path!r}")
        self.files.add(key)
        self.directories |= ancestors


def _file_item(item: object, label: str) -> dict[str, object]:
    if not isinstance(item, dict) or not {"path", "bytes", "sha256"} <= set(item):
        raise ValueError(f"{label} entry needs path, bytes, and sha256")
    return item


def _canonical_lines(files: list[dict[str, object]]) -> bytes:
    rows = [
        f"{item['path']}\t{item['sha256']}\t{item['bytes']}"
        for item in sorted(files, key=lambda item: str(item["path"]))
    ]
    return "\n".join(rows).encode("utf-8")


def verify(
    source_root: Path | None = None, absorbed_repo: Path | None = None
) -> dict[str, object]:
    payload = json.loads(MANIFEST.read_text(encoding="utf-8"))
    files = payload["files"]
    snapshot = payload["snapshot"]
    paths: set[str] = set()
    claims = _PathClaims()
    for item in files:
        item = _file_item(item, "provenance")
        path = _safe_relative(item["path"], "provenance path")
        if path in paths:
            raise ValueError(f"duplicate provenance path: {path!r}")
        paths.add(path)
        claims.claim(path)
        if type(item["bytes"]) is not int or item["bytes"] < 0:
            raise ValueError(f"invalid byte count for {path}")
        if not isinstance(item["sha256"], str) or SHA256.fullmatch(item["sha256"]) is None:
            raise ValueError(f"invalid lowercase SHA-256 for {path}")

    custody = payload.get("durable_custody")
    if not isinstance(custody, dict):
        raise ValueError("durable custody declaration is required")
    uncommitted_paths = custody.get("uncommitted_source_paths")
    if not isinstance(uncommitted_paths, list):
        raise ValueError("durable custody needs an uncommitted source-path list")
    uncommitted = {
        _safe_relative(path, "uncommitted source path")
        for path in uncommitted_paths
    }
    if len(uncommitted) != len(uncommitted_paths):
        raise ValueError("duplicate uncommitted source path")
    if custody.get("uncommitted_file_count") != len(uncommitted):
        raise ValueError("durable custody uncommitted-file count drift")
    if not uncommitted <= paths:
        raise ValueError("uncommitted source path is absent from the provenance file list")

    archived_paths: set[str] = set()
    for item in files:
        path = str(item["path"])
        archived_value = item.get("archived_path")
        if path not in uncommitted:
            if archived_value is not None:
                raise ValueError(f"unexpected archive for tracked source: {path}")
            continue
        archived = _safe_relative(archived_value, "archived path")
        if archived in archived_paths:
            raise ValueError(f"duplicate archived path: {archived!r}")
        archived_paths.add(archived)
        archive_candidate = ROOT / archived
        if archive_candidate.is_symlink():
            raise ValueError(f"archived path must not be a symlink: {archived}")
        archive_path = archive_candidate.resolve()
        try:
            archive_path.relative_to(ROOT.resolve())
        except ValueError:
            raise ValueError(f"archived path escapes package root: {archived}") from None
        data = archive_path.read_bytes()
        if len(data) != item["bytes"] or hashlib.sha256(data).hexdigest() != item["sha256"]:
            raise ValueError(f"archived source byte drift: {path}")

    aggregate = hashlib.sha256(_canonical_lines(files)).hexdigest()
    total_bytes = sum(int(item["bytes"]) for item in files)
    if len(files) != snapshot["file_count"]:
        raise ValueError("source provenance file-count drift")
    if total_bytes != snapshot["total_bytes"]:
        raise ValueError("source provenance byte-count drift")
    if aggregate != snapshot["sha256"]:
        raise ValueError("source provenance aggregate drift")

    checked_source = False
    if source_root is not None:
        checked_source = True
        base = source_root.resolve()
        for item in files:
            path = (base / str(item["path"])).resolve()
            try:
                path.relative_to(base)
            except ValueError:
                raise ValueError(f"source path escapes root: {item['path']}") from None
            data = path.read_bytes()
            if len(data) != item["bytes"] or hashlib.sha256(data).hexdigest() != item["sha256"]:
                raise ValueError(f"source byte drift: {item['path']}")

    absorbed = []
    identifiers: set[object] = set()
    for block in payload.get("absorbed_snapshots", []):
        identifier = block.get("id") if isinstance(block, dict) else None
        if identifier in identifiers:
            raise ValueError(f"duplicate absorbed snapshot id: {identifier!r}")
        identifiers.add(identifier)
        absorbed.append(_verify_absorbed(block, claims, absorbed_repo))

    return {
        "absorbed_snapshots": absorbed,
        "archived_files_checked": len(archived_paths),
        "archived_uncommitted_bytes_complete": len(archived_paths) == len(uncommitted),
        "authority_effect": "None",
        "file_count": len(files),
        "sha256": aggregate,
        "source_bytes_checked": checked_source,
        "status": "PASS",
        "total_bytes": total_bytes,
    }


def _verify_absorbed(
    block: object, claims: _PathClaims, absorbed_repo: Path | None
) -> dict[str, object]:
    """Check one absorbed sibling-package snapshot; its paths may not reuse earlier paths.

    The live check reads committed blobs at the recorded commit, because working
    trees may apply end-of-line conversion (for example ``*.bat eol=crlf``).
    """

    if not isinstance(block, dict):
        raise ValueError("absorbed snapshot must be an object")
    identifier = block.get("id")
    checkout = block.get("source_checkout")
    snapshot = block.get("snapshot")
    files = block.get("files")
    if not isinstance(identifier, str) or not identifier:
        raise ValueError("absorbed snapshot needs a nonempty id")
    if (
        not isinstance(checkout, dict)
        or SHA1.fullmatch(str(checkout.get("commit", ""))) is None
        or not isinstance(checkout.get("series_path"), str)
    ):
        raise ValueError(f"absorbed snapshot {identifier} needs a series path and a full commit")
    if not isinstance(snapshot, dict) or not isinstance(files, list) or not files:
        raise ValueError(f"absorbed snapshot {identifier} needs a snapshot and files")
    for item in files:
        item = _file_item(item, f"absorbed snapshot {identifier}")
        path = _safe_relative(item["path"], "absorbed path")
        claims.claim(path)
        if type(item["bytes"]) is not int or item["bytes"] < 0:
            raise ValueError(f"invalid byte count for {path}")
        if not isinstance(item["sha256"], str) or SHA256.fullmatch(item["sha256"]) is None:
            raise ValueError(f"invalid lowercase SHA-256 for {path}")
    aggregate = hashlib.sha256(_canonical_lines(files)).hexdigest()
    total_bytes = sum(int(item["bytes"]) for item in files)
    if (
        len(files) != snapshot.get("file_count")
        or total_bytes != snapshot.get("total_bytes")
        or aggregate != snapshot.get("sha256")
    ):
        raise ValueError(f"absorbed snapshot {identifier} aggregate drift")
    checked = False
    if absorbed_repo is not None:
        checked = True
        prefix = str(checkout["series_path"]).rstrip("/")
        for item in files:
            spec = f"{checkout['commit']}:{prefix}/{item['path']}"
            blob = subprocess.run(
                ["git", "-C", str(absorbed_repo), "cat-file", "blob", spec],
                capture_output=True,
                check=False,
            )
            if blob.returncode != 0:
                raise ValueError(f"absorbed source blob unavailable: {item['path']}")
            data = blob.stdout
            if len(data) != item["bytes"] or hashlib.sha256(data).hexdigest() != item["sha256"]:
                raise ValueError(f"absorbed source byte drift: {item['path']}")
    return {
        "file_count": len(files),
        "id": identifier,
        "sha256": aggregate,
        "source_bytes_checked": checked,
        "total_bytes": total_bytes,
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--source-root", type=Path)
    parser.add_argument(
        "--absorbed-repo",
        type=Path,
        help="git checkout holding the recorded commit, for a live check of absorbed blobs",
    )
    args = parser.parse_args()
    try:
        result = verify(args.source_root, args.absorbed_repo)
    except (OSError, UnicodeError, json.JSONDecodeError, ValueError) as error:
        raise SystemExit(f"source provenance verification failed: {error}") from error
    print(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
# Custody evidence only; AuthorityEffect: None.


"""Replay the native sparse-transport CLI and hostile certificates.

This script orchestrates Rust execution. It implements no chain arithmetic,
contraction, functional or certificate checker.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import platform
import subprocess
import tempfile
from pathlib import Path


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def invoke(binary: Path, arguments: list[str], expected: int) -> dict:
    command = [str(binary), *arguments]
    result = subprocess.run(command, capture_output=True, text=True, timeout=60, check=False)
    if result.returncode != expected:
        raise RuntimeError(f"{command}: exit {result.returncode}, expected {expected}: {result.stderr}")
    report = json.loads(result.stdout if expected == 0 else result.stderr)
    required = "PASS" if expected == 0 else "REFUSED"
    if report.get("status") != required or report.get("authority_effect") != "None":
        raise RuntimeError(f"wrong native outcome for {command}: {report}")
    return {"command": command, "exit_code": result.returncode, "report": report}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    binary_before = digest(binary)
    paper = Path(__file__).resolve().parents[1]
    root = next(path for path in paper.parents if (path / "omega_engine/crates_rs/Cargo.toml").is_file())
    paths = [
        "omega_engine/crates_rs/omega_homology/src/permutohedral.rs",
        "omega_engine/crates_rs/omega_homology/src/finite_poset.rs",
        "omega_engine/crates_rs/omega_wdp/src/guarded_chain_transport.rs",
        "omega_engine/crates_rs/omega_wdp/src/guarded_chain_transport/sparse.rs",
        "omega_engine/crates_rs/omega_wdp/src/examples/sparse_guarded_transport.rs",
        str(Path(__file__).resolve().relative_to(root)),
    ]
    before = {name: digest(root / name) for name in paths}
    positive: list[dict] = []
    hostile: list[dict] = []
    retained = None
    with tempfile.TemporaryDirectory(prefix="wdp-sparse-replay-") as temporary:
        directory = Path(temporary)
        for n in (4, 8, 16, 32, 64, 128):
            for degree in range(3):
                path = directory / f"n{n}_q{degree}.json"
                proposed = invoke(binary, ["demo", str(n), str(degree), "--certificate-out", str(path)], 0)
                checked = invoke(binary, ["verify", str(n), str(degree), "--certificate", str(path)], 0)
                if proposed["report"]["ambient_enumeration"] is not False:
                    raise RuntimeError("wrong proposal mode")
                if checked["report"]["transport_constructor_called"] is not False:
                    raise RuntimeError("independent checker called the constructor")
                positive.append({"pairs": n, "degree": degree, "proposal": proposed,
                                 "independent_check": checked, "certificate_sha256": digest(path)})
                if n == 32 and degree == 2:
                    retained = json.loads(path.read_text(encoding="utf-8"))
        if retained is None:
            raise RuntimeError("missing required retained case")
        mutations = []
        bad = copy.deepcopy(retained)
        bad["filling"][0]["coefficient"] *= -1
        mutations.append(("reversed_filling_sign", bad))
        bad = copy.deepcopy(retained)
        bad["filling"] = []
        mutations.append(("missing_filling", bad))
        bad = copy.deepcopy(retained)
        bad["filling"].append(copy.deepcopy(bad["filling"][0]))
        mutations.append(("duplicate_term", bad))
        bad = copy.deepcopy(retained)
        bad["filling"][0]["coefficient"] = True
        mutations.append(("boolean_coefficient", bad))
        bad = copy.deepcopy(retained)
        bad["filling"][0]["cell"][0][0] = 999
        mutations.append(("invalid_label", bad))
        bad = copy.deepcopy(retained)
        bad["cycle"][0]["coefficient"] *= -1
        mutations.append(("changed_problem", bad))
        bad = copy.deepcopy(retained)
        bad["capacity"] = 2
        mutations.append(("changed_capacity", bad))
        bad = copy.deepcopy(retained)
        bad["degree"] = 2.0
        mutations.append(("floating_degree", bad))
        bad = copy.deepcopy(retained)
        bad["verified"] = True
        mutations.append(("supplied_verification_flag", bad))
        for name, candidate in mutations:
            path = directory / f"hostile_{name}.json"
            path.write_text(json.dumps(candidate), encoding="utf-8")
            hostile.append({"mutation": name, **invoke(binary, ["verify", "32", "2", "--certificate", str(path)], 2)})
    after = {name: digest(root / name) for name in paths}
    if before != after:
        raise RuntimeError("source bytes changed during native replay")
    if binary_before != digest(binary):
        raise RuntimeError("native executable bytes changed during replay")
    output = {
        "schema_version": 1, "status": "PASS", "authority_effect": "None",
        "scope": "Native V2 sparse filling fixtures and independent checker; no full-complex enumeration or universal benchmark claim.",
        "python_version": platform.python_version(), "binary": str(binary),
        "binary_sha256": binary_before, "binary_stable_across_replay": True,
        "source_sha256": after,
        "positive_cases": positive, "hostile_cases": hostile,
        "retained_certificate_n32_q2": retained,
        "positive_count": len(positive), "hostile_count": len(hostile),
        "baseline_scope": "Known one-cell fillers; a direct checker is a favorable baseline and no search speedup is inferred.",
    }
    # Exclusive creation refuses existing files and aliases (including links
    # to the checked binary or source); the receipt cannot overwrite its inputs.
    with args.output.open("x", encoding="utf-8") as stream:
        stream.write(json.dumps(output, indent=2) + "\n")
    print(json.dumps({"status": "PASS", "positive": len(positive), "hostile": len(hostile), "output": str(args.output)}))


if __name__ == "__main__":
    main()


