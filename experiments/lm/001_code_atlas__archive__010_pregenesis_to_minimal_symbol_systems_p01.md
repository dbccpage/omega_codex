# code bundle for atlas/archive/010_pregenesis_to_minimal_symbol_systems

Part 1. Unique sources: 57.

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/deposit_paths.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/deposit_paths.py`
- sha256: `c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892`
- words: 402
- also_byte_identical:
  - `atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/code/deposit_paths.py`
  - `atlas/archive/030_genesis/code/deposit_paths.py`
  - `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/code/deposit_paths.py`
  - `atlas/archive/070_pea/130_constraint_level_regulation_via_multi_channel_obstruction_diagnostics/code/deposit_paths.py`
  - `atlas/archive/070_pea/140_observer_robust_control_of_obstruction_diagnostics/code/deposit_paths.py`
  - `atlas/archive/070_pea/150_operator_proposal_layer_for_finite_l1_obstruction_systems/code/deposit_paths.py`
  - `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/deposit_paths.py`
  - `atlas/archive/quantum_like_files/mub6/code/deposit_paths.py`

```python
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
    def traversal_error(error: OSError) -> None:
        raise error

    for directory, dirs, names in os.walk(root, followlinks=False, onerror=traversal_error):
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

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/generate_figures.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/generate_figures.py`
- sha256: `711de782fe4362ed304b23e2df065d6c8c43fd8e862a76324c6cd6f6ea5b0573`
- words: 203

```python
"""Draw the two finite graph examples; no empirical or convergence claim."""
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont


def generate() -> None:
    target = Path(__file__).resolve().parents[1] / "public_export"
    target.mkdir(exist_ok=True)
    image = Image.new("RGB", (1400, 560), "white")
    draw = ImageDraw.Draw(image)
    font = ImageFont.load_default(size=28)
    title_font = ImageFont.load_default(size=34)
    draw.text((45, 25), "Declared graph extensions and homology", font=title_font, fill="black")
    draw.text((45, 90), "Two isolated vertices", font=font, fill="black")
    draw.text((750, 90), "Triangle with an attached face", font=font, fill="black")
    for x, label in ((100, "a"), (460, "b")):
        draw.ellipse((x-15, 225, x+15, 255), fill="#315d8a")
        draw.text((x-8, 270), label, font=font, fill="black")
    draw.line((120, 240, 440, 240), fill="#bf602a", width=5)
    draw.polygon(((440, 240), (423, 230), (423, 250)), fill="#bf602a")
    draw.text((150, 190), "added edge e", font=font, fill="#bf602a")
    vertices = ((810, 315), (1260, 315), (1035, 155))
    draw.polygon(vertices, fill="#e4edf4", outline="#315d8a", width=5)
    for (x, y), label in zip(vertices, "abc", strict=True):
        draw.ellipse((x-12, y-12, x+12, y+12), fill="#315d8a")
        draw.text((x-8, y+18), label, font=font, fill="black")
    draw.text((985, 245), "face f", font=font, fill="black")
    draw.text((45, 380), "H0 rank: 2 to 1; boundary(e) = b - a", font=font, fill="black")
    draw.text((750, 380), "H1 rank: 1 to 0; boundary(f) = cycle", font=font, fill="black")
    draw.text((45, 465), "Exact finite examples. Killing the old class prevents a chain-map retraction fixing it.",
              font=font, fill="black")
    image.save(target / "graph_extensions.png")
    print("Generated graph_extensions.png: the manuscript's declared finite examples")


if __name__ == "__main__":
    generate()

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/preservation.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/preservation.py`
- sha256: `0d86547b7f3d30e96fe8a804b8af1081404d8170971143c74865ffca681d2512`
- words: 1691

```python
"""Exact finite models of the consolidated paper's preservation contracts."""
from __future__ import annotations

from collections.abc import Hashable, Iterable, Sequence
from fractions import Fraction
from itertools import product
from typing import TypeVar

R = TypeVar("R", bound=Hashable)
S = TypeVar("S")


def report_factor(reports: Sequence[R], answers: Sequence[S]) -> dict[R, S] | None:
    """Return the unique answer table on the listed report image, or refuse."""
    if len(reports) != len(answers):
        raise ValueError("one report and answer are required per history")
    factor: dict[R, S] = {}
    for report, answer in zip(reports, answers, strict=True):
        if report in factor and factor[report] != answer:
            return None
        factor[report] = answer
    return factor


def demand_step(active: Iterable[int], discharged: Iterable[int], births: Iterable[int]) -> frozenset[int]:
    w, d, b = map(frozenset, (active, discharged, births))
    if not d <= w:
        raise ValueError("discharged demands must be active")
    residual = w - d
    if b & residual:
        raise ValueError("births must be disjoint from surviving demands")
    return residual | b


def refine(reports: Sequence[int], tags: Sequence[int]) -> tuple[tuple[int, int], ...]:
    if len(reports) != len(tags):
        raise ValueError("one tag is required per report")
    return tuple(zip(reports, tags, strict=True))


def boundary(vertices: int, edges: Sequence[tuple[int, int]], coefficients: Sequence[int]) -> tuple[int, ...]:
    """Integer graph boundary, with loops and repeated edges retained."""
    if vertices < 0 or len(edges) != len(coefficients):
        raise ValueError("invalid graph dimensions")
    result = [0] * vertices
    for (src, dst), weight in zip(edges, coefficients, strict=True):
        if not 0 <= src < vertices or not 0 <= dst < vertices:
            raise ValueError("edge endpoint outside vertex carrier")
        result[src] -= weight
        result[dst] += weight
    return tuple(result)


def component_labels(vertices: int, edges: Sequence[tuple[int, int]]) -> tuple[int, ...]:
    """Minimum vertex in each undirected component; loops and repeats retained."""
    boundary(vertices, edges, [0] * len(edges))  # Validate the same carrier.
    parent = list(range(vertices))

    def root(x: int) -> int:
        while parent[x] != x:
            x = parent[x]
        return x

    for a, b in edges:
        ra, rb = root(a), root(b)
        parent[max(ra, rb)] = min(ra, rb)
    return tuple(root(x) for x in range(vertices))


def components(vertices: int, edges: Sequence[tuple[int, int]]) -> int:
    return len(set(component_labels(vertices, edges)))


def component_totals(vertices: int, edges: Sequence[tuple[int, int]],
                     coefficients: Sequence[int]) -> tuple[tuple[int, int], ...]:
    """Component coordinates of an integral zero-chain, ordered by minimum vertex."""
    if len(coefficients) != vertices:
        raise ValueError("one coefficient required per vertex")
    labels = component_labels(vertices, edges)
    totals: dict[int, int] = {}
    for label, weight in zip(labels, coefficients, strict=True):
        totals[label] = totals.get(label, 0) + weight
    return tuple(sorted(totals.items()))


def rational_rank(matrix: Sequence[Sequence[int | Fraction]], columns: int) -> int:
    """Exact row reduction; columns is explicit even for an empty matrix."""
    if columns < 0 or any(len(row) != columns for row in matrix):
        raise ValueError("ragged matrix")
    rows = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    for column in range(columns):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        scale = rows[rank][column]
        rows[rank] = [x / scale for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank:
                multiplier = rows[i][column]
                rows[i] = [x - multiplier * y for x, y in zip(rows[i], rows[rank], strict=True)]
        rank += 1
    return rank


def graph_homology_ranks(vertices: int, edges: Sequence[tuple[int, int]]) -> tuple[int, int]:
    boundary(vertices, edges, [0] * len(edges))  # Validate even an empty edge list.
    columns = [boundary(vertices, edges, [int(i == j) for i in range(len(edges))])
               for j in range(len(edges))]
    matrix = [[column[i] for column in columns] for i in range(vertices)]
    rank = rational_rank(matrix, len(edges))
    return vertices - rank, len(edges) - rank


def encode(word: str) -> str:
    if any(letter not in "ab" for letter in word):
        raise ValueError("the declared source alphabet is {a,b}")
    return "".join("0" if letter == "a" else "00" for letter in word)


def chsh(values: Sequence[int]) -> tuple[int, int]:
    if len(values) != 4:
        raise ValueError("four correlations required")
    a, b, c, d = values
    return a + b + c - d, a + b - c + d


def cyclic_representative(modulus: int, value: int) -> int:
    """Canonical class in Z/(modulus Z); modulus zero retains the integer."""
    return value if modulus == 0 else value % abs(modulus)


def triangle_h1_class(filled: bool, coefficients: Sequence[int]) -> int:
    """Integral H1 coordinate; refuse a chain with nonzero graph boundary."""
    if len(coefficients) != 3:
        raise ValueError("one coefficient per oriented triangle edge required")
    if any(boundary(3, [(0, 1), (1, 2), (2, 0)], coefficients)):
        raise ValueError("homology class requires a cycle")
    return 0 if filled else coefficients[0]


def triangle_coboundary(coefficients: Sequence[int]) -> int:
    """Evaluate an edge cochain on the oriented boundary of one attached face."""
    if len(coefficients) != 3:
        raise ValueError("one cochain coefficient per oriented triangle edge required")
    return sum(coefficients)


def triangle_degree_class(modulus: int, coefficients: Sequence[int]) -> int:
    return cyclic_representative(modulus, triangle_h1_class(False, coefficients))


def bell_pair_distribution(negative: bool) -> tuple[Fraction, ...]:
    """Exact probabilities ordered (++,+-,-+,--), for correlation +1 or -1."""
    return tuple(Fraction(int((a != b) == negative), 2)
                 for a, b in ((False, False), (False, True), (True, False), (True, True)))


def decimal_encode(word: str) -> str:
    """Four binary bits per ASCII decimal digit; concatenation is preserved."""
    if any(letter not in "0123456789" for letter in word):
        raise ValueError("ASCII decimal digits required")
    return "".join(format(int(letter), "04b") for letter in word)


def decimal_decode(bits: str) -> str:
    if len(bits) % 4 or any(bit not in "01" for bit in bits):
        raise ValueError("complete four-bit blocks required")
    digits = [int(bits[i:i+4], 2) for i in range(0, len(bits), 4)]
    if any(digit >= 10 for digit in digits):
        raise ValueError("binary block outside decimal image")
    return "".join(map(str, digits))


def recover_word(word: str, old_alphabet: str = "ab") -> str | None:
    return word if all(letter in old_alphabet for letter in word) else None


def erase_word(word: str, old_alphabet: str = "ab") -> str:
    return "".join(letter for letter in word if letter in old_alphabet)


def rename_word(mapping: Sequence[int], word: Sequence[int]) -> tuple[int, ...]:
    if any(not 0 <= letter < len(mapping) for letter in word):
        raise ValueError("source letter outside mapping carrier")
    return tuple(mapping[letter] for letter in word)


def reverse_trace(trace: Sequence[tuple[int, bool, int]]) -> tuple[tuple[int, bool, int], ...]:
    return tuple((last, not direction, first) for first, direction, last in reversed(trace))


def free_reduce(word: str) -> str:
    """Canonical free-group word; capitals denote inverse generators."""
    if any(letter not in "abAB" for letter in word):
        raise ValueError("signed alphabet {a,b,A,B} required")
    stack: list[str] = []
    for letter in word:
        if stack and stack[-1] == letter.swapcase():
            stack.pop()
        else:
            stack.append(letter)
    return "".join(stack)


def bell_mixture(weights: Sequence[int]) -> tuple[Fraction, ...]:
    """Exact joint-model correlations in Boolean lexicographic assignment order."""
    if len(weights) != 16 or any(w < 0 for w in weights) or sum(weights) == 0:
        raise ValueError("sixteen nonnegative masses with positive total required")
    correlations = [Fraction(0) for _ in range(4)]
    for weight, assignment in zip(weights, product((1, -1), repeat=4), strict=True):
        a0, a1, b0, b1 = assignment
        for i, value in enumerate((a0*b0, a0*b1, a1*b0, a1*b1)):
            correlations[i] += Fraction(weight*value, sum(weights))
    c00, c01, c10, c11 = correlations
    return (*correlations, c00+c01-c10+c11)


def protocol(line: str) -> str:
    """Version 1 tab-separated finite replay. Malformed records are refused.

    Bounds: at most 8 vertices/histories, 16 edges, integer magnitude 1,000,000;
    demand masks range over a declared carrier of at most 8 elements.
    """
    fields = line.split("\t")

    def numbers(field: str) -> list[int]:
        pieces = [] if field == "" else field.split(",")
        values = [int(x) for x in pieces]
        if any(str(x) != piece for x, piece in zip(values, pieces, strict=True)):
            raise ValueError("noncanonical decimal spelling")
        if any(abs(x) > 1_000_000 for x in values):
            raise ValueError("integer outside replay bound")
        return values

    def natural(field: str) -> int:
        value = int(field)
        if value < 0 or str(value) != field:
            raise ValueError("noncanonical natural spelling")
        return value

    try:
        match fields:
            case ["v1", "factor", rs, ss]:
                reports, answers = numbers(rs), numbers(ss)
                if len(reports) > 8:
                    raise ValueError("history budget")
                return str(int(report_factor(reports, answers) is not None))
            case ["v1", "demand", ns, ws, ds, bs]:
                n, w, d, b = map(natural, (ns, ws, ds, bs))
                if not 0 <= n <= 8 or any(not 0 <= mask < 2**n for mask in (w, d, b)):
                    raise ValueError("mask outside carrier")
                sets = [{x for x in range(n) if mask & (1 << x)} for mask in (w, d, b)]
                return str(len(demand_step(*sets)))
            case ["v1", "boundary", ns, es, cs]:
                n, endpoints, coefficients = natural(ns), numbers(es), numbers(cs)
                if not 0 <= n <= 8 or len(endpoints) % 2 or len(coefficients) > 16:
                    raise ValueError("graph budget")
                edges = list(zip(endpoints[::2], endpoints[1::2], strict=True))
                return ",".join(map(str, boundary(n, edges, coefficients)))
            case ["v1", "components", ns, es, cs]:
                n, endpoints, coefficients = natural(ns), numbers(es), numbers(cs)
                if n > 8 or len(endpoints) % 2 or len(endpoints) > 32:
                    raise ValueError("graph budget")
                edges = list(zip(endpoints[::2], endpoints[1::2], strict=True))
                totals = component_totals(n, edges, coefficients)
                return ",".join(str(value) for pair in totals for value in pair)
            case ["v1", "cyclic", values]:
                parsed = numbers(values)
                if len(parsed) != 2:
                    raise ValueError("modulus and representative required")
                return str(cyclic_representative(*parsed))
            case ["v1", "triangle", fs, values]:
                filled = natural(fs)
                if filled > 1:
                    raise ValueError("filled flag is 0 or 1")
                return str(triangle_h1_class(bool(filled), numbers(values)))
            case ["v1", "cochain", values]:
                return str(triangle_coboundary(numbers(values)))
            case ["v1", "triangle_degree", values]:
                parsed = numbers(values)
                if len(parsed) != 4:
                    raise ValueError("degree and three triangle coefficients required")
                return str(triangle_degree_class(parsed[0], parsed[1:]))
            case ["v1", "bellpair", flag]:
                negative = natural(flag)
                if negative > 1:
                    raise ValueError("correlation flag is 0 or 1")
                probabilities = bell_pair_distribution(bool(negative))
                return ",".join(str(int(2*p)) for p in probabilities)
            case ["v1", "decimal", word]:
                if len(word) > 16:
                    raise ValueError("decimal word budget")
                return decimal_encode(word)
            case ["v1", "decimal_decode", bits]:
                if len(bits) > 64:
                    raise ValueError("binary word budget")
                return decimal_decode(bits)
            case ["v1", operation, word] if operation in ("recover", "erase"):
                if len(word) > 64 or any(letter not in "abc" for letter in word):
                    raise ValueError("declared alphabet or word budget")
                if operation == "erase":
                    return erase_word(word)
                recovered = recover_word(word)
                return "NON_DESCENT" if recovered is None else recovered
            case ["v1", "rename", ms, ws]:
                mapping, letters = numbers(ms), numbers(ws)
                if len(mapping) > 8 or len(letters) > 64:
                    raise ValueError("rename carrier or word budget")
                return ",".join(map(str, rename_word(mapping, letters)))
            case ["v1", "trace", values]:
                parsed = numbers(values)
                if len(parsed) % 3 or len(parsed) > 48:
                    raise ValueError("trace arity or edge budget")
                triples = list(zip(parsed[::3], parsed[1::3], parsed[2::3], strict=True))
                if any(direction not in (0, 1) for _, direction, _ in triples):
                    raise ValueError("arrow flag is 0 or 1")
                trace = [(a, bool(direction), b) for a, direction, b in triples]
                reversed_edges = reverse_trace(trace)
                return ",".join(str(value) for a, direction, b in reversed_edges
                                for value in (a, int(direction), b))
            case ["v1", "code", word]:
                if len(word) > 64:
                    raise ValueError("word budget")
                return encode(word)
            case ["v1", "freeword", word]:
                if len(word) > 64:
                    raise ValueError("free-word budget")
                return free_reduce(word)
            case ["v1", "bellmix", values]:
                return ",".join(map(str, bell_mixture(numbers(values))))
            case ["v1", "chsh", values]:
                return ",".join(map(str, chsh(numbers(values))))
            case _:
                raise ValueError("unknown version, operation or arity")
    except (ValueError, OverflowError):
        return "REFUSE"

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/reproduce.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/reproduce.py`
- sha256: `93c9f3d695579d6ec1d0d72848be233c359467e3202a297abcf5ab6fbb29176b`
- words: 564

```python
"""Replay one explicit finite population, optionally through fresh Lean and Rust."""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import os
import subprocess
import tempfile
from pathlib import Path

from preservation import protocol

ROOT = Path(__file__).resolve().parents[1]


def csv(values) -> str:
    return ",".join(map(str, values))


def records() -> list[str]:
    result = []
    for size in range(5):
        for reports in itertools.product(range(3), repeat=size):
            for answers in itertools.product(range(2), repeat=size):
                result.append(f"v1\tfactor\t{csv(reports)}\t{csv(answers)}")
    for n in range(5):
        for w, d, b in itertools.product(range(2**n), repeat=3):
            result.append(f"v1\tdemand\t{n}\t{w}\t{d}\t{b}")
    for n in range(1, 5):
        for a, b, weight in itertools.product(range(n), range(n), range(-2, 3)):
            result.append(f"v1\tboundary\t{n}\t{a},{b}\t{weight}")
    for weights in itertools.product(range(-2, 3), repeat=3):
        result.append(f"v1\tboundary\t3\t0,1,1,2,2,0\t{csv(weights)}")
    for size in range(7):
        for word in itertools.product("ab", repeat=size):
            result.append("v1\tcode\t"+"".join(word))
    for values in itertools.product((-1, 0, 1), repeat=4):
        result.append("v1\tchsh\t"+csv(values))
    result.extend(["v2\tcode\ta", "v1\tcode\tc", "v1\tfactor\t0\t", "v1\tboundary\t0\t\t",
        "v1\tboundary\t1\t0,1\t1", "v1\tboundary\t2\t0\t1", "v1\tdemand\t9\t0\t0\t0",
        "v1\tdemand\t2\t-1\t0\t0", "v1\tchsh\t1000001,0,0,0", "v1\tcode\t"+"a"*65,
        "v1\tfactor\t00\t0", "v1\tfactor\t+1\t1", "v1\tfactor\t-0\t0",
        "v1\tfactor\t١\t1", "v1\tdemand\t02\t0\t0\t0", "v1\tboundary\t+2\t\t"])
    for modulus, value in itertools.product(range(-8, 9), range(-32, 33)):
        result.append(f"v1\tcyclic\t{modulus},{value}")
    result.extend(["v1\tcyclic\t0,-1000000", "v1\tcyclic\t1000000,-1000000",
        "v1\tcyclic\t-1000000,-999999", "v1\tcyclic\t-1,1000000",
        "v1\tcyclic\t2", "v1\tcyclic\t2,1,0", "v1\tcyclic\t02,1",
        "v1\tcyclic\t٢,1", "v1\tcyclic\t2,1000001", "v1\tcyclic\t2,-1000001",
        "v1\tcyclic\t-0,1", "v1\tcyclic\t2,+1"])
    for n in range(4):
        possible = list(itertools.product(range(n), repeat=2))
        for length in range(3):
            for edges in itertools.product(possible, repeat=length):
                endpoints = csv(value for edge in edges for value in edge)
                for chain in itertools.product((-1, 0, 1), repeat=n):
                    result.append(f"v1\tcomponents\t{n}\t{endpoints}\t{csv(chain)}")
    result.extend(["v1\tcomponents\t3\t0,1,1,2,2,0\t-2,1,1",
        "v1\tcomponents\t4\t3,2,2,0,3,2,1,1\t2,-1,3,-2",
        "v1\tcomponents\t8\t0,7\t1000000,0,0,0,0,0,0,1000000",
        "v1\tcomponents\t2\t0,2\t1,1", "v1\tcomponents\t2\t0\t1,1",
        "v1\tcomponents\t2\t\t1", "v1\tcomponents\t9\t\t",
        "v1\tcomponents\t02\t\t1,1", "v1\tcomponents\t2\t-1,0\t1,1",
        "v1\tcomponents\t1\t\t1000001",
        "v1\tcomponents\t1\t"+csv([0]*34)+"\t0"])
    for filled in (0, 1):
        for chain in itertools.product(range(-5, 6), repeat=3):
            result.append(f"v1\ttriangle\t{filled}\t{csv(chain)}")
        for k in (-1_000_000, 1_000_000):
            result.append(f"v1\ttriangle\t{filled}\t{k},{k},{k}")
    result.extend(["v1\ttriangle\t2\t1,1,1", "v1\ttriangle\t01\t1,1,1",
        "v1\ttriangle\t-1\t1,1,1", "v1\ttriangle\t0\t1,1",
        "v1\ttriangle\t0\t1,1,1,1", "v1\ttriangle\t0\t01,1,1",
        "v1\ttriangle\t0\t1000001,1000001,1000001"])
    for cochain in itertools.product(range(-5, 6), repeat=3):
        result.append("v1\tcochain\t"+csv(cochain))
    result.extend(["v1\tcochain\t1000000,1000000,1000000", "v1\tcochain\t1,2",
        "v1\tcochain\t1,2,1000001", "v1\tcochain\t1,2,03"])
    result.extend(["v1\tbellpair\t0", "v1\tbellpair\t1", "v1\tbellpair\t2",
        "v1\tbellpair\t01", "v1\tbellpair\t-1", "v1\tbellpair\t+1",
        "v1\tbellpair\t١", "v1\tbellpair\t"])
    for size in range(4):
        for word in itertools.product("0123456789", repeat=size):
            result.append("v1\tdecimal\t"+"".join(word))
    for size in range(9):
        for bits in itertools.product("01", repeat=size):
            result.append("v1\tdecimal_decode\t"+"".join(bits))
    for size in range(6):
        for word in itertools.product("abc", repeat=size):
            for operation in ("recover", "erase"):
                result.append(f"v1\t{operation}\t"+"".join(word))
    for size in range(4):
        for mapping in itertools.product(range(3), repeat=size):
            for length in range(4):
                for word in itertools.product(range(size), repeat=length):
                    result.append(f"v1\trename\t{csv(mapping)}\t{csv(word)}")
    possible_edges = list(itertools.product(range(2), (0, 1), range(2)))
    for length in range(3):
        for trace in itertools.product(possible_edges, repeat=length):
            result.append("v1\ttrace\t"+csv(value for edge in trace for value in edge))
    result.extend(["v1\tdecimal\t١", "v1\tdecimal\t"+"0"*17,
        "v1\tdecimal\t9999999999999999", "v1\tdecimal_decode\t0020",
        "v1\tdecimal_decode\t"+"0"*65, "v1\trecover\td", "v1\terase\t"+"a"*65,
        "v1\trename\t1,2\t2", "v1\trename\t1,2\t-1", "v1\ttrace\t0,2,1",
        "v1\ttrace\t0,1", "v1\ttrace\t0,01,1", "v1\ttrace\t"+csv([0]*51)])
    for size in range(7):
        for word in itertools.product("abAB", repeat=size):
            result.append("v1\tfreeword\t"+"".join(word))
    result.extend(["v1\tfreeword\tc", "v1\tfreeword\t"+"a"*65,
        "v1\tfreeword\tá", "v1\tfreeword\t"+"aA"*32,
        "v1\tfreeword\t"+"abAB"*16])
    for first, second in itertools.product(range(16), repeat=2):
        for a, b in itertools.product((1, 2, 1_000_000), repeat=2):
            weights = [0]*16
            weights[first] = a
            weights[second] = b
            result.append("v1\tbellmix\t"+csv(weights))
    for selected in itertools.combinations(range(16), 3):
        weights = [int(i in selected) for i in range(16)]
        result.append("v1\tbellmix\t"+csv(weights))
    result.extend(["v1\tbellmix\t"+csv([1]*16), "v1\tbellmix\t"+csv([0]*16),
        "v1\tbellmix\t"+csv([-1]+[1]*15), "v1\tbellmix\t"+csv([1]*15),
        "v1\tbellmix\t"+csv([1]*17), "v1\tbellmix\t"+csv([1_000_001]+[1]*15),
        "v1\tbellmix\t01,"+csv([1]*15)])
    for degree in range(-4, 5):
        for chain in itertools.product(range(-4, 5), repeat=3):
            result.append(f"v1\ttriangle_degree\t{degree},"+csv(chain))
    result.extend(["v1\ttriangle_degree\t0,-1000000,-1000000,-1000000",
        "v1\ttriangle_degree\t-1000000,999999,999999,999999",
        "v1\ttriangle_degree\t2,1,1", "v1\ttriangle_degree\t2,1,1,1,1",
        "v1\ttriangle_degree\t02,1,1,1", "v1\ttriangle_degree\t٢,1,1,1",
        "v1\ttriangle_degree\t2,1000001,1000001,1000001"])
    return result


def reproduce(native: bool = False) -> dict:
    population = records()
    expected = [protocol(record) for record in population]
    source = "\n".join(population) + "\n"
    receipt = dict(schema="pre_mssn.replay.v1", records=len(population),
        refused=expected.count("REFUSE"), input_sha256=hashlib.sha256(source.encode()).hexdigest(),
        output_sha256=hashlib.sha256(("\n".join(expected)+"\n").encode()).hexdigest(),
        authority_effect="None", native_executions=[])
    if native:
        environment = dict(os.environ)
        environment["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.33.0"
        commands = [
            (["cargo", "run", "--quiet", "--offline", "--manifest-path", "code/rust/Cargo.toml"], ROOT),
            (["lake", "env", "lean", "--run", "Replay.lean"], ROOT / "lean4"),
        ]
        with tempfile.TemporaryDirectory(prefix="pre-mssn-rust-") as build:
            environment["CARGO_TARGET_DIR"] = build
            tests = subprocess.run(["cargo", "test", "--offline", "--manifest-path", "code/rust/Cargo.toml"],
                cwd=ROOT, env=environment, text=True, encoding="utf-8", capture_output=True, timeout=300, check=True)
            receipt["rust_tests_stdout"] = tests.stdout
            for command, directory in commands:
                run = subprocess.run(command, cwd=directory, env=environment, input=source,
                                     text=True, encoding="utf-8", capture_output=True, timeout=300, check=True)
                actual = run.stdout.splitlines()
                if actual != expected:
                    for i, (left, right) in enumerate(itertools.zip_longest(actual, expected)):
                        if left != right:
                            raise ValueError(f"{command[0]} divergence at record {i}: {population[i]!r}; {left!r} != {right!r}")
                receipt["native_executions"].append(dict(command=command, compared=len(actual), status="PASS"))
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true")
    print(json.dumps(reproduce(parser.parse_args().native), indent=2))

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/verify_package.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/verify_package.py`
- sha256: `865e77ab8c6cbd68e5f80d45fc02cc0e7c7b5d1095a2cabbd1ce7dc5963ddf0f`
- words: 259

```python
"""Verify source custody, local manuscript references and grammar controls."""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

from grammar.check_grammars import Grammar

ROOT = Path(__file__).resolve().parents[1]


def verify_sources(root: Path = ROOT) -> int:
    manifest = json.loads((root / "manifests/imported_sources.json").read_text(encoding="utf-8"))
    if manifest["source_commit"] != "d1d2f034198a72b730320a69691e63351557c019":
        raise ValueError("unexpected source revision")
    seen = set()
    for row in manifest["files"]:
        relative = row["path"]
        path = (root / relative).resolve()
        path.relative_to(root.resolve())
        if relative in seen or path.is_symlink():
            raise ValueError("duplicate or symbolic source")
        seen.add(relative)
        data = path.read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if len(data) != row["bytes"] or hashlib.sha256(data).hexdigest() != row["sha256"] or blob != row["git_blob_sha1"]:
            raise ValueError("source bytes changed: " + relative)
        if row["source_commit"] != manifest["source_commit"]:
            raise ValueError("mixed source revisions")
    return len(seen)


def verify_references(root: Path = ROOT) -> int:
    text = (root / "paper.md").read_text(encoding="utf-8")
    if re.search(r"(?i)\bpaper\s*00[012]\b|WDP Paper Trio", text):
        raise ValueError("retired paper-series label in manuscript")
    if "<div align=\"center\">2026-10-09</div>\n<div align=\"center\">Version 1.0.0</div>" not in text:
        raise ValueError("date and centered version block missing")
    links = re.findall(r"\]\(([^)]+)\)", text)
    for target in links:
        if "://" in target or target.startswith("#"):
            continue
        path = (root / target.split("#", 1)[0]).resolve()
        path.relative_to(root.resolve())
        if not path.is_file():
            raise ValueError("broken manuscript reference: " + target)
    return len(links)


def verify_grammars(root: Path = ROOT) -> dict[str, int]:
    counts = {}
    for name in ("pre_genesis", "sn", "mssn"):
        directory = root / "code/grammar"
        grammar = Grammar((directory / f"{name}.ebnf").read_text(encoding="utf-8"))
        cases = json.loads((directory / f"{name}_conformance_cases.json").read_text(encoding="utf-8"))
        for case in cases:
            actual = grammar.accepts(case["start"], case["text"])
            if actual != case["accept"]:
                raise ValueError(f"grammar divergence: {name}/{case['id']}")
        counts[name] = len(cases)
    return counts


def main() -> None:
    print(json.dumps(dict(source_blobs=verify_sources(), manuscript_links=verify_references(),
                          grammar_controls=verify_grammars(), authority_effect="None"), indent=2))


if __name__ == "__main__":
    main()

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/__init__.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/__init__.py`
- sha256: `d8a8ac91878cacd92c4b50e5c7d51790cff138fcab032a04405255aa2a304d74`
- words: 7

```python
"""From Pre-Genesis to MSS-N computational kernel package."""

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/grammar/check_grammars.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/grammar/check_grammars.py`
- sha256: `fb1ba7d24f73a6988944117e3f112e48689e8e7c367a0c91d5af2e0a60df0c9c`
- words: 1232

```python
"""Recognize bounded fixtures against the checked-in EBNF subset.

Development evidence only; not a production parser or semantic verifier.
AuthorityEffect: None. No external packages for the default command.
"""

from __future__ import annotations

import argparse
import importlib.util
import json
import re
import sys
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
# One canonical owner and one public start for each retained profile.
PROFILES = {
    "mss-boundary-v1": ("../python/domain/boundary.ebnf", "packet"),
    "historical-packet-v1": ("historical_packet.ebnf", "packet"),
    "pkt00-k0-v1": ("cycle_repair.ebnf", "cycle_repair"),
    "quiz-packet-v1": ("quiz_packet.ebnf", "quiz_message"),
    "glyph-graph-v1": ("glyph_graph.ebnf", "glyph_graph"),
    "ddc-tape-shape-v1": ("ddc_trace.ebnf", "ddc_trace"),
}
# Explicit declarations, never guessed from a filename or extension.
SOURCE_STARTS = {
    "../cycle_balance/00_genesis_cycle_balance_wire.mssn": "pkt00-k0-v1",
}

TOKEN = re.compile(r'\s+|\(\*[\s\S]*?\*\)|"(?:[^"\\]|\\.)*"|[a-z][a-z0-9_]*|[=;,|{}\[\]()]')


class Grammar:
    """Small recognizer for this directory's explicitly documented EBNF subset."""

    def __init__(self, source: str):
        self.tokens = []
        pos = 0
        while pos < len(source):
            match = TOKEN.match(source, pos)
            if match is None:
                raise ValueError(f"Unsupported EBNF at offset {pos}: {source[pos : pos + 40]!r}")
            token = match.group()
            if not token.isspace() and not token.startswith("(*"):
                self.tokens.append(token)
            pos = match.end()
        self.pos = 0
        self.rules = {}
        while self.pos < len(self.tokens):
            name = self.take()
            if not re.fullmatch(r"[a-z][a-z0-9_]*", name) or name in self.rules:
                raise ValueError(f"Invalid or duplicate rule: {name}")
            self.take("=")
            self.rules[name] = self.expression()
            self.take(";")

        def references(node):
            if node[0] == "ref":
                return {node[1]}
            if node[0] in {"seq", "alt"}:
                return set().union(*(references(n) for n in node[1]))
            if node[0] in {"rep", "opt"}:
                return references(node[1])
            return set()

        missing = set().union(*(references(n) for n in self.rules.values())) - self.rules.keys()
        if missing:
            raise ValueError(f"Undefined rules: {sorted(missing)}")

    def take(self, expected=None):
        if self.pos >= len(self.tokens):
            raise ValueError("Unexpected end of grammar")
        token = self.tokens[self.pos]
        self.pos += 1
        if expected is not None and token != expected:
            raise ValueError(f"Expected {expected!r}, got {token!r}")
        return token

    def peek(self):
        return self.tokens[self.pos] if self.pos < len(self.tokens) else None

    def expression(self):
        alternatives = [self.sequence()]
        while self.peek() == "|":
            self.take("|")
            alternatives.append(self.sequence())
        return ("alt", tuple(alternatives))

    def sequence(self):
        nodes = [self.factor()]
        while self.peek() == ",":
            self.take(",")
            nodes.append(self.factor())
        return ("seq", tuple(nodes))

    def factor(self):
        token = self.take()
        if token.startswith('"'):
            return ("lit", json.loads(token))
        if token in {"[", "{", "("}:
            node = self.expression()
            self.take({"[": "]", "{": "}", "(": ")"}[token])
            return node if token == "(" else ("opt" if token == "[" else "rep", node)
        if re.fullmatch(r"[a-z][a-z0-9_]*", token):
            return ("ref", token)
        raise ValueError(f"Unsupported factor: {token!r}")

    def end_positions(self, start, text, offset=0):
        @lru_cache(None)
        def ends(node, pos):
            kind, value = node
            if kind == "lit":
                return frozenset({pos + len(value)}) if text.startswith(value, pos) else frozenset()
            if kind == "ref":
                return ends(self.rules[value], pos)
            if kind == "alt":
                return frozenset().union(*(ends(child, pos) for child in value))
            if kind == "seq":
                positions = frozenset({pos})
                for child in value:
                    positions = frozenset().union(*(ends(child, p) for p in positions))
                return positions
            if kind == "opt":
                return ends(value, pos) | {pos}
            if kind == "rep":
                seen, todo = {pos}, [pos]
                while todo:
                    p = todo.pop()
                    next_positions = ends(value, p)
                    if p in next_positions:
                        raise ValueError("Nullable repetition is outside this checker subset")
                    for end in next_positions - seen:
                        seen.add(end)
                        todo.append(end)
                return frozenset(seen)
            raise ValueError(kind)

        return ends(("ref", start), offset)

    def accepts(self, start, text):
        return len(text) in self.end_positions(start, text)


def read_text(path):
    return path.read_text(encoding="utf-8")


def source_body(path):
    # Explicit .mssn source adapter. Never used for submitted fixture text.
    return strip_source_comments(read_text(path))


def strip_source_comments(text):
    return "\n".join(
        line.split("#", 1)[0].strip() for line in text.splitlines() if line.split("#", 1)[0].strip()
    )


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def check_runtime(cases, grammars):
    boundary = load_module("grammar_check_boundary", HERE.parent / "python/domain/rewrite.py")
    cycle = load_module(
        "grammar_check_cycle", HERE.parent / "python/infrastructure/mssn_transcoder.py"
    )
    # Use the existing parser and its own golden corpus, not a second implementation.
    for parent in HERE.parents:
        if (parent / "omega_engine_pfp").is_dir():
            sys.path.insert(0, str(parent))
            break
    from omega_engine_pfp.domain.tower import golden_corpus
    from omega_engine_pfp.domain.tower import grammar as historical

    def cycle_parse(text):
        suite = cycle.MssnCycleRepairTranscoder.wire_to_four_object(text)
        receipt = suite.receipt
        if (
            receipt["verification_status"] != "UNVERIFIED"
            or receipt["terminal_status"] is not None
            or receipt["exact_witness"] is not None
        ):
            raise AssertionError("Parsing promoted an unchecked witness")
        rendered = cycle.MssnCycleRepairTranscoder.four_object_to_wire(suite)
        # Only remove comments from known source, never from a submitted case.
        body = strip_source_comments(rendered)
        if not grammars["pkt00-k0-v1"].accepts("cycle_repair", body):
            raise AssertionError("Transcoder output is outside its declared grammar")
        replay = cycle.MssnCycleRepairTranscoder.wire_to_four_object(rendered)
        if suite != replay:
            raise AssertionError("Parsed suite changed during render/parse round trip")
        return suite

    parsers = {
        "mss-boundary-v1": (boundary.parse_boundary, ValueError),
        "historical-packet-v1": (historical.parse, historical.GrammarError),
        "pkt00-k0-v1": (cycle_parse, cycle.MssnTranscoderError),
    }
    checked = 0
    for case in cases:
        if case["profile"] not in parsers:
            continue
        parse, refusal = parsers[case["profile"]]
        try:
            result = parse(case["text"])
        except refusal:
            actual = False
        else:
            actual = True
            if case["profile"] == "mss-boundary-v1" and result.render() != case["text"]:
                raise AssertionError("Boundary round trip changed bytes")
            if case["profile"] == "historical-packet-v1" and result.serialize() != case["text"]:
                raise AssertionError("Historical round trip changed bytes")
        if actual != case.get("runtime_accept", case["accept"]):
            raise AssertionError(f"Runtime mismatch: {case['id']}")
        checked += 1
    for name in SOURCE_STARTS:
        cycle_parse(read_text(HERE / name))

    corpus = [(t, True) for t in golden_corpus.VALID + golden_corpus.CANONICAL_SEQUENCE]
    # This corpus also labels an inactive MSS-1 glyph invalid. It IS raw syntax;
    # level activation belongs to a different checker.
    corpus += [(t, t == "op<<101><2><0><1><10>>") for t, _ in golden_corpus.INVALID]
    for text, expected in corpus:
        if grammars["historical-packet-v1"].accepts("packet", text) != expected:
            raise AssertionError(f"Historical golden corpus mismatch: {text}")
        try:
            node = historical.parse(text)
        except historical.GrammarError:
            accepted = False
        else:
            accepted = True
            if node.serialize() != text:
                raise AssertionError("Historical golden round trip changed bytes")
        if accepted != expected:
            raise AssertionError(f"Historical runtime golden mismatch: {text}")

    # These are runtime limits, deliberately not claims about the unbounded EBNF.
    limits = [
        ("<" + "a" * 65534 + ">", True),
        ("<" + "a" * 65535 + ">", False),
        ("<" * 33 + ">" * 33, True),
        ("<" * 34 + ">" * 34, False),
        ("<" + "<>" * 4095 + ">", True),
        ("<" + "<>" * 4096 + ">", False),
    ]
    for text, expected in limits:
        try:
            boundary.parse_boundary(text)
        except ValueError:
            actual = False
        else:
            actual = True
        if actual != expected:
            raise AssertionError("Boundary budget edge changed")
    print(
        f"PASS: {checked} runtime cases, {len(corpus)} historical corpus cases, "
        f"{len(limits)} boundary budget edges; source and accepted PKT-00 round trips"
    )


def main(runtime=False):
    declared = {name for name, _ in PROFILES.values() if "/" not in name}
    if not declared.issubset({p.name for p in HERE.glob("*.ebnf")}):
        raise AssertionError("Undeclared or missing EBNF profile")
    declared_sources = {name for name in SOURCE_STARTS if "/" not in name}
    if {p.name for p in HERE.glob("*.mssn")} != declared_sources:
        raise AssertionError("Undeclared or missing source fixture")
    grammars = {profile: Grammar(read_text(HERE / name)) for profile, (name, _) in PROFILES.items()}
    for profile, (_, start) in PROFILES.items():
        if start not in grammars[profile].rules:
            raise AssertionError(f"Missing start rule: {profile}/{start}")
    cases = json.loads(read_text(HERE / "conformance_cases.json"))
    ids = set()
    coverage = {profile: set() for profile in PROFILES}
    for case in cases:
        required = {"id", "profile", "text", "accept"}
        if (
            not required <= case.keys()
            or case.keys() - required - {"runtime_accept", "note"}
            or not all(isinstance(case[k], str) for k in ("id", "profile", "text"))
            or not case["id"]
            or case["id"] in ids
            or type(case["accept"]) is not bool
            or case["profile"] not in PROFILES
        ):
            raise AssertionError(f"Invalid conformance case: {case!r}")
        if "runtime_accept" in case and (
            type(case["runtime_accept"]) is not bool or case["profile"] != "pkt00-k0-v1"
        ):
            raise AssertionError(f"Invalid runtime expectation: {case['id']}")
        ids.add(case["id"])
        profile = case["profile"]
        coverage[profile].add(case["accept"])
        actual = grammars[profile].accepts(PROFILES[profile][1], case["text"])
        if actual != case["accept"]:
            raise AssertionError(f"{case['id']}: expected {case['accept']}, got {actual}")
    if any(outcomes != {False, True} for outcomes in coverage.values()):
        raise AssertionError("Every profile needs both accepting and refusing cases")
    for name, profile in SOURCE_STARTS.items():
        if not grammars[profile].accepts(PROFILES[profile][1], source_body(HERE / name)):
            raise AssertionError(f"Source fixture failed: {name} as {profile}")
    print(
        f"PASS: {len(grammars)} profiles, {len(cases)} accept/refuse cases, "
        f"{len(SOURCE_STARTS)} declared source fixture"
    )
    if runtime:
        check_runtime(cases, grammars)
    print("Scope: retained syntax and declared parser checks. AuthorityEffect: None.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--runtime", action="store_true", help="compare application parsers; needs pydantic"
    )
    main(parser.parse_args().runtime)

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/rust/src/main.rs.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/rust/src/main.rs`
- sha256: `127c739edb34bb27c861a04090204049628934a3966c81bdbf1df33ab4a062dd`
- words: 1450

```rust
//! Exact bounded replay of the manuscript's finite examples; no dependencies.
use std::collections::BTreeMap;
use std::io::{self, BufRead};

fn numbers(text: &str) -> Option<Vec<i64>> {
    if text.is_empty() { return Some(vec![]); }
    text.split(',').map(|s| {
        let n: i64 = s.parse().ok()?;
        if n.unsigned_abs() <= 1_000_000 && n.to_string() == s { Some(n) } else { None }
    }).collect()
}

fn natural(text: &str) -> Option<u32> {
    let value: u32 = text.parse().ok()?;
    if value.to_string() == text { Some(value) } else { None }
}

fn factor(reports: &[i64], answers: &[i64]) -> Option<BTreeMap<i64, i64>> {
    if reports.len() != answers.len() { return None; }
    let mut image = BTreeMap::new();
    for (&r, &s) in reports.iter().zip(answers) {
        if image.get(&r).is_some_and(|&old| old != s) { return None; }
        image.insert(r, s);
    }
    Some(image)
}

fn fraction(numerator: i64, denominator: i64) -> String {
    let (mut a, mut b) = (numerator.abs(), denominator);
    while b != 0 { (a,b) = (b,a % b); }
    let (n,d) = (numerator/a, denominator/a);
    if d == 1 { n.to_string() } else { format!("{n}/{d}") }
}

fn replay(line: &str) -> Option<String> {
    let fields: Vec<_> = line.split('\t').collect();
    match fields.as_slice() {
        ["v1", "factor", r, s] => {
            let (r, s) = (numbers(r)?, numbers(s)?);
            if r.len() > 8 || r.len() != s.len() { return None; }
            Some(if factor(&r, &s).is_some() { "1" } else { "0" }.to_string())
        }
        ["v1", "demand", n, w, d, b] => {
            let (n, w, d, b): (u32, u32, u32, u32) =
                (natural(n)?, natural(w)?, natural(d)?, natural(b)?);
            if n > 8 || [w, d, b].iter().any(|&x| x >= (1 << n)) { return None; }
            let residual = w & !d;
            if d & !w != 0 || b & residual != 0 { return None; }
            Some((residual | b).count_ones().to_string())
        }
        ["v1", "boundary", n, es, cs] => {
            let n: usize = natural(n)? as usize;
            let (ends, coefficients) = (numbers(es)?, numbers(cs)?);
            if n > 8 || ends.len() != 2*coefficients.len() || coefficients.len() > 16 { return None; }
            let mut result = vec![0_i64; n];
            for (pair, c) in ends.chunks_exact(2).zip(coefficients) {
                let (a, b) = (usize::try_from(pair[0]).ok()?, usize::try_from(pair[1]).ok()?);
                if a >= n || b >= n { return None; }
                result[a] -= c;
                result[b] += c;
            }
            Some(result.iter().map(i64::to_string).collect::<Vec<_>>().join(","))
        }
        ["v1", "components", n, es, cs] => {
            let n = natural(n)? as usize;
            let (ends, coefficients) = (numbers(es)?, numbers(cs)?);
            if n > 8 || ends.len() % 2 != 0 || ends.len() > 32 || coefficients.len() != n { return None; }
            let mut labels: Vec<_> = (0..n).collect();
            for pair in ends.chunks_exact(2) {
                let (a,b) = (usize::try_from(pair[0]).ok()?, usize::try_from(pair[1]).ok()?);
                if a >= n || b >= n { return None; }
                let (ra, rb) = (labels[a], labels[b]);
                for label in &mut labels {
                    if *label == ra || *label == rb { *label = ra.min(rb); }
                }
            }
            let mut totals = BTreeMap::<usize, i64>::new();
            for (&label, &weight) in labels.iter().zip(&coefficients) {
                *totals.entry(label).or_default() += weight;
            }
            Some(totals.iter().flat_map(|(label,total)| [label.to_string(),total.to_string()])
                .collect::<Vec<_>>().join(","))
        }
        ["v1", "cyclic", values] => {
            let v = numbers(values)?;
            let [modulus, value] = v.as_slice() else { return None; };
            Some(if *modulus == 0 { *value } else { value.rem_euclid(modulus.abs()) }.to_string())
        }
        ["v1", "triangle", filled, values] => {
            let filled = natural(filled)?;
            let v = numbers(values)?;
            let [x,y,z] = v.as_slice() else { return None; };
            if filled > 1 || x != y || y != z { return None; }
            Some(if filled == 1 { 0 } else { *x }.to_string())
        }
        ["v1", "cochain", values] => {
            let v = numbers(values)?;
            if v.len() != 3 { return None; }
            Some(v.iter().sum::<i64>().to_string())
        }
        ["v1", "bellpair", flag] => {
            match natural(flag)? {
                0 => Some("1,0,0,1".into()),
                1 => Some("0,1,1,0".into()),
                _ => None,
            }
        }
        ["v1", "decimal", word] => {
            if word.len() > 16 || !word.bytes().all(|c| c.is_ascii_digit()) { return None; }
            Some(word.bytes().map(|c| format!("{:04b}", c-b'0')).collect())
        }
        ["v1", "decimal_decode", bits] => {
            if bits.len() > 64 || bits.len() % 4 != 0 || !bits.bytes().all(|c| c == b'0' || c == b'1') {
                return None;
            }
            let mut result = String::new();
            for block in bits.as_bytes().chunks_exact(4) {
                let n = block.iter().fold(0, |old, c| 2*old+(c-b'0'));
                if n >= 10 { return None; }
                result.push((b'0'+n) as char);
            }
            Some(result)
        }
        ["v1", operation, word] if *operation == "recover" || *operation == "erase" => {
            if word.len() > 64 || !word.chars().all(|c| ['a','b','c'].contains(&c)) { return None; }
            if *operation == "erase" { Some(word.chars().filter(|&c| c != 'c').collect()) }
            else { Some(if word.contains('c') { "NON_DESCENT" } else { word }.to_string()) }
        }
        ["v1", "rename", ms, ws] => {
            let (mapping, word) = (numbers(ms)?, numbers(ws)?);
            if mapping.len() > 8 || word.len() > 64 { return None; }
            let mapped: Option<Vec<_>> = word.iter().map(|&i| {
                mapping.get(usize::try_from(i).ok()?).map(i64::to_string)
            }).collect();
            Some(mapped?.join(","))
        }
        ["v1", "trace", values] => {
            let values = numbers(values)?;
            if values.len() % 3 != 0 || values.len() > 48 { return None; }
            let mut reversed = Vec::new();
            for edge in values.chunks_exact(3).rev() {
                if edge[1] != 0 && edge[1] != 1 { return None; }
                reversed.extend([edge[2].to_string(), (1-edge[1]).to_string(), edge[0].to_string()]);
            }
            Some(reversed.join(","))
        }
        ["v1", "code", word] => {
            if word.len() > 64 { return None; }
            let mut result = String::new();
            for c in word.chars() {
                match c { 'a' => result.push('0'), 'b' => result.push_str("00"), _ => return None }
            }
            Some(result)
        }
        ["v1", "chsh", values] => {
            let v = numbers(values)?;
            let [a, b, c, d] = v.as_slice() else { return None; };
            Some(format!("{},{}", a+b+c-d, a+b-c+d))
        }
        ["v1", "freeword", word] => {
            if word.len() > 64 { return None; }
            let mut stack = Vec::<u8>::new();
            for c in word.bytes() {
                if !b"abAB".contains(&c) { return None; }
                if stack.last().is_some_and(|&last| last == (c ^ 32)) { stack.pop(); }
                else { stack.push(c); }
            }
            String::from_utf8(stack).ok()
        }
        ["v1", "bellmix", values] => {
            let weights = numbers(values)?;
            let total: i64 = weights.iter().sum();
            if weights.len() != 16 || weights.iter().any(|&w| w < 0) || total == 0 { return None; }
            let mut corr = [0_i64; 5];
            for (state, weight) in weights.iter().enumerate() {
                let sign = |bit: u32| -> i64 { if state & (1_usize << bit) == 0 { 1 } else { -1 } };
                let (a0,a1,b0,b1) = (sign(3),sign(2),sign(1),sign(0));
                for (i,c) in [a0*b0,a0*b1,a1*b0,a1*b1].iter().enumerate() {
                    corr[i] += weight*c;
                }
            }
            corr[4] = corr[0]+corr[1]-corr[2]+corr[3];
            Some(corr.iter().map(|&n| fraction(n,total)).collect::<Vec<_>>().join(","))
        }
        ["v1", "triangle_degree", values] => {
            let v = numbers(values)?;
            let [m,x,y,z] = v.as_slice() else { return None; };
            if x != y || y != z { return None; }
            Some(if *m == 0 { *x } else { x.rem_euclid(m.abs()) }.to_string())
        }
        _ => None,
    }
}

fn main() -> io::Result<()> {
    for line in io::stdin().lock().lines() {
        println!("{}", replay(&line?).unwrap_or_else(|| "REFUSE".to_string()));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test] fn triangle_degree_attachment_retains_integral_torsion() {
        assert_eq!(replay("v1\ttriangle_degree\t2,1,1,1"), Some("1".into()));
        assert_eq!(replay("v1\ttriangle_degree\t2,2,2,2"), Some("0".into()));
        assert_eq!(replay("v1\ttriangle_degree\t0,-3,-3,-3"), Some("-3".into()));
        assert_eq!(replay("v1\ttriangle_degree\t-2,-3,-3,-3"), Some("1".into()));
        assert!(replay("v1\ttriangle_degree\t2,1,1,0").is_none());
    }
    #[test] fn joint_mixtures_obey_oriented_bell_bound() {
        for first in 0..16 { for second in 0..16 {
            let mut weights = [0_i64; 16];
            weights[first] += 1;
            weights[second] += 2;
            let csv = weights.iter().map(i64::to_string).collect::<Vec<_>>().join(",");
            let result = replay(&format!("v1\tbellmix\t{csv}")).unwrap();
            assert_eq!(result.split(',').count(), 5);
            let score = result.split(',').last().unwrap();
            let mut parts = score.split('/');
            let numerator: i64 = parts.next().unwrap().parse().unwrap();
            let denominator: i64 = parts.next().unwrap_or("1").parse().unwrap();
            assert!(numerator.abs() <= 2*denominator);
        } }
        assert_eq!(replay("v1\tbellmix\t1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1"),
            Some("0,0,0,0,0".into()));
        assert!(replay("v1\tbellmix\t0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0").is_none());
    }
    #[test] fn free_group_reduction_and_nonabelian_commutator() {
        assert_eq!(replay("v1\tfreeword\tabBA"), Some("".into()));
        assert_eq!(replay("v1\tfreeword\tabAB"), Some("abAB".into()));
        assert_eq!(replay("v1\tfreeword\taaABbA"), Some("".into()));
        for bad in ["c".to_string(), "a".repeat(65), "á".to_string()] {
            assert!(replay(&format!("v1\tfreeword\t{bad}")).is_none());
        }
    }
    #[test] fn factors_reconstruct_image() {
        let image = factor(&[0, 1, 0], &[2, 3, 2]).unwrap();
        assert_eq!(image[&0], 2);
        assert!(factor(&[0, 0], &[1, 2]).is_none());
        assert!(factor(&[], &[]).unwrap().is_empty());
    }
    #[test] fn finite_counterexamples() {
        assert_eq!(replay("v1\tcode\taa"), replay("v1\tcode\tb"));
        assert_eq!(replay("v1\tboundary\t3\t0,1,1,2,2,0\t1,1,1"), Some("0,0,0".into()));
        assert_eq!(replay("v1\tchsh\t1,1,-1,1"), Some("0,4".into()));
        assert!(replay("v1\tdemand\t2\t1\t0\t1").is_none());
    }
    #[test] fn malformed_and_bounded_inputs() {
        for record in ["v2\tcode\ta", "v1\tcode\tc", "v1\tfactor\t0\t",
            "v1\tboundary\t1\t0,1\t1", "v1\tdemand\t9\t0\t0\t0",
            "v1\tchsh\t1000001,0,0,0"] { assert!(replay(record).is_none(), "{record}"); }
    }
    #[test] fn integral_classes_preserve_torsion_and_zero_modulus() {
        assert_eq!(replay("v1\tcyclic\t2,1"), Some("1".into()));
        assert_eq!(replay("v1\tcyclic\t2,2"), Some("0".into()));
        assert_eq!(replay("v1\tcyclic\t-2,-3"), Some("1".into()));
        assert_eq!(replay("v1\tcyclic\t0,-3"), Some("-3".into()));
        for record in ["v1\tcyclic\t2", "v1\tcyclic\t2,1,0", "v1\tcyclic\t02,1",
            "v1\tcyclic\t2,1000001"] { assert!(replay(record).is_none()); }
    }
    #[test] fn integral_component_coordinates_and_refusals() {
        assert_eq!(replay("v1\tcomponents\t0\t\t"), Some("".into()));
        assert_eq!(replay("v1\tcomponents\t3\t2,0,1,1\t2,-1,3"), Some("0,5,1,-1".into()));
        assert_eq!(replay("v1\tcomponents\t3\t0,1,1,2,2,0\t-2,1,1"), Some("0,0".into()));
        for record in ["v1\tcomponents\t2\t0,2\t1,1", "v1\tcomponents\t2\t0\t1,1",
            "v1\tcomponents\t2\t\t1", "v1\tcomponents\t9\t\t",
            "v1\tcomponents\t02\t\t1,1"] { assert!(replay(record).is_none()); }
    }
    #[test] fn triangle_kernel_and_attachment() {
        for k in [-1_000_000, -11, -1, 0, 1, 17, 1_000_000] {
            assert_eq!(replay(&format!("v1\ttriangle\t0\t{k},{k},{k}")), Some(k.to_string()));
            assert_eq!(replay(&format!("v1\ttriangle\t1\t{k},{k},{k}")), Some("0".into()));
        }
        for record in ["v1\ttriangle\t0\t1,1,0", "v1\ttriangle\t1\t1,0,1",
            "v1\ttriangle\t2\t1,1,1", "v1\ttriangle\t01\t1,1,1",
            "v1\ttriangle\t0\t1,1", "v1\ttriangle\t0\t1,1,1,1",
            "v1\ttriangle\t0\t1000001,1000001,1000001"] {
            assert!(replay(record).is_none(), "{record}");
        }
    }
    #[test] fn dual_triangle_square_zero() {
        for p in -4..=4 { for q in -4..=4 { for r in -4..=4 {
            let record = format!("v1\tcochain\t{},{},{}", q-p, r-q, p-r);
            assert_eq!(replay(&record), Some("0".into()));
        } } }
        assert_eq!(replay("v1\tcochain\t1000000,1000000,1000000"), Some("3000000".into()));
        assert!(replay("v1\tcochain\t1,2").is_none());
        assert!(replay("v1\tcochain\t1,2,1000001").is_none());
    }
    #[test] fn exact_pair_distributions() {
        for flag in 0..=1 {
            let output = replay(&format!("v1\tbellpair\t{flag}")).unwrap();
            let p = numbers(&output).unwrap();
            assert!(p.iter().all(|&x| x >= 0));
            assert_eq!(p.iter().sum::<i64>(), 2);
            assert_eq!((p[0]+p[1], p[2]+p[3], p[0]+p[2], p[1]+p[3]), (1,1,1,1));
            assert_eq!(p[0]-p[1]-p[2]+p[3], if flag == 0 { 2 } else { -2 });
        }
        for flag in ["2", "01", "-1", "+1", "١", ""] {
            assert!(replay(&format!("v1\tbellpair\t{flag}")).is_none());
        }
    }
    #[test] fn decimal_code_and_exact_decoder_domain() {
        for n in 0..=9999 {
            let digits = n.to_string();
            let bits = replay(&format!("v1\tdecimal\t{digits}")).unwrap();
            assert_eq!(bits.len(), 4*digits.len());
            assert_eq!(replay(&format!("v1\tdecimal_decode\t{bits}")), Some(digits));
        }
        for record in ["v1\tdecimal\t١", "v1\tdecimal_decode\t0", "v1\tdecimal_decode\t1010"] {
            assert!(replay(record).is_none());
        }
    }
    #[test] fn typed_recovery_and_erasure() {
        assert_eq!(replay("v1\trecover\tabba"), Some("abba".into()));
        assert_eq!(replay("v1\trecover\tacb"), Some("NON_DESCENT".into()));
        assert_eq!(replay("v1\terase\tacb"), Some("ab".into()));
        assert_eq!(replay("v1\trename\t2,0,1\t0,1,2,0"), Some("2,0,1,2".into()));
        assert!(replay("v1\trename\t2,0,1\t3").is_none());
        assert!(replay("v1\trecover\td").is_none());
    }
    #[test] fn trace_reversal_preserves_arrows_and_multiplicity() {
        let trace = "0,1,1,1,1,2,0,1,1";
        let reversed = replay(&format!("v1\ttrace\t{trace}")).unwrap();
        assert_eq!(reversed, "1,0,0,2,0,1,1,0,0");
        assert_eq!(replay(&format!("v1\ttrace\t{reversed}")), Some(trace.into()));
        assert!(replay("v1\ttrace\t0,2,1").is_none());
    }
}

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_bell_mixtures.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_bell_mixtures.py`
- sha256: `9f6b48f6fc1c88b1a239162c18aadd2f5eddc8ad5fae465a6050e326854652ea`
- words: 169

```python
"""Joint probability checks with exact integer masses and rational arithmetic."""
import itertools
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from preservation import bell_mixture, protocol  # noqa: E402


def test_all_vertices_and_two_point_mixtures_obey_both_bell_bounds():
    for first, second in itertools.product(range(16), repeat=2):
        for a, b in itertools.product(range(1, 6), repeat=2):
            weights = [0]*16
            weights[first] += a
            weights[second] += b
            *correlations, score = bell_mixture(weights)
            assert all(-1 <= value <= 1 for value in correlations)
            assert -2 <= score <= 2
            assert tuple(correlations) != (1, 1, -1, 1)


def test_joint_distribution_marginals_independently():
    weights = list(range(1, 17))
    expected = []
    states = list(itertools.product((False, True), repeat=4))
    for left, right in ((0, 2), (0, 3), (1, 2), (1, 3)):
        probabilities = [sum(w for w, s in zip(weights, states, strict=True)
                             if s[left] == a and s[right] == b)
                         for a, b in itertools.product((False, True), repeat=2)]
        assert sum(probabilities) == sum(weights)
        expected.append(Fraction(probabilities[0]-probabilities[1]-probabilities[2]+probabilities[3],
                                 sum(weights)))
    assert bell_mixture(weights)[:4] == tuple(expected)
    assert bell_mixture([1]*16) == (0, 0, 0, 0, 0)


@pytest.mark.parametrize("weights", [[0]*16, [-1]+[1]*15, [1]*15, [1]*17])
def test_invalid_joint_masses_refused(weights):
    with pytest.raises(ValueError):
        bell_mixture(weights)
    assert protocol("v1\tbellmix\t"+",".join(map(str, weights))) == "REFUSE"

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_free_words.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_free_words.py`
- sha256: `46235bab2d2e80dcdf3aafc23953a3dc855f351a2b61b8abe3e9cae27ebad140`
- words: 173

```python
"""Finite falsification of signed-word reduction, with independent relations."""
import itertools
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from preservation import free_reduce, protocol  # noqa: E402


def slow_reduce(word: str) -> str:
    """Repeated leftmost deletion, independent of the stack implementation."""
    for i in range(len(word)-1):
        if word[i] == word[i+1].swapcase():
            return slow_reduce(word[:i]+word[i+2:])
    return word


def test_exhaustive_reduction_and_abelian_coordinates():
    for size in range(9):
        for letters in itertools.product("abAB", repeat=size):
            word = "".join(letters)
            reduced = free_reduce(word)
            assert reduced == slow_reduce(word)
            assert free_reduce(reduced) == reduced
            assert len(reduced) <= len(word)
            assert (len(word)-len(reduced)) % 2 == 0
            for positive, negative in (("a", "A"), ("b", "B")):
                assert reduced.count(positive)-reduced.count(negative) == (
                    word.count(positive)-word.count(negative))


def test_local_relations_in_arbitrary_small_contexts():
    contexts = ["".join(w) for n in range(4) for w in itertools.product("abAB", repeat=n)]
    for left, right in itertools.product(contexts, repeat=2):
        for letter in "abAB":
            assert free_reduce(left+letter+letter.swapcase()+right) == free_reduce(left+right)


def test_inverse_and_commutator():
    for n in range(7):
        for letters in itertools.product("abAB", repeat=n):
            word = "".join(letters)
            inverse = word.swapcase()[::-1]
            assert free_reduce(word+inverse) == ""
    assert free_reduce("abAB") == "abAB"
    assert free_reduce("abBA") == ""
    assert free_reduce("ab") != free_reduce("ba")


@pytest.mark.parametrize("word", ["c", "á", "a"*65, "a\tb"])
def test_protocol_refuses_outside_declared_domain(word):
    assert protocol("v1\tfreeword\t"+word) == "REFUSE"

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_mathematics.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_mathematics.py`
- sha256: `c034e836b53dd2d047376749d6ee4471580e7f9153b48253b8a004094d7b4453`
- words: 1057

```python
"""Finite counterexamples and independent characterizations of the paper's laws."""
import itertools
import sys
from fractions import Fraction
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from preservation import (
    bell_pair_distribution,
    boundary,
    chsh,
    component_labels,
    component_totals,
    components,
    cyclic_representative,
    demand_step,
    encode,
    graph_homology_ranks,
    protocol,
    refine,
    report_factor,
    triangle_coboundary,
    triangle_h1_class,
)


def test_report_factor_against_pairwise_criterion():
    for size in range(5):
        for reports in itertools.product(range(3), repeat=size):
            for answers in itertools.product(range(2), repeat=size):
                factor = report_factor(reports, answers)
                criterion = all(reports[i] != reports[j] or answers[i] == answers[j]
                                for i in range(size) for j in range(size))
                assert (factor is not None) == criterion
                if factor is not None:
                    assert set(factor) == set(reports)
                    assert all(factor[r] == s for r, s in zip(reports, answers, strict=True))


def test_empty_image_and_unequal_lengths():
    assert report_factor([], []) == {}
    with pytest.raises(ValueError):
        report_factor([0], [])


def test_demand_accounting_with_rebirth():
    for size in range(6):
        # Per element: absent, birth, retained, discharged, discharged+reborn.
        for status in itertools.product(range(5), repeat=size):
            w = {i for i, x in enumerate(status) if x >= 2}
            d = {i for i, x in enumerate(status) if x >= 3}
            b = {i for i, x in enumerate(status) if x in (1, 4)}
            new = demand_step(w, d, b)
            assert len(new) == len(w) - len(d) + len(b)
            assert new == (w - d) | b


def test_invalid_demand_steps_refused():
    with pytest.raises(ValueError):
        demand_step({0}, {1}, set())
    with pytest.raises(ValueError):
        demand_step({0}, set(), {0})


def test_tag_refinement_and_triangle_coloring():
    refined = refine([0, 0, 0], [0, 1, 2])
    assert [x[0] for x in refined] == [0, 0, 0]
    assert len(set(refined)) == 3
    assert not any(len(set(tags)) == 3 for tags in itertools.product(range(2), repeat=3))


def test_graph_rank_against_components_with_loops_and_repeats():
    for vertices in range(1, 5):
        possible = list(itertools.product(range(vertices), repeat=2))
        for length in range(3):
            for edges in itertools.product(possible, repeat=length):
                h0, h1 = graph_homology_ranks(vertices, edges)
                count = components(vertices, edges)
                assert h0 == count
                assert h1 == len(edges) - vertices + count
    assert graph_homology_ranks(0, []) == (0, 0)


def test_component_coordinates_against_integral_boundary_image():
    for vertices in range(4):
        possible = list(itertools.product(range(vertices), repeat=2))
        for length in range(3):
            for edges in itertools.product(possible, repeat=length):
                image = {boundary(vertices, edges, weights)
                         for weights in itertools.product(range(-2, 3), repeat=length)}
                for chain in itertools.product((-1, 0, 1), repeat=vertices):
                    coordinates = component_totals(vertices, edges, chain)
                    assert (chain in image) == all(total == 0 for _, total in coordinates)
                    assert len(coordinates) == components(vertices, edges)
    assert component_labels(4, [(3, 2), (2, 0), (3, 2), (1, 1)]) == (0, 1, 0, 0)
    assert component_totals(4, [(3, 2), (2, 0)], [2, -1, 3, -2]) == ((0, 3), (1, -1))
    assert component_totals(0, [], []) == ()


def test_component_coordinates_ignore_orientation_and_boundary_additions():
    edges = [(0, 1), (1, 2), (2, 0), (3, 3), (0, 1)]
    chain = (3, -1, 5, -4)
    for weights in itertools.product((-2, 0, 2), repeat=len(edges)):
        change = boundary(4, edges, weights)
        shifted = tuple(a+b for a, b in zip(chain, change, strict=True))
        assert component_totals(4, edges, shifted) == component_totals(4, edges, chain)
    assert component_totals(4, [(b, a) for a, b in edges], chain) == component_totals(4, edges, chain)
    with pytest.raises(ValueError):
        component_totals(2, [], [1])


@pytest.mark.parametrize("record", ["v1\tcomponents\t2\t0,2\t1,1",
    "v1\tcomponents\t2\t0\t1,1", "v1\tcomponents\t2\t\t1",
    "v1\tcomponents\t9\t\t", "v1\tcomponents\t02\t\t1,1"])
def test_component_protocol_refuses_invalid_records(record):
    assert protocol(record) == "REFUSE"


def test_bridge_and_filled_triangle():
    assert boundary(2, [(0, 1)], [1]) == (-1, 1)
    assert graph_homology_ranks(2, []) == (2, 0)
    assert graph_homology_ranks(2, [(0, 1)]) == (1, 0)
    edges = [(0, 1), (1, 2), (2, 0)]
    assert boundary(3, edges, [1, 1, 1]) == (0, 0, 0)
    assert graph_homology_ranks(3, edges) == (1, 1)
    # Attaching one face with boundary (1,1,1) kills that rank-one kernel.
    assert boundary(3, edges, [7, 7, 7]) == (0, 0, 0)


def test_triangle_kernel_against_integer_boundary_and_attachment():
    edges = [(0, 1), (1, 2), (2, 0)]
    for chain in itertools.product(range(-5, 6), repeat=3):
        cycle = boundary(3, edges, chain) == (0, 0, 0)
        if cycle:
            k = triangle_h1_class(False, chain)
            assert chain == (k, k, k)
            assert triangle_h1_class(True, chain) == 0
        else:
            for filled in (False, True):
                with pytest.raises(ValueError):
                    triangle_h1_class(filled, chain)
    for k, j in itertools.product(range(-8, 9), repeat=2):
        left, right = (k, k, k), (j, j, j)
        difference = tuple(a-b for a, b in zip(left, right, strict=True))
        # No two-cells before attachment; one face after attachment.
        assert (triangle_h1_class(False, left) == triangle_h1_class(False, right)) == (difference == (0, 0, 0))
        assert difference == (k-j, k-j, k-j)
        assert triangle_h1_class(True, left) == triangle_h1_class(True, right)
    with pytest.raises(ValueError):
        triangle_h1_class(False, [1, 1])


@pytest.mark.parametrize("record", ["v1\ttriangle\t0\t1,1,0", "v1\ttriangle\t1\t1,0,1",
    "v1\ttriangle\t2\t1,1,1", "v1\ttriangle\t01\t1,1,1",
    "v1\ttriangle\t0\t1,1", "v1\ttriangle\t0\t1000001,1000001,1000001"])
def test_triangle_protocol_refuses_noncycles_and_invalid_records(record):
    assert protocol(record) == "REFUSE"


def test_dual_triangle_pairing_and_square_zero():
    """Check the circulation dual witness and a constructive primal repair."""
    # Independently encode the vertex-to-edge differential. The row (1,1,1)
    # annihilates each column, so a nonzero pairing rules out every potential.
    differential_columns = ((-1, 0, 1), (1, -1, 0), (0, 1, -1))
    dual_witness = (1, 1, 1)
    assert all(sum(a*b for a, b in zip(dual_witness, col, strict=True)) == 0
               for col in differential_columns)
    for cochain in itertools.product(range(-4, 5), repeat=3):
        for k in range(-4, 5):
            pairing = sum(phi * edge for phi, edge in zip(cochain, (k, k, k), strict=True))
            assert triangle_coboundary(cochain) * k == pairing
        p, q, r = cochain
        circulation = sum(a*b for a, b in zip(dual_witness, cochain, strict=True))
        potential = (0, p, p+q)
        repaired = tuple(sum(potential[j] * differential_columns[j][i]
                             for j in range(3)) for i in range(3))
        assert (repaired == cochain) == (circulation == 0)
        if circulation != 0:
            # This is an impossibility certificate, independent of a search bound.
            assert sum(repaired) == 0 and repaired != cochain
        coboundary_from_vertices = (q-p, r-q, p-r)
        assert triangle_coboundary(coboundary_from_vertices) == 0
    with pytest.raises(ValueError):
        triangle_coboundary([1, 2])
    assert protocol("v1\tcochain\t1000000,1000000,1000000") == "3000000"
    assert protocol("v1\tcochain\t1,2,03") == "REFUSE"


def test_exact_uniform_pair_distributions_and_target_correlations():
    correlations = []
    for x, y in itertools.product((False, True), repeat=2):
        p = bell_pair_distribution(x and not y)
        assert all(value >= 0 for value in p)
        assert sum(p) == 1
        assert (p[0]+p[1], p[2]+p[3], p[0]+p[2], p[1]+p[3]) == (Fraction(1, 2),)*4
        correlations.append(p[0]-p[1]-p[2]+p[3])
    assert correlations == [1, 1, -1, 1]
    for flag in ("2", "01", "-1", "+1", "١", ""):
        assert protocol("v1\tbellpair\t"+flag) == "REFUSE"


def test_nonuniquely_decodable_code():
    assert encode("aa") == encode("b") == "00"
    assert encode("ab") == encode("ba") == "000"
    with pytest.raises(ValueError):
        encode("c")


def test_chsh_orientation_and_deterministic_obstruction():
    assert chsh([1, 1, -1, 1]) == (0, 4)
    target = (1, 1, -1, 1)
    for a0, a1, b0, b1 in itertools.product((-1, 1), repeat=4):
        signs = (a0*b0, a0*b1, a1*b0, a1*b1)
        assert signs != target
        assert signs[0]*signs[1]*signs[2]*signs[3] == 1


def test_integral_quotient_classes_against_divisibility():
    for modulus, x, y in itertools.product(range(-5, 6), range(-8, 9), range(-8, 9)):
        same_class = (x == y if modulus == 0 else (x-y) % modulus == 0)
        assert (cyclic_representative(modulus, x) == cyclic_representative(modulus, y)) == same_class
        if modulus:
            assert 0 <= cyclic_representative(modulus, x) < abs(modulus)
    assert cyclic_representative(2, 1) != 0
    assert cyclic_representative(2, 1+1) == 0
    assert cyclic_representative(0, -3) == -3


@pytest.mark.parametrize("record", ["v1\tcyclic\t2", "v1\tcyclic\t2,1,0",
    "v1\tcyclic\t02,1", "v1\tcyclic\t2,1000001", "v1\tcyclic\t٢,1"])
def test_cyclic_protocol_refuses_invalid_records(record):
    assert protocol(record) == "REFUSE"


@pytest.mark.parametrize("record", ["v2\tcode\ta", "v1\tcode\tc", "v1\tdemand\t2\t4\t0\t0",
    "v1\tdemand\t2\t1\t2\t0", "v1\tdemand\t2\t1\t0\t1",
    "v1\tfactor\t0\t", "v1\tboundary\t1\t0,1\t1",
    "v1\tboundary\t2\t0\t1", "v1\tchsh\t1,1,1", "v1\tcode\t"+"a"*65])
def test_protocol_refuses_invalid_records(record):
    assert protocol(record) == "REFUSE"


def test_graph_ranks_reject_negative_vertices_without_edges():
    with pytest.raises(ValueError, match="invalid graph dimensions"):
        graph_homology_ranks(-1, [])

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_release.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_release.py`
- sha256: `cfd9f2a5c9c773839494f564cf369e0768057980728fead718e6e1d9285ac393`
- words: 564

```python
"""Release-gate regressions using small standalone package fixtures."""
from __future__ import annotations

import datetime
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import zipfile
from pathlib import Path
from types import SimpleNamespace

import pytest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "code"))


def load_module(name, relative):
    spec = importlib.util.spec_from_file_location(name, ROOT / relative)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


release = load_module("pre_mssn_release", "tools/rebuild_release.py")
verifier = load_module("pre_mssn_deposit", "verify_deposit.py")
deposit_paths = load_module("pre_mssn_paths", "code/deposit_paths.py")


@pytest.fixture
def package(tmp_path):
    package = tmp_path / "paper"
    package.mkdir()
    for relative in ("verify_deposit.py", "tools/rebuild_release.py", "code/deposit_paths.py"):
        target = package / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, target)
    for relative in ("paper.md", "paper_change_log.md", "README.md", "LICENSE", "LICENSE-CODE",
                     "pyproject.toml", "docs/descriptions.md", "docs/references.md"):
        target = package / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text("fixture\n", encoding="utf-8")
    day = "2026-10-09"
    (package / "zenodo_metadata.json").write_text(
        json.dumps({"publication_date": day, "description": "fixture"}) + "\n", encoding="utf-8")
    release.refresh(package)
    assert release.validate(package) == []
    return package


def run_verifier(package):
    return subprocess.run([sys.executable, "verify_deposit.py"], cwd=package,
                          capture_output=True, text=True, check=False)


def test_documented_gate_accepts_complete_archive(package):
    result = run_verifier(package)
    assert result.returncode == 0, result.stdout + result.stderr


@pytest.mark.parametrize("mutation", ["missing", "invalid", "member", "prefix", "suffix", "duplicate"])
def test_documented_gate_rejects_archive_mutations(package, mutation):
    archive = release.archive_path(package)
    original = archive.read_bytes()
    if mutation == "missing":
        archive.unlink()
    elif mutation == "invalid":
        archive.write_bytes(b"not a ZIP")
    elif mutation == "prefix":
        archive.write_bytes(b"prefix" + original)
    elif mutation == "suffix":
        archive.write_bytes(original + b"suffix")
    else:
        with zipfile.ZipFile(archive) as source:
            rows = [(info, source.read(info)) for info in source.infolist()]
        with zipfile.ZipFile(archive, "w") as target:
            for index, (info, data) in enumerate(rows):
                target.writestr(info, data + b"changed" if mutation == "member" and index == 0 else data)
            if mutation == "duplicate":
                info, data = rows[0]
                info.filename = info.filename.upper()
                target.writestr(info, data)
    result = run_verifier(package)
    assert result.returncode != 0, result.stdout + result.stderr
    assert "Verification PASSED" not in result.stdout


def test_manifest_agreement_checked_independently(package):
    manifest = package / "MANIFEST.sha256"
    manifest.write_bytes(manifest.read_bytes().splitlines(keepends=True)[0])
    sums = package / "SHA256SUMS"
    entries = release.read_manifest(sums, package)
    entries = [(name, release.sha256_file(manifest) if name == manifest.name else digest)
               for name, digest in entries]
    sums.write_bytes(release.render(entries))
    archive = release.archive_path(package)
    release.build_archive(package, archive, sorted(entries + [(sums.name, release.sha256_file(sums))]))
    result = run_verifier(package)
    assert result.returncode != 0, result.stdout + result.stderr
    assert "SHA256SUMS does not equal" in result.stdout


def test_rebuild_uses_declared_date_across_calendar_days(package, monkeypatch):
    metadata = package / "zenodo_metadata.json"
    metadata.write_text(json.dumps({"publication_date": "2026-10-09"}) + "\n", encoding="utf-8")
    outputs = []
    for day in (datetime.date(2026, 10, 10), datetime.date(2027, 4, 20)):
        class Clock(datetime.date):
            @classmethod
            def today(cls):
                return day
        monkeypatch.setattr(release.datetime, "date", Clock)
        release.refresh(package)
        assert release.validate(package) == []
        archive = release.archive_path(package)
        assert archive.name == "paper_2026-10-09.zip"
        outputs.append(archive.read_bytes())
    assert outputs[0] == outputs[1]


@pytest.mark.parametrize("control", ["MANIFEST.sha256", "SHA256SUMS", "zenodo_metadata.json", "archive"])
@pytest.mark.parametrize("mutation", ["directory", "symlink", "reparse"])
def test_release_controls_refuse_nonregular_entries(package, monkeypatch, control, mutation):
    path = release.archive_path(package) if control == "archive" else package / control
    original = path.read_bytes()
    if mutation == "directory":
        path.unlink()
        path.mkdir()
    elif mutation == "symlink":
        source = package.parent / "same-bytes"
        source.write_bytes(original)
        path.unlink()
        try:
            path.symlink_to(source)
        except OSError as error:
            pytest.skip(f"host does not allow symlinks: {error}")
    else:
        lstat = Path.lstat
        def reparse_stat(candidate, *args, **kwargs):
            if candidate == path:
                return SimpleNamespace(st_mode=lstat(candidate, *args, **kwargs).st_mode,
                                       st_file_attributes=0x400)
            return lstat(candidate, *args, **kwargs)
        monkeypatch.setattr(Path, "lstat", reparse_stat)
    assert release.validate(package)


def test_traversal_errors_are_fatal(package, monkeypatch):
    def broken_walk(*args, onerror=None, **kwargs):
        if onerror:
            onerror(PermissionError("unreadable retained directory"))
        return iter(())
    monkeypatch.setattr(os, "walk", broken_walk)
    with pytest.raises(PermissionError, match="unreadable retained"):
        deposit_paths.walk_files(package, set(), set(), set())


def test_mutable_checks_cannot_replace_verified_release(package, monkeypatch, capsys):
    monkeypatch.setattr(verifier, "ROOT", package)
    monkeypatch.setattr(verifier, "MANIFEST", package / "SHA256SUMS")
    monkeypatch.setattr(sys, "argv", ["verify_deposit.py", "--test", "code/tests/test_fixture.py"])
    def replacing_tests(targets):
        (package / "paper.md").write_text("replaced during subprocess\n", encoding="utf-8")
        release.refresh(package)
        return []
    monkeypatch.setattr(verifier, "check_tests", replacing_tests)
    assert verifier.main() == 1
    assert "changed during" in capsys.readouterr().out


def test_lean_subprocess_cannot_mutate_payload(package, monkeypatch, capsys):
    monkeypatch.setattr(verifier, "ROOT", package)
    monkeypatch.setattr(sys, "argv", ["verify_deposit.py", "--lean"])
    def mutating_lean():
        (package / "paper.md").write_text("changed during Lean\n", encoding="utf-8")
        return []
    monkeypatch.setattr(verifier, "check_lean", mutating_lean)
    assert verifier.main() == 1
    assert "hash mismatch" in capsys.readouterr().out.lower()

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_sources.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_sources.py`
- sha256: `387a284f6bb09d05fee00d0de5132485fcfb82a5149f8ab50a81b804e5c28183`
- words: 119

```python
"""Source-byte mutations must fail independently of the release manifests."""
import json
import shutil
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify_package import ROOT, verify_grammars, verify_references, verify_sources


def test_current_sources_links_and_grammar_controls():
    assert verify_sources() == 34
    assert verify_references() >= 8
    counts = verify_grammars()
    assert set(counts) == {"pre_genesis", "sn", "mssn"}
    assert all(x > 0 for x in counts.values())


@pytest.mark.parametrize("mutation", ["newline", "text", "missing"])
def test_changed_source_refused(tmp_path, mutation):
    manifest = json.loads((ROOT / "manifests/imported_sources.json").read_text(encoding="utf-8"))
    (tmp_path / "manifests").mkdir()
    shutil.copyfile(ROOT / "manifests/imported_sources.json", tmp_path / "manifests/imported_sources.json")
    for row in manifest["files"]:
        dest = tmp_path / row["path"]
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / row["path"], dest)
    target = tmp_path / manifest["files"][0]["path"]
    if mutation == "missing":
        target.unlink()
    else:
        original = target.read_bytes()
        target.write_bytes(original.replace(b"\n", b"\r\n") if mutation == "newline" else original+b"changed")
    with pytest.raises((ValueError, FileNotFoundError)):
        verify_sources(tmp_path)

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_triangle_degree.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_triangle_degree.py`
- sha256: `43674a05115af053a1cb40e299a9306cfea2d7d6b7d73ddef8f0a81324e3dd46`
- words: 137

```python
"""Integral triangle quotients for arbitrary signed attachment degrees."""
import itertools
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from preservation import protocol, triangle_degree_class  # noqa: E402


def test_classes_exactly_modulo_the_attached_boundary():
    for m in range(-8, 9):
        for k, other in itertools.product(range(-20, 21), repeat=2):
            expected = k == other if m == 0 else (k-other) % abs(m) == 0
            assert (triangle_degree_class(m, [k]*3) == triangle_degree_class(m, [other]*3)) == expected
        for chain in itertools.product(range(-2, 3), repeat=3):
            if len(set(chain)) != 1:
                with pytest.raises(ValueError):
                    triangle_degree_class(m, chain)


def test_nonzero_generator_has_exact_finite_order():
    for m in range(-12, 13):
        if m:
            order = abs(m)
            assert triangle_degree_class(m, [order]*3) == 0
            assert all(triangle_degree_class(m, [k]*3) != 0 for k in range(1, order))
            assert len({triangle_degree_class(m, [k]*3) for k in range(order)}) == order
        else:
            assert all(triangle_degree_class(0, [k]*3) == k for k in range(-20, 21))


@pytest.mark.parametrize("field", ["2,1,1", "02,1,1,1", "2,1,1,0", "2,1000001,1000001,1000001"])
def test_degree_protocol_refusals(field):
    assert protocol("v1\ttriangle_degree\t"+field) == "REFUSE"

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_word_recovery.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/test_word_recovery.py`
- sha256: `320575a0dfd1053557180f17d3b2564008d27e89f6b11d0a880462806ac80cc9`
- words: 366

```python
"""Independent finite characterizations of the distinct word contracts."""
import itertools
import sys
from collections import Counter
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from preservation import (
    decimal_decode,
    decimal_encode,
    erase_word,
    protocol,
    recover_word,
    rename_word,
    reverse_trace,
)


def words(alphabet, length):
    return ("".join(word) for size in range(length+1)
            for word in itertools.product(alphabet, repeat=size))


def test_fixed_width_encoding_roundtrip_length_and_injectivity():
    population = list(words("0123456789", 4))
    encoded = [decimal_encode(word) for word in population]
    assert len(set(encoded)) == len(population)
    for word, bits in zip(population, encoded, strict=True):
        assert decimal_decode(bits) == word
        assert len(bits) == 4 * len(word)
    for x, y in itertools.product(words("019", 2), repeat=2):
        assert decimal_encode(x+y) == decimal_encode(x)+decimal_encode(y)


def test_decoder_domain_is_exactly_complete_decimal_nibbles():
    for bits in words("01", 8):
        belongs = len(bits) % 4 == 0 and all(int(bits[i:i+4], 2) < 10 for i in range(0, len(bits), 4))
        if belongs:
            assert decimal_encode(decimal_decode(bits)) == bits
        else:
            with pytest.raises(ValueError):
                decimal_decode(bits)
    for word in ("a", "١", "+1", " 0"):
        with pytest.raises(ValueError):
            decimal_encode(word)
    assert decimal_encode("0") != decimal_encode("00")


def test_typed_recovery_and_total_erasure_have_different_domains():
    for word in words("abc", 6):
        recovered = recover_word(word)
        assert (recovered is not None) == ("c" not in word)
        assert erase_word(word) == word.replace("c", "")
        if recovered is not None:
            assert recovered == erase_word(word) == word
    for x, y in itertools.product(words("abc", 3), repeat=2):
        assert erase_word(x+y) == erase_word(x)+erase_word(y)
    assert protocol("v1\trecover\tacb") == "NON_DESCENT"
    assert protocol("v1\terase\tacb") == "ab"


def test_renaming_inverse_characterization_by_all_small_maps():
    for n, m in itertools.product(range(4), repeat=2):
        for mapping in itertools.product(range(m), repeat=n):
            injective = len(set(mapping)) == n
            surjective = set(mapping) == set(range(m))
            inverse_exists = any(
                all(inverse[mapping[a]] == a for a in range(n)) and
                all(mapping[inverse[b]] == b for b in range(m))
                for inverse in itertools.product(range(n), repeat=m))
            assert inverse_exists == (injective and surjective)
            for source in itertools.product(range(n), repeat=2):
                renamed = rename_word(mapping, source)
                if injective:
                    image_inverse = {mapping[a]: a for a in range(n)}
                    assert tuple(image_inverse[b] for b in renamed) == source
    with pytest.raises(ValueError):
        rename_word([0, 1], [-1])


def test_arrow_and_traversal_reversal_preserves_directed_edge_multiset():
    possible = list(itertools.product((-1, 0, 1), (False, True), (-1, 0, 1)))
    for trace in itertools.product(possible, repeat=2):
        reversed_edges = reverse_trace(trace)
        assert reverse_trace(reversed_edges) == trace
        old = [(a, b) if direction else (b, a) for a, direction, b in trace]
        new = [(a, b) if direction else (b, a) for a, direction, b in reversed_edges]
        assert new == old[::-1]
        assert Counter(new) == Counter(old)


@pytest.mark.parametrize("record", ["v1\tdecimal\t١", "v1\tdecimal\t"+"0"*17,
    "v1\tdecimal_decode\t0", "v1\tdecimal_decode\t1010", "v1\tdecimal_decode\t0020",
    "v1\tdecimal_decode\t"+"0"*65, "v1\trecover\td", "v1\terase\t"+"a"*65,
    "v1\trename\t1,2\t2", "v1\trename\t1,2\t-1", "v1\ttrace\t0,2,1",
    "v1\ttrace\t0,1", "v1\ttrace\t0,01,1"])
def test_word_protocol_refuses_undeclared_or_out_of_budget_inputs(record):
    assert protocol(record) == "REFUSE"

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/__init__.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/code/tests/__init__.py`
- sha256: `18dcf3a8048bb7e7cde5a1c4a70dfd957da0f3cc28ce4f8ac0353c75a30698a1`
- words: 6

```python
"""Tests for From Pre-Genesis to MSS-N."""

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/BellMixture.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/BellMixture.lean`
- sha256: `c6700c6d3bf65e54877739c757b68aab6540f6f63eac1c6620142c1491547b15`
- words: 744

```lean
import BellPair
import Init.GrindInstances.Ring.Rat

/-! The missed CHSH orientation is bounded for every normalized nonnegative
rational mixture of deterministic four-output assignments. The bound is a
mathematical statement about this declared finite model, without physical claims. -/
namespace PreMssn.BellMixture
open BellPair

abbrev Assignment := Bool × Bool × Bool × Bool

def assignments : List Assignment :=
  [false,true].flatMap fun a0 => [false,true].flatMap fun a1 =>
    [false,true].flatMap fun b0 => [false,true].map fun b1 => (a0,a1,b0,b1)

theorem assignment_mem (a : Assignment) : a ∈ assignments := by
  rcases a with ⟨a0,a1,b0,b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel

theorem assignment_enumeration : assignments.Nodup ∧ assignments.length = 16 := by decide +kernel

def correlation (a : Assignment) (x y : Bool) : Rat :=
  (sign (if x then a.2.1 else a.1) : Rat) *
    (sign (if y then a.2.2.2 else a.2.2.1) : Rat)

def score (a : Assignment) : Rat :=
  correlation a false false + correlation a false true -
    correlation a true false + correlation a true true

theorem deterministic_score_bound (a : Assignment) : score a ≤ 2 := by
  rcases a with ⟨a0,a1,b0,b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide +kernel

structure Distribution where
  weight : Assignment → Rat
  nonnegative : ∀ a, 0 ≤ weight a
  normalized : (assignments.map weight).sum = 1

def mixedCorrelation (p : Distribution) (x y : Bool) : Rat :=
  (assignments.map (fun a => p.weight a * correlation a x y)).sum

def mixedScore (p : Distribution) : Rat :=
  mixedCorrelation p false false + mixedCorrelation p false true -
    mixedCorrelation p true false + mixedCorrelation p true true

theorem sum_score (xs : List Assignment) (weight : Assignment → Rat) :
    (xs.map (fun a => weight a * score a)).sum =
      (xs.map (fun a => weight a * correlation a false false)).sum +
      (xs.map (fun a => weight a * correlation a false true)).sum -
      (xs.map (fun a => weight a * correlation a true false)).sum +
      (xs.map (fun a => weight a * correlation a true true)).sum := by
  induction xs with
  | nil =>
    change (0 : Rat) = 0+0-0+0
    decide +kernel
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    unfold score
    grind

theorem sum_le_sum (xs : List Assignment) (f g : Assignment → Rat)
    (h : ∀ a, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Rat.le_trans ((Rat.add_le_add_right).mpr (h a))
      ((Rat.add_le_add_left).mpr ih)

theorem sum_scaled (xs : List Assignment) (weight : Assignment → Rat) :
    (xs.map (fun a => weight a * 2)).sum = (xs.map weight).sum * 2 := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Rat.add_mul]

/-- Convex mixtures cannot increase this oriented deterministic CHSH bound. -/
theorem mixed_score_bound (p : Distribution) : mixedScore p ≤ 2 := by
  have h := sum_le_sum assignments (fun a => p.weight a * score a)
    (fun a => p.weight a * 2)
    (fun a => Rat.mul_le_mul_of_nonneg_left (deterministic_score_bound a) (p.nonnegative a))
  rw [sum_scaled, p.normalized] at h
  unfold mixedScore mixedCorrelation
  rw [← sum_score assignments p.weight]
  simpa only [Rat.one_mul] using h

theorem target_has_no_joint_distribution (p : Distribution) :
    ¬(mixedCorrelation p false false = 1 ∧ mixedCorrelation p false true = 1 ∧
      mixedCorrelation p true false = -1 ∧ mixedCorrelation p true true = 1) := by
  rintro ⟨h00,h01,h10,h11⟩
  have h := mixed_score_bound p
  unfold mixedScore at h
  rw [h00,h01,h10,h11] at h
  exact (by decide +kernel : ¬((1 : Rat)+1-(-1)+1 ≤ 2)) h

/-- Runtime inputs are nonnegative integer masses in the displayed sixteen-state
order. Accepted inputs construct the very distribution used in the theorem. -/
def fromWeights (weights : List Int) : Option Distribution := do
  if weights.length != 16 || weights.any (fun w => w < 0) || weights.sum ≤ 0 then return ← none
  let weight := fun a : Assignment => (weights.getD (assignments.idxOf a) 0 : Rat) / (weights.sum : Rat)
  if hn : assignments.all (fun a => decide (0 ≤ weight a)) = true then
    if hz : (assignments.map weight).sum = 1 then
      some ⟨weight, fun a => of_decide_eq_true
        ((List.all_eq_true.mp hn) a (assignment_mem a)), hz⟩
    else none
  else none

def runtimeCorrelations (p : Distribution) : List Rat :=
  [mixedCorrelation p false false, mixedCorrelation p false true,
    mixedCorrelation p true false, mixedCorrelation p true true, mixedScore p]

end PreMssn.BellMixture

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/BellPair.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/BellPair.lean`
- sha256: `5b3f2e6a89d88d3f650de9c9f103f7b2e537cd4b1d3b45876c50baef0aa2f6ef`
- words: 811

```lean
import Paper
import Init.Data.Rat

/-! Exact rational uniform-marginal pair distributions for the missed CHSH
orientation. Boolean output labels are connected explicitly to integer signs.
No physical realization or unrestricted contextuality theorem is asserted. -/
namespace PreMssn.BellPair

def sign (b : Bool) : Int := if b then -1 else 1

theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> decide

theorem integer_sign_product (a0 a1 b0 b1 : Bool) :
    (sign a0 * sign b0) * (sign a0 * sign b1) *
      (sign a1 * sign b0) * (sign a1 * sign b1) = 1 := by
  rw [Int.mul_assoc ((sign a0 * sign b0) * (sign a0 * sign b1))
    (sign a1 * sign b0) (sign a1 * sign b1)]
  rw [← sign_xor, ← sign_xor, ← sign_xor, ← sign_xor,
    ← sign_xor, ← sign_xor, ← sign_xor, deterministic_sign_product]
  rfl

theorem sign_representation (x : Int) (h : x = 1 ∨ x = -1) : ∃ b, sign b = x := by
  rcases h with h | h
  · exact ⟨false, h.symm⟩
  · exact ⟨true, h.symm⟩

theorem arbitrary_integer_sign_product (a0 a1 b0 b1 : Int)
    (ha0 : a0 = 1 ∨ a0 = -1) (ha1 : a1 = 1 ∨ a1 = -1)
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) :
    (a0*b0) * (a0*b1) * (a1*b0) * (a1*b1) = 1 := by
  obtain ⟨a, rfl⟩ := sign_representation a0 ha0
  obtain ⟨a', rfl⟩ := sign_representation a1 ha1
  obtain ⟨b, rfl⟩ := sign_representation b0 hb0
  obtain ⟨b', rfl⟩ := sign_representation b1 hb1
  exact integer_sign_product a a' b b'

theorem target_has_no_deterministic_integer_assignment (a0 a1 b0 b1 : Int)
    (ha0 : a0 = 1 ∨ a0 = -1) (ha1 : a1 = 1 ∨ a1 = -1)
    (hb0 : b0 = 1 ∨ b0 = -1) (hb1 : b1 = 1 ∨ b1 = -1) :
    ¬(a0*b0 = 1 ∧ a0*b1 = 1 ∧ a1*b0 = -1 ∧ a1*b1 = 1) := by
  rintro ⟨h00, h01, h10, h11⟩
  have hp := arbitrary_integer_sign_product a0 a1 b0 b1 ha0 ha1 hb0 hb1
  rw [h00, h01, h10, h11] at hp
  contradiction

structure PairDistribution where
  probability : Bool → Bool → Rat
  nonnegative : ∀ a b, 0 ≤ probability a b
  normalized : probability false false + probability false true +
    probability true false + probability true true = 1

def pairProbability (negative a b : Bool) : Rat :=
  if Bool.xor a b == negative then (1 : Rat) / 2 else 0

def pairDistribution (negative : Bool) : PairDistribution where
  probability := pairProbability negative
  nonnegative a b := by cases negative <;> cases a <;> cases b <;> decide +kernel
  normalized := by cases negative <;> decide +kernel

theorem uniform_first_marginal (negative a : Bool) :
    (pairDistribution negative).probability a false +
      (pairDistribution negative).probability a true = (1 : Rat) / 2 := by
  cases negative <;> cases a <;> decide +kernel

theorem uniform_second_marginal (negative b : Bool) :
    (pairDistribution negative).probability false b +
      (pairDistribution negative).probability true b = (1 : Rat) / 2 := by
  cases negative <;> cases b <;> decide +kernel

def expectation (p : PairDistribution) : Rat :=
  (sign false : Rat) * (sign false : Rat) * p.probability false false +
  (sign false : Rat) * (sign true : Rat) * p.probability false true +
  (sign true : Rat) * (sign false : Rat) * p.probability true false +
  (sign true : Rat) * (sign true : Rat) * p.probability true true

theorem pair_correlation (negative : Bool) :
    expectation (pairDistribution negative) = (sign negative : Rat) := by
  cases negative <;> decide +kernel

def model (x y : Bool) : PairDistribution := pairDistribution (x && !y)

theorem model_correlations :
    (expectation (model false false), expectation (model false true),
      expectation (model true false), expectation (model true true)) =
    ((1 : Rat), (1 : Rat), (-1 : Rat), (1 : Rat)) := by decide +kernel

theorem model_uniform_marginals (x y a b : Bool) :
    ((model x y).probability a false + (model x y).probability a true = (1 : Rat) / 2) ∧
    ((model x y).probability false b + (model x y).probability true b = (1 : Rat) / 2) :=
  ⟨uniform_first_marginal _ _, uniform_second_marginal _ _⟩

/-- Replay order is (false,false), (false,true), (true,false), (true,true),
with common denominator 2. -/
def numerators (negative : Bool) : List Int :=
  if negative then [0,1,1,0] else [1,0,0,1]

theorem numerators_represent_distribution (negative : Bool) :
    (pairDistribution negative).probability false false = ((numerators negative).getD 0 0 : Rat) / 2 ∧
    (pairDistribution negative).probability false true = ((numerators negative).getD 1 0 : Rat) / 2 ∧
    (pairDistribution negative).probability true false = ((numerators negative).getD 2 0 : Rat) / 2 ∧
    (pairDistribution negative).probability true true = ((numerators negative).getD 3 0 : Rat) / 2 := by
  cases negative <;> decide +kernel

end PreMssn.BellPair

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Census.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Census.lean`
- sha256: `bd2a80a32abf6d2712897959805ab7bd6fa59aa16ec5f411934c2ec4d36b0be1`
- words: 10059

```lean
/-
Deterministic census generated by replay_lean_axiom_census.py.
Replays declarations named in lean4/axiom_report.txt.
Standalone build: lake build
Standalone replay: lake env lean Census.lean
-/
import Paper
import Homology
import FreeAbelian
import FreeGroup
import FreeWord
import WedgeHomology
import IntegerAction
import FiniteCoordinates
import GraphHomology
import GraphExtensions
import UnionComponents
import GraphRetraction
import TriangleHomology
import TriangleDegree
import Cochain
import ChainHomotopy
import Observation
import DiscreteCategory
import BellPair
import BellMixture
import WordRecovery
import Replay
import SnSyntax
import SnCarrier
import SnTheorems
import MssnSyntax
import MssnObstructionDetector
import MssnFiniteAlgebra
import MssnSimplicialGauge
import MssnSmithNormalForm
import MssnQuantumTransfer

#print axioms MssnFiniteAlgebra.InvolutionPair
#print axioms MssnFiniteAlgebra.InvolutionPair._sizeOf_1
#print axioms MssnFiniteAlgebra.InvolutionPair._sizeOf_inst
#print axioms MssnFiniteAlgebra.InvolutionPair.action_eq
#print axioms MssnFiniteAlgebra.InvolutionPair.c1
#print axioms MssnFiniteAlgebra.InvolutionPair.c2
#print axioms MssnFiniteAlgebra.InvolutionPair.casesOn
#print axioms MssnFiniteAlgebra.InvolutionPair.ctorIdx
#print axioms MssnFiniteAlgebra.InvolutionPair.mk
#print axioms MssnFiniteAlgebra.InvolutionPair.mk._flat_ctor
#print axioms MssnFiniteAlgebra.InvolutionPair.mk.inj
#print axioms MssnFiniteAlgebra.InvolutionPair.mk.injEq
#print axioms MssnFiniteAlgebra.InvolutionPair.mk.noConfusion
#print axioms MssnFiniteAlgebra.InvolutionPair.mk.sizeOf_spec
#print axioms MssnFiniteAlgebra.InvolutionPair.noConfusion
#print axioms MssnFiniteAlgebra.InvolutionPair.noConfusionType
#print axioms MssnFiniteAlgebra.InvolutionPair.rec
#print axioms MssnFiniteAlgebra.InvolutionPair.recOn
#print axioms MssnFiniteAlgebra.InvolutionPair.sign_rev
#print axioms MssnFiniteAlgebra.Mat2x2
#print axioms MssnFiniteAlgebra.Mat2x2._sizeOf_1
#print axioms MssnFiniteAlgebra.Mat2x2._sizeOf_inst
#print axioms MssnFiniteAlgebra.Mat2x2.a11
#print axioms MssnFiniteAlgebra.Mat2x2.a12
#print axioms MssnFiniteAlgebra.Mat2x2.a21
#print axioms MssnFiniteAlgebra.Mat2x2.a22
#print axioms MssnFiniteAlgebra.Mat2x2.add
#print axioms MssnFiniteAlgebra.Mat2x2.casesOn
#print axioms MssnFiniteAlgebra.Mat2x2.ctorIdx
#print axioms MssnFiniteAlgebra.Mat2x2.mk
#print axioms MssnFiniteAlgebra.Mat2x2.mk._flat_ctor
#print axioms MssnFiniteAlgebra.Mat2x2.mk.inj
#print axioms MssnFiniteAlgebra.Mat2x2.mk.injEq
#print axioms MssnFiniteAlgebra.Mat2x2.mk.noConfusion
#print axioms MssnFiniteAlgebra.Mat2x2.mk.sizeOf_spec
#print axioms MssnFiniteAlgebra.Mat2x2.mul
#print axioms MssnFiniteAlgebra.Mat2x2.noConfusion
#print axioms MssnFiniteAlgebra.Mat2x2.noConfusionType
#print axioms MssnFiniteAlgebra.Mat2x2.one
#print axioms MssnFiniteAlgebra.Mat2x2.rec
#print axioms MssnFiniteAlgebra.Mat2x2.recOn
#print axioms MssnFiniteAlgebra.Mat2x2.sub
#print axioms MssnFiniteAlgebra.Mat2x2.trace
#print axioms MssnFiniteAlgebra.Mat2x2.zero
#print axioms MssnFiniteAlgebra.SignedConfig
#print axioms MssnFiniteAlgebra.SignedConfig._sizeOf_1
#print axioms MssnFiniteAlgebra.SignedConfig._sizeOf_inst
#print axioms MssnFiniteAlgebra.SignedConfig.action
#print axioms MssnFiniteAlgebra.SignedConfig.casesOn
#print axioms MssnFiniteAlgebra.SignedConfig.ctorIdx
#print axioms MssnFiniteAlgebra.SignedConfig.id
#print axioms MssnFiniteAlgebra.SignedConfig.mk
#print axioms MssnFiniteAlgebra.SignedConfig.mk._flat_ctor
#print axioms MssnFiniteAlgebra.SignedConfig.mk.inj
#print axioms MssnFiniteAlgebra.SignedConfig.mk.injEq
#print axioms MssnFiniteAlgebra.SignedConfig.mk.noConfusion
#print axioms MssnFiniteAlgebra.SignedConfig.mk.sizeOf_spec
#print axioms MssnFiniteAlgebra.SignedConfig.noConfusion
#print axioms MssnFiniteAlgebra.SignedConfig.noConfusionType
#print axioms MssnFiniteAlgebra.SignedConfig.rec
#print axioms MssnFiniteAlgebra.SignedConfig.recOn
#print axioms MssnFiniteAlgebra.SignedConfig.sign
#print axioms MssnFiniteAlgebra.anyonInvolutionF
#print axioms MssnFiniteAlgebra.anyon_involution_f_squared_is_identity
#print axioms MssnFiniteAlgebra.bracket
#print axioms MssnFiniteAlgebra.discrete_matrices_do_not_commute
#print axioms MssnFiniteAlgebra.heisenberg_trace_obstruction
#print axioms MssnFiniteAlgebra.heisenberg_trace_obstruction._proof_1_1
#print axioms MssnFiniteAlgebra.heisenberg_trace_obstruction._proof_1_2
#print axioms MssnFiniteAlgebra.instAddMat2x2
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2.decEq
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2.decEq._proof_1
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2.decEq._proof_2
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2.decEq._proof_3
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2.decEq._proof_4
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2.decEq._proof_5
#print axioms MssnFiniteAlgebra.instDecidableEqMat2x2.decEq.match_1
#print axioms MssnFiniteAlgebra.instDecidableEqSignedConfig
#print axioms MssnFiniteAlgebra.instDecidableEqSignedConfig.decEq
#print axioms MssnFiniteAlgebra.instDecidableEqSignedConfig.decEq._proof_1
#print axioms MssnFiniteAlgebra.instDecidableEqSignedConfig.decEq._proof_2
#print axioms MssnFiniteAlgebra.instDecidableEqSignedConfig.decEq._proof_3
#print axioms MssnFiniteAlgebra.instDecidableEqSignedConfig.decEq._proof_4
#print axioms MssnFiniteAlgebra.instDecidableEqSignedConfig.decEq.match_1
#print axioms MssnFiniteAlgebra.instMulMat2x2
#print axioms MssnFiniteAlgebra.instReprMat2x2
#print axioms MssnFiniteAlgebra.instReprMat2x2.repr
#print axioms MssnFiniteAlgebra.instReprSignedConfig
#print axioms MssnFiniteAlgebra.instReprSignedConfig.repr
#print axioms MssnFiniteAlgebra.instSubMat2x2
#print axioms MssnFiniteAlgebra.involution_pair_net_sign
#print axioms MssnFiniteAlgebra.involution_pair_net_sign._proof_1_1
#print axioms MssnFiniteAlgebra.involution_pair_sum_cancels
#print axioms MssnFiniteAlgebra.involution_pair_sum_cancels._proof_1_1
#print axioms MssnFiniteAlgebra.jacobiSum
#print axioms MssnFiniteAlgebra.mat2x2_trace_commutator_zero
#print axioms MssnFiniteAlgebra.mat2x2_trace_commutator_zero._proof_1_1
#print axioms MssnFiniteAlgebra.matX
#print axioms MssnFiniteAlgebra.matY
#print axioms MssnFiniteAlgebra.matZ
#print axioms MssnFiniteAlgebra.pauli_basis_jacobi_identity
#print axioms MssnObstruction.PState
#print axioms MssnObstruction.PState._sizeOf_1
#print axioms MssnObstruction.PState._sizeOf_inst
#print axioms MssnObstruction.PState.casesOn
#print axioms MssnObstruction.PState.ctorIdx
#print axioms MssnObstruction.PState.mk
#print axioms MssnObstruction.PState.mk._flat_ctor
#print axioms MssnObstruction.PState.mk.inj
#print axioms MssnObstruction.PState.mk.injEq
#print axioms MssnObstruction.PState.mk.noConfusion
#print axioms MssnObstruction.PState.mk.sizeOf_spec
#print axioms MssnObstruction.PState.noConfusion
#print axioms MssnObstruction.PState.noConfusionType
#print axioms MssnObstruction.PState.obs
#print axioms MssnObstruction.PState.prot
#print axioms MssnObstruction.PState.rec
#print axioms MssnObstruction.PState.recOn
#print axioms MssnObstruction.PState.wit
#print axioms MssnObstruction.activeDemandPressure
#print axioms MssnObstruction.activeDemandPressure.match_1
#print axioms MssnObstruction.candidateLiftCondition
#print axioms MssnObstruction.chasmState
#print axioms MssnObstruction.chasm_0d_obstruction_certified
#print axioms MssnObstruction.circulation_flux_obstruction
#print axioms MssnObstruction.cycleCirculation
#print axioms MssnObstruction.cycle_circulation_coboundary_vanishes
#print axioms MssnObstruction.cycle_circulation_coboundary_vanishes._proof_1_1
#print axioms MssnObstruction.d0_coboundary
#print axioms MssnObstruction.declaredP
#print axioms MssnObstruction.declaredP.match_1
#print axioms MssnObstruction.instDecidableEqPState
#print axioms MssnObstruction.instDecidableEqPState.decEq
#print axioms MssnObstruction.instDecidableEqPState.decEq._proof_1
#print axioms MssnObstruction.instDecidableEqPState.decEq._proof_2
#print axioms MssnObstruction.instDecidableEqPState.decEq._proof_3
#print axioms MssnObstruction.instDecidableEqPState.decEq._proof_4
#print axioms MssnObstruction.instDecidableEqPState.decEq.match_1
#print axioms MssnObstruction.instReprPState
#print axioms MssnObstruction.instReprPState.repr
#print axioms MssnObstruction.no_scalar_potential_for_unit_flux
#print axioms MssnObstruction.obstP
#print axioms MssnObstruction.obstP_factors
#print axioms MssnObstruction.obst_of_gates
#print axioms MssnObstruction.positive_pressure_and_flag_satisfy_condition
#print axioms MssnObstruction.protectedP
#print axioms MssnObstruction.retainedP
#print axioms MssnObstruction.zeroDeclP
#print axioms MssnObstruction.zeroP
#print axioms MssnObstruction.zero_pressure_fails_candidate_condition
#print axioms MssnPresentation.Bitstream
#print axioms MssnPresentation.Bitstream._sizeOf_1
#print axioms MssnPresentation.Bitstream._sizeOf_inst
#print axioms MssnPresentation.Bitstream.bits
#print axioms MssnPresentation.Bitstream.casesOn
#print axioms MssnPresentation.Bitstream.ctorIdx
#print axioms MssnPresentation.Bitstream.mk
#print axioms MssnPresentation.Bitstream.mk._flat_ctor
#print axioms MssnPresentation.Bitstream.mk.inj
#print axioms MssnPresentation.Bitstream.mk.injEq
#print axioms MssnPresentation.Bitstream.mk.noConfusion
#print axioms MssnPresentation.Bitstream.mk.sizeOf_spec
#print axioms MssnPresentation.Bitstream.noConfusion
#print axioms MssnPresentation.Bitstream.noConfusionType
#print axioms MssnPresentation.Bitstream.rec
#print axioms MssnPresentation.Bitstream.recOn
#print axioms MssnPresentation.Bitstream.toWire
#print axioms MssnPresentation.Direction
#print axioms MssnPresentation.Direction._sizeOf_1
#print axioms MssnPresentation.Direction._sizeOf_inst
#print axioms MssnPresentation.Direction.bwd
#print axioms MssnPresentation.Direction.bwd.elim
#print axioms MssnPresentation.Direction.bwd.sizeOf_spec
#print axioms MssnPresentation.Direction.casesOn
#print axioms MssnPresentation.Direction.ctorElim
#print axioms MssnPresentation.Direction.ctorElimType
#print axioms MssnPresentation.Direction.ctorIdx
#print axioms MssnPresentation.Direction.fwd
#print axioms MssnPresentation.Direction.fwd.elim
#print axioms MssnPresentation.Direction.fwd.sizeOf_spec
#print axioms MssnPresentation.Direction.noConfusion
#print axioms MssnPresentation.Direction.noConfusionType
#print axioms MssnPresentation.Direction.ofNat
#print axioms MssnPresentation.Direction.ofNat_ctorIdx
#print axioms MssnPresentation.Direction.rec
#print axioms MssnPresentation.Direction.recOn
#print axioms MssnPresentation.Direction.toCtorIdx
#print axioms MssnPresentation.Direction.toWire
#print axioms MssnPresentation.EdgeWeightPath
#print axioms MssnPresentation.EdgeWeightPath._sizeOf_1
#print axioms MssnPresentation.EdgeWeightPath._sizeOf_inst
#print axioms MssnPresentation.EdgeWeightPath.casesOn
#print axioms MssnPresentation.EdgeWeightPath.ctorIdx
#print axioms MssnPresentation.EdgeWeightPath.head
#print axioms MssnPresentation.EdgeWeightPath.mk
#print axioms MssnPresentation.EdgeWeightPath.mk._flat_ctor
#print axioms MssnPresentation.EdgeWeightPath.mk.inj
#print axioms MssnPresentation.EdgeWeightPath.mk.injEq
#print axioms MssnPresentation.EdgeWeightPath.mk.noConfusion
#print axioms MssnPresentation.EdgeWeightPath.mk.sizeOf_spec
#print axioms MssnPresentation.EdgeWeightPath.noConfusion
#print axioms MssnPresentation.EdgeWeightPath.noConfusionType
#print axioms MssnPresentation.EdgeWeightPath.rec
#print axioms MssnPresentation.EdgeWeightPath.recOn
#print axioms MssnPresentation.EdgeWeightPath.steps
#print axioms MssnPresentation.EdgeWeightPath.toWire
#print axioms MssnPresentation.EdgeWeightPath.toWire.match_1
#print axioms MssnPresentation.Glyph
#print axioms MssnPresentation.Glyph._sizeOf_1
#print axioms MssnPresentation.Glyph._sizeOf_inst
#print axioms MssnPresentation.Glyph.casesOn
#print axioms MssnPresentation.Glyph.ctorElim
#print axioms MssnPresentation.Glyph.ctorElimType
#print axioms MssnPresentation.Glyph.ctorIdx
#print axioms MssnPresentation.Glyph.digit
#print axioms MssnPresentation.Glyph.digit.elim
#print axioms MssnPresentation.Glyph.digit.inj
#print axioms MssnPresentation.Glyph.digit.injEq
#print axioms MssnPresentation.Glyph.digit.noConfusion
#print axioms MssnPresentation.Glyph.digit.sizeOf_spec
#print axioms MssnPresentation.Glyph.latin
#print axioms MssnPresentation.Glyph.latin.elim
#print axioms MssnPresentation.Glyph.latin.inj
#print axioms MssnPresentation.Glyph.latin.injEq
#print axioms MssnPresentation.Glyph.latin.noConfusion
#print axioms MssnPresentation.Glyph.latin.sizeOf_spec
#print axioms MssnPresentation.Glyph.noConfusion
#print axioms MssnPresentation.Glyph.noConfusionType
#print axioms MssnPresentation.Glyph.rec
#print axioms MssnPresentation.Glyph.recOn
#print axioms MssnPresentation.Glyph.toString
#print axioms MssnPresentation.GlyphPath
#print axioms MssnPresentation.GlyphPath._sizeOf_1
#print axioms MssnPresentation.GlyphPath._sizeOf_inst
#print axioms MssnPresentation.GlyphPath.casesOn
#print axioms MssnPresentation.GlyphPath.ctorIdx
#print axioms MssnPresentation.GlyphPath.head
#print axioms MssnPresentation.GlyphPath.mk
#print axioms MssnPresentation.GlyphPath.mk._flat_ctor
#print axioms MssnPresentation.GlyphPath.mk.inj
#print axioms MssnPresentation.GlyphPath.mk.injEq
#print axioms MssnPresentation.GlyphPath.mk.noConfusion
#print axioms MssnPresentation.GlyphPath.mk.sizeOf_spec
#print axioms MssnPresentation.GlyphPath.noConfusion
#print axioms MssnPresentation.GlyphPath.noConfusionType
#print axioms MssnPresentation.GlyphPath.rec
#print axioms MssnPresentation.GlyphPath.recOn
#print axioms MssnPresentation.GlyphPath.steps
#print axioms MssnPresentation.GlyphPath.toWire
#print axioms MssnPresentation.GlyphPath.toWire.match_1
#print axioms MssnPresentation.GlyphSequence
#print axioms MssnPresentation.GlyphSequence._sizeOf_1
#print axioms MssnPresentation.GlyphSequence._sizeOf_inst
#print axioms MssnPresentation.GlyphSequence.casesOn
#print axioms MssnPresentation.GlyphSequence.ctorIdx
#print axioms MssnPresentation.GlyphSequence.head
#print axioms MssnPresentation.GlyphSequence.mk
#print axioms MssnPresentation.GlyphSequence.mk._flat_ctor
#print axioms MssnPresentation.GlyphSequence.mk.inj
#print axioms MssnPresentation.GlyphSequence.mk.injEq
#print axioms MssnPresentation.GlyphSequence.mk.noConfusion
#print axioms MssnPresentation.GlyphSequence.mk.sizeOf_spec
#print axioms MssnPresentation.GlyphSequence.noConfusion
#print axioms MssnPresentation.GlyphSequence.noConfusionType
#print axioms MssnPresentation.GlyphSequence.rec
#print axioms MssnPresentation.GlyphSequence.recOn
#print axioms MssnPresentation.GlyphSequence.tail
#print axioms MssnPresentation.GlyphSequence.toWire
#print axioms MssnPresentation.HeadTerm
#print axioms MssnPresentation.HeadTerm._sizeOf_1
#print axioms MssnPresentation.HeadTerm._sizeOf_2
#print axioms MssnPresentation.HeadTerm._sizeOf_2_eq
#print axioms MssnPresentation.HeadTerm._sizeOf_inst
#print axioms MssnPresentation.HeadTerm.app
#print axioms MssnPresentation.HeadTerm.app.elim
#print axioms MssnPresentation.HeadTerm.app.inj
#print axioms MssnPresentation.HeadTerm.app.injEq
#print axioms MssnPresentation.HeadTerm.app.noConfusion
#print axioms MssnPresentation.HeadTerm.app.sizeOf_spec
#print axioms MssnPresentation.HeadTerm.atom
#print axioms MssnPresentation.HeadTerm.atom.elim
#print axioms MssnPresentation.HeadTerm.atom.inj
#print axioms MssnPresentation.HeadTerm.atom.injEq
#print axioms MssnPresentation.HeadTerm.atom.noConfusion
#print axioms MssnPresentation.HeadTerm.atom.sizeOf_spec
#print axioms MssnPresentation.HeadTerm.below
#print axioms MssnPresentation.HeadTerm.below_1
#print axioms MssnPresentation.HeadTerm.brecOn
#print axioms MssnPresentation.HeadTerm.brecOn.eq
#print axioms MssnPresentation.HeadTerm.brecOn.go
#print axioms MssnPresentation.HeadTerm.brecOn_1
#print axioms MssnPresentation.HeadTerm.brecOn_1.eq
#print axioms MssnPresentation.HeadTerm.brecOn_1.go
#print axioms MssnPresentation.HeadTerm.casesOn
#print axioms MssnPresentation.HeadTerm.ctorElim
#print axioms MssnPresentation.HeadTerm.ctorElimType
#print axioms MssnPresentation.HeadTerm.ctorIdx
#print axioms MssnPresentation.HeadTerm.noConfusion
#print axioms MssnPresentation.HeadTerm.noConfusionType
#print axioms MssnPresentation.HeadTerm.rec
#print axioms MssnPresentation.HeadTerm.recOn
#print axioms MssnPresentation.HeadTerm.rec_1
#print axioms MssnPresentation.HeadTerm.toWire
#print axioms MssnPresentation.HeadTerm.toWire._proof_1
#print axioms MssnPresentation.HeadTerm.toWire._proof_2
#print axioms MssnPresentation.HeadTerm.toWire._unsafe_rec
#print axioms MssnPresentation.HeadTerm.toWire.eq_def
#print axioms MssnPresentation.IncidenceItem
#print axioms MssnPresentation.IncidenceItem._sizeOf_1
#print axioms MssnPresentation.IncidenceItem._sizeOf_inst
#print axioms MssnPresentation.IncidenceItem.casesOn
#print axioms MssnPresentation.IncidenceItem.ctorIdx
#print axioms MssnPresentation.IncidenceItem.mk
#print axioms MssnPresentation.IncidenceItem.mk._flat_ctor
#print axioms MssnPresentation.IncidenceItem.mk.inj
#print axioms MssnPresentation.IncidenceItem.mk.injEq
#print axioms MssnPresentation.IncidenceItem.mk.noConfusion
#print axioms MssnPresentation.IncidenceItem.mk.sizeOf_spec
#print axioms MssnPresentation.IncidenceItem.noConfusion
#print axioms MssnPresentation.IncidenceItem.noConfusionType
#print axioms MssnPresentation.IncidenceItem.rec
#print axioms MssnPresentation.IncidenceItem.recOn
#print axioms MssnPresentation.IncidenceItem.srcHead
#print axioms MssnPresentation.IncidenceItem.srcTail
#print axioms MssnPresentation.IncidenceItem.tgtHead
#print axioms MssnPresentation.IncidenceItem.tgtTail
#print axioms MssnPresentation.IncidenceItem.toWire
#print axioms MssnPresentation.IncidenceList
#print axioms MssnPresentation.IncidenceList._sizeOf_1
#print axioms MssnPresentation.IncidenceList._sizeOf_inst
#print axioms MssnPresentation.IncidenceList.casesOn
#print axioms MssnPresentation.IncidenceList.ctorIdx
#print axioms MssnPresentation.IncidenceList.head
#print axioms MssnPresentation.IncidenceList.mk
#print axioms MssnPresentation.IncidenceList.mk._flat_ctor
#print axioms MssnPresentation.IncidenceList.mk.inj
#print axioms MssnPresentation.IncidenceList.mk.injEq
#print axioms MssnPresentation.IncidenceList.mk.noConfusion
#print axioms MssnPresentation.IncidenceList.mk.sizeOf_spec
#print axioms MssnPresentation.IncidenceList.noConfusion
#print axioms MssnPresentation.IncidenceList.noConfusionType
#print axioms MssnPresentation.IncidenceList.rec
#print axioms MssnPresentation.IncidenceList.recOn
#print axioms MssnPresentation.IncidenceList.tail
#print axioms MssnPresentation.IncidenceList.toWire
#print axioms MssnPresentation.LabelPath
#print axioms MssnPresentation.LabelPath._sizeOf_1
#print axioms MssnPresentation.LabelPath._sizeOf_inst
#print axioms MssnPresentation.LabelPath.casesOn
#print axioms MssnPresentation.LabelPath.ctorIdx
#print axioms MssnPresentation.LabelPath.head
#print axioms MssnPresentation.LabelPath.mk
#print axioms MssnPresentation.LabelPath.mk._flat_ctor
#print axioms MssnPresentation.LabelPath.mk.inj
#print axioms MssnPresentation.LabelPath.mk.injEq
#print axioms MssnPresentation.LabelPath.mk.noConfusion
#print axioms MssnPresentation.LabelPath.mk.sizeOf_spec
#print axioms MssnPresentation.LabelPath.noConfusion
#print axioms MssnPresentation.LabelPath.noConfusionType
#print axioms MssnPresentation.LabelPath.rec
#print axioms MssnPresentation.LabelPath.recOn
#print axioms MssnPresentation.LabelPath.steps
#print axioms MssnPresentation.LabelPath.toWire
#print axioms MssnPresentation.LabelPath.toWire.match_1
#print axioms MssnPresentation.LabelledPath
#print axioms MssnPresentation.LabelledPath._sizeOf_1
#print axioms MssnPresentation.LabelledPath._sizeOf_inst
#print axioms MssnPresentation.LabelledPath.casesOn
#print axioms MssnPresentation.LabelledPath.ctorIdx
#print axioms MssnPresentation.LabelledPath.head
#print axioms MssnPresentation.LabelledPath.mk
#print axioms MssnPresentation.LabelledPath.mk._flat_ctor
#print axioms MssnPresentation.LabelledPath.mk.inj
#print axioms MssnPresentation.LabelledPath.mk.injEq
#print axioms MssnPresentation.LabelledPath.mk.noConfusion
#print axioms MssnPresentation.LabelledPath.mk.sizeOf_spec
#print axioms MssnPresentation.LabelledPath.noConfusion
#print axioms MssnPresentation.LabelledPath.noConfusionType
#print axioms MssnPresentation.LabelledPath.rec
#print axioms MssnPresentation.LabelledPath.recOn
#print axioms MssnPresentation.LabelledPath.steps
#print axioms MssnPresentation.LabelledPath.toWire
#print axioms MssnPresentation.LabelledPath.toWire.match_1
#print axioms MssnPresentation.NestedTree
#print axioms MssnPresentation.NestedTree._sizeOf_1
#print axioms MssnPresentation.NestedTree._sizeOf_2
#print axioms MssnPresentation.NestedTree._sizeOf_2_eq
#print axioms MssnPresentation.NestedTree._sizeOf_inst
#print axioms MssnPresentation.NestedTree.below
#print axioms MssnPresentation.NestedTree.below_1
#print axioms MssnPresentation.NestedTree.brecOn
#print axioms MssnPresentation.NestedTree.brecOn.eq
#print axioms MssnPresentation.NestedTree.brecOn.go
#print axioms MssnPresentation.NestedTree.brecOn_1
#print axioms MssnPresentation.NestedTree.brecOn_1.eq
#print axioms MssnPresentation.NestedTree.brecOn_1.go
#print axioms MssnPresentation.NestedTree.casesOn
#print axioms MssnPresentation.NestedTree.ctorElim
#print axioms MssnPresentation.NestedTree.ctorElimType
#print axioms MssnPresentation.NestedTree.ctorIdx
#print axioms MssnPresentation.NestedTree.group
#print axioms MssnPresentation.NestedTree.group.elim
#print axioms MssnPresentation.NestedTree.group.inj
#print axioms MssnPresentation.NestedTree.group.injEq
#print axioms MssnPresentation.NestedTree.group.noConfusion
#print axioms MssnPresentation.NestedTree.group.sizeOf_spec
#print axioms MssnPresentation.NestedTree.leaf
#print axioms MssnPresentation.NestedTree.leaf.elim
#print axioms MssnPresentation.NestedTree.leaf.inj
#print axioms MssnPresentation.NestedTree.leaf.injEq
#print axioms MssnPresentation.NestedTree.leaf.noConfusion
#print axioms MssnPresentation.NestedTree.leaf.sizeOf_spec
#print axioms MssnPresentation.NestedTree.noConfusion
#print axioms MssnPresentation.NestedTree.noConfusionType
#print axioms MssnPresentation.NestedTree.rec
#print axioms MssnPresentation.NestedTree.recOn
#print axioms MssnPresentation.NestedTree.rec_1
#print axioms MssnPresentation.NestedTree.toWire
#print axioms MssnPresentation.NestedTree.toWire._proof_1
#print axioms MssnPresentation.NestedTree.toWire._proof_2
#print axioms MssnPresentation.NestedTree.toWire._unsafe_rec
#print axioms MssnPresentation.NestedTree.toWire.eq_def
#print axioms MssnPresentation.Octets
#print axioms MssnPresentation.Octets._sizeOf_1
#print axioms MssnPresentation.Octets._sizeOf_inst
#print axioms MssnPresentation.Octets.casesOn
#print axioms MssnPresentation.Octets.ctorIdx
#print axioms MssnPresentation.Octets.hex
#print axioms MssnPresentation.Octets.mk
#print axioms MssnPresentation.Octets.mk._flat_ctor
#print axioms MssnPresentation.Octets.mk.inj
#print axioms MssnPresentation.Octets.mk.injEq
#print axioms MssnPresentation.Octets.mk.noConfusion
#print axioms MssnPresentation.Octets.mk.sizeOf_spec
#print axioms MssnPresentation.Octets.noConfusion
#print axioms MssnPresentation.Octets.noConfusionType
#print axioms MssnPresentation.Octets.rec
#print axioms MssnPresentation.Octets.recOn
#print axioms MssnPresentation.Octets.toWire
#print axioms MssnPresentation.PathList
#print axioms MssnPresentation.PathList._sizeOf_1
#print axioms MssnPresentation.PathList._sizeOf_inst
#print axioms MssnPresentation.PathList.casesOn
#print axioms MssnPresentation.PathList.ctorIdx
#print axioms MssnPresentation.PathList.head
#print axioms MssnPresentation.PathList.mk
#print axioms MssnPresentation.PathList.mk._flat_ctor
#print axioms MssnPresentation.PathList.mk.inj
#print axioms MssnPresentation.PathList.mk.injEq
#print axioms MssnPresentation.PathList.mk.noConfusion
#print axioms MssnPresentation.PathList.mk.sizeOf_spec
#print axioms MssnPresentation.PathList.noConfusion
#print axioms MssnPresentation.PathList.noConfusionType
#print axioms MssnPresentation.PathList.rec
#print axioms MssnPresentation.PathList.recOn
#print axioms MssnPresentation.PathList.tail
#print axioms MssnPresentation.PathList.toWire
#print axioms MssnPresentation.PostfixTree
#print axioms MssnPresentation.PostfixTree._sizeOf_1
#print axioms MssnPresentation.PostfixTree._sizeOf_2
#print axioms MssnPresentation.PostfixTree._sizeOf_2_eq
#print axioms MssnPresentation.PostfixTree._sizeOf_3
#print axioms MssnPresentation.PostfixTree._sizeOf_inst
#print axioms MssnPresentation.PostfixTree.below
#print axioms MssnPresentation.PostfixTree.below_1
#print axioms MssnPresentation.PostfixTree.below_2
#print axioms MssnPresentation.PostfixTree.brecOn
#print axioms MssnPresentation.PostfixTree.brecOn.eq
#print axioms MssnPresentation.PostfixTree.brecOn.go
#print axioms MssnPresentation.PostfixTree.brecOn_1
#print axioms MssnPresentation.PostfixTree.brecOn_1.eq
#print axioms MssnPresentation.PostfixTree.brecOn_1.go
#print axioms MssnPresentation.PostfixTree.brecOn_2
#print axioms MssnPresentation.PostfixTree.brecOn_2.eq
#print axioms MssnPresentation.PostfixTree.brecOn_2.go
#print axioms MssnPresentation.PostfixTree.casesOn
#print axioms MssnPresentation.PostfixTree.ctorIdx
#print axioms MssnPresentation.PostfixTree.noConfusion
#print axioms MssnPresentation.PostfixTree.noConfusionType
#print axioms MssnPresentation.PostfixTree.node
#print axioms MssnPresentation.PostfixTree.node.inj
#print axioms MssnPresentation.PostfixTree.node.injEq
#print axioms MssnPresentation.PostfixTree.node.noConfusion
#print axioms MssnPresentation.PostfixTree.node.sizeOf_spec
#print axioms MssnPresentation.PostfixTree.rec
#print axioms MssnPresentation.PostfixTree.recOn
#print axioms MssnPresentation.PostfixTree.rec_1
#print axioms MssnPresentation.PostfixTree.rec_2
#print axioms MssnPresentation.PostfixTree.toWire
#print axioms MssnPresentation.PostfixTree.toWire._unsafe_rec
#print axioms MssnPresentation.PostfixTree.toWire.match_1
#print axioms MssnPresentation.PrefixTree
#print axioms MssnPresentation.PrefixTree._sizeOf_1
#print axioms MssnPresentation.PrefixTree._sizeOf_inst
#print axioms MssnPresentation.PrefixTree.below
#print axioms MssnPresentation.PrefixTree.branch
#print axioms MssnPresentation.PrefixTree.branch.elim
#print axioms MssnPresentation.PrefixTree.branch.inj
#print axioms MssnPresentation.PrefixTree.branch.injEq
#print axioms MssnPresentation.PrefixTree.branch.noConfusion
#print axioms MssnPresentation.PrefixTree.branch.sizeOf_spec
#print axioms MssnPresentation.PrefixTree.brecOn
#print axioms MssnPresentation.PrefixTree.brecOn.eq
#print axioms MssnPresentation.PrefixTree.brecOn.go
#print axioms MssnPresentation.PrefixTree.casesOn
#print axioms MssnPresentation.PrefixTree.ctorElim
#print axioms MssnPresentation.PrefixTree.ctorElimType
#print axioms MssnPresentation.PrefixTree.ctorIdx
#print axioms MssnPresentation.PrefixTree.leaf
#print axioms MssnPresentation.PrefixTree.leaf.elim
#print axioms MssnPresentation.PrefixTree.leaf.inj
#print axioms MssnPresentation.PrefixTree.leaf.injEq
#print axioms MssnPresentation.PrefixTree.leaf.noConfusion
#print axioms MssnPresentation.PrefixTree.leaf.sizeOf_spec
#print axioms MssnPresentation.PrefixTree.noConfusion
#print axioms MssnPresentation.PrefixTree.noConfusionType
#print axioms MssnPresentation.PrefixTree.rec
#print axioms MssnPresentation.PrefixTree.recOn
#print axioms MssnPresentation.PrefixTree.toWire
#print axioms MssnPresentation.PrefixTree.toWire._f
#print axioms MssnPresentation.PrefixTree.toWire._sunfold
#print axioms MssnPresentation.PrefixTree.toWire._unsafe_rec
#print axioms MssnPresentation.RewriteRule
#print axioms MssnPresentation.RewriteRule._sizeOf_1
#print axioms MssnPresentation.RewriteRule._sizeOf_inst
#print axioms MssnPresentation.RewriteRule.casesOn
#print axioms MssnPresentation.RewriteRule.ctorIdx
#print axioms MssnPresentation.RewriteRule.lhs
#print axioms MssnPresentation.RewriteRule.mk
#print axioms MssnPresentation.RewriteRule.mk._flat_ctor
#print axioms MssnPresentation.RewriteRule.mk.inj
#print axioms MssnPresentation.RewriteRule.mk.injEq
#print axioms MssnPresentation.RewriteRule.mk.noConfusion
#print axioms MssnPresentation.RewriteRule.mk.sizeOf_spec
#print axioms MssnPresentation.RewriteRule.noConfusion
#print axioms MssnPresentation.RewriteRule.noConfusionType
#print axioms MssnPresentation.RewriteRule.rec
#print axioms MssnPresentation.RewriteRule.recOn
#print axioms MssnPresentation.RewriteRule.rhs
#print axioms MssnPresentation.RewriteRule.toWire
#print axioms MssnPresentation.Scalar
#print axioms MssnPresentation.Scalar._sizeOf_1
#print axioms MssnPresentation.Scalar._sizeOf_inst
#print axioms MssnPresentation.Scalar.casesOn
#print axioms MssnPresentation.Scalar.ctorIdx
#print axioms MssnPresentation.Scalar.fracOrRatio
#print axioms MssnPresentation.Scalar.mk
#print axioms MssnPresentation.Scalar.mk._flat_ctor
#print axioms MssnPresentation.Scalar.mk.inj
#print axioms MssnPresentation.Scalar.mk.injEq
#print axioms MssnPresentation.Scalar.mk.noConfusion
#print axioms MssnPresentation.Scalar.mk.sizeOf_spec
#print axioms MssnPresentation.Scalar.noConfusion
#print axioms MssnPresentation.Scalar.noConfusionType
#print axioms MssnPresentation.Scalar.rec
#print axioms MssnPresentation.Scalar.recOn
#print axioms MssnPresentation.Scalar.sign
#print axioms MssnPresentation.Scalar.toWire
#print axioms MssnPresentation.Scalar.toWire.match_1
#print axioms MssnPresentation.Scalar.toWire.match_3
#print axioms MssnPresentation.Scalar.whole
#print axioms MssnPresentation.ScalarPath
#print axioms MssnPresentation.ScalarPath._sizeOf_1
#print axioms MssnPresentation.ScalarPath._sizeOf_inst
#print axioms MssnPresentation.ScalarPath.casesOn
#print axioms MssnPresentation.ScalarPath.ctorIdx
#print axioms MssnPresentation.ScalarPath.head
#print axioms MssnPresentation.ScalarPath.mk
#print axioms MssnPresentation.ScalarPath.mk._flat_ctor
#print axioms MssnPresentation.ScalarPath.mk.inj
#print axioms MssnPresentation.ScalarPath.mk.injEq
#print axioms MssnPresentation.ScalarPath.mk.noConfusion
#print axioms MssnPresentation.ScalarPath.mk.sizeOf_spec
#print axioms MssnPresentation.ScalarPath.noConfusion
#print axioms MssnPresentation.ScalarPath.noConfusionType
#print axioms MssnPresentation.ScalarPath.rec
#print axioms MssnPresentation.ScalarPath.recOn
#print axioms MssnPresentation.ScalarPath.steps
#print axioms MssnPresentation.ScalarPath.toWire
#print axioms MssnPresentation.ScalarPath.toWire.match_1
#print axioms MssnPresentation.ScalarVertex
#print axioms MssnPresentation.ScalarVertex._sizeOf_1
#print axioms MssnPresentation.ScalarVertex._sizeOf_inst
#print axioms MssnPresentation.ScalarVertex.casesOn
#print axioms MssnPresentation.ScalarVertex.ctorIdx
#print axioms MssnPresentation.ScalarVertex.label
#print axioms MssnPresentation.ScalarVertex.mk
#print axioms MssnPresentation.ScalarVertex.mk._flat_ctor
#print axioms MssnPresentation.ScalarVertex.mk.inj
#print axioms MssnPresentation.ScalarVertex.mk.injEq
#print axioms MssnPresentation.ScalarVertex.mk.noConfusion
#print axioms MssnPresentation.ScalarVertex.mk.sizeOf_spec
#print axioms MssnPresentation.ScalarVertex.noConfusion
#print axioms MssnPresentation.ScalarVertex.noConfusionType
#print axioms MssnPresentation.ScalarVertex.rec
#print axioms MssnPresentation.ScalarVertex.recOn
#print axioms MssnPresentation.ScalarVertex.scalar
#print axioms MssnPresentation.ScalarVertex.toWire
#print axioms MssnPresentation.SuffixList
#print axioms MssnPresentation.SuffixList._sizeOf_1
#print axioms MssnPresentation.SuffixList._sizeOf_inst
#print axioms MssnPresentation.SuffixList.casesOn
#print axioms MssnPresentation.SuffixList.ctorIdx
#print axioms MssnPresentation.SuffixList.head
#print axioms MssnPresentation.SuffixList.mk
#print axioms MssnPresentation.SuffixList.mk._flat_ctor
#print axioms MssnPresentation.SuffixList.mk.inj
#print axioms MssnPresentation.SuffixList.mk.injEq
#print axioms MssnPresentation.SuffixList.mk.noConfusion
#print axioms MssnPresentation.SuffixList.mk.sizeOf_spec
#print axioms MssnPresentation.SuffixList.noConfusion
#print axioms MssnPresentation.SuffixList.noConfusionType
#print axioms MssnPresentation.SuffixList.rec
#print axioms MssnPresentation.SuffixList.recOn
#print axioms MssnPresentation.SuffixList.tail
#print axioms MssnPresentation.SuffixList.toWire
#print axioms MssnPresentation.SuffixPath
#print axioms MssnPresentation.SuffixPath._sizeOf_1
#print axioms MssnPresentation.SuffixPath._sizeOf_inst
#print axioms MssnPresentation.SuffixPath.casesOn
#print axioms MssnPresentation.SuffixPath.ctorIdx
#print axioms MssnPresentation.SuffixPath.head
#print axioms MssnPresentation.SuffixPath.mk
#print axioms MssnPresentation.SuffixPath.mk._flat_ctor
#print axioms MssnPresentation.SuffixPath.mk.inj
#print axioms MssnPresentation.SuffixPath.mk.injEq
#print axioms MssnPresentation.SuffixPath.mk.noConfusion
#print axioms MssnPresentation.SuffixPath.mk.sizeOf_spec
#print axioms MssnPresentation.SuffixPath.noConfusion
#print axioms MssnPresentation.SuffixPath.noConfusionType
#print axioms MssnPresentation.SuffixPath.rec
#print axioms MssnPresentation.SuffixPath.recOn
#print axioms MssnPresentation.SuffixPath.steps
#print axioms MssnPresentation.SuffixPath.toWire
#print axioms MssnPresentation.SuffixPath.toWire.match_1
#print axioms MssnPresentation.SuffixVertex
#print axioms MssnPresentation.SuffixVertex._sizeOf_1
#print axioms MssnPresentation.SuffixVertex._sizeOf_inst
#print axioms MssnPresentation.SuffixVertex.casesOn
#print axioms MssnPresentation.SuffixVertex.ctorIdx
#print axioms MssnPresentation.SuffixVertex.digits
#print axioms MssnPresentation.SuffixVertex.label
#print axioms MssnPresentation.SuffixVertex.mk
#print axioms MssnPresentation.SuffixVertex.mk._flat_ctor
#print axioms MssnPresentation.SuffixVertex.mk.inj
#print axioms MssnPresentation.SuffixVertex.mk.injEq
#print axioms MssnPresentation.SuffixVertex.mk.noConfusion
#print axioms MssnPresentation.SuffixVertex.mk.sizeOf_spec
#print axioms MssnPresentation.SuffixVertex.noConfusion
#print axioms MssnPresentation.SuffixVertex.noConfusionType
#print axioms MssnPresentation.SuffixVertex.rec
#print axioms MssnPresentation.SuffixVertex.recOn
#print axioms MssnPresentation.SuffixVertex.toWire
#print axioms MssnPresentation.VectorPath
#print axioms MssnPresentation.VectorPath._sizeOf_1
#print axioms MssnPresentation.VectorPath._sizeOf_inst
#print axioms MssnPresentation.VectorPath.casesOn
#print axioms MssnPresentation.VectorPath.ctorIdx
#print axioms MssnPresentation.VectorPath.head
#print axioms MssnPresentation.VectorPath.mk
#print axioms MssnPresentation.VectorPath.mk._flat_ctor
#print axioms MssnPresentation.VectorPath.mk.inj
#print axioms MssnPresentation.VectorPath.mk.injEq
#print axioms MssnPresentation.VectorPath.mk.noConfusion
#print axioms MssnPresentation.VectorPath.mk.sizeOf_spec
#print axioms MssnPresentation.VectorPath.noConfusion
#print axioms MssnPresentation.VectorPath.noConfusionType
#print axioms MssnPresentation.VectorPath.rec
#print axioms MssnPresentation.VectorPath.recOn
#print axioms MssnPresentation.VectorPath.steps
#print axioms MssnPresentation.VectorPath.toWire
#print axioms MssnPresentation.VectorPath.toWire.match_1
#print axioms MssnPresentation.VectorVertex
#print axioms MssnPresentation.VectorVertex._sizeOf_1
#print axioms MssnPresentation.VectorVertex._sizeOf_inst
#print axioms MssnPresentation.VectorVertex.casesOn
#print axioms MssnPresentation.VectorVertex.ctorIdx
#print axioms MssnPresentation.VectorVertex.headCoord
#print axioms MssnPresentation.VectorVertex.label
#print axioms MssnPresentation.VectorVertex.mk
#print axioms MssnPresentation.VectorVertex.mk._flat_ctor
#print axioms MssnPresentation.VectorVertex.mk.inj
#print axioms MssnPresentation.VectorVertex.mk.injEq
#print axioms MssnPresentation.VectorVertex.mk.noConfusion
#print axioms MssnPresentation.VectorVertex.mk.sizeOf_spec
#print axioms MssnPresentation.VectorVertex.noConfusion
#print axioms MssnPresentation.VectorVertex.noConfusionType
#print axioms MssnPresentation.VectorVertex.rec
#print axioms MssnPresentation.VectorVertex.recOn
#print axioms MssnPresentation.VectorVertex.tailCoords
#print axioms MssnPresentation.VectorVertex.toWire
#print axioms MssnPresentation.WeightedLink
#print axioms MssnPresentation.WeightedLink._sizeOf_1
#print axioms MssnPresentation.WeightedLink._sizeOf_inst
#print axioms MssnPresentation.WeightedLink.casesOn
#print axioms MssnPresentation.WeightedLink.ctorIdx
#print axioms MssnPresentation.WeightedLink.dir
#print axioms MssnPresentation.WeightedLink.mk
#print axioms MssnPresentation.WeightedLink.mk._flat_ctor
#print axioms MssnPresentation.WeightedLink.mk.inj
#print axioms MssnPresentation.WeightedLink.mk.injEq
#print axioms MssnPresentation.WeightedLink.mk.noConfusion
#print axioms MssnPresentation.WeightedLink.mk.sizeOf_spec
#print axioms MssnPresentation.WeightedLink.noConfusion
#print axioms MssnPresentation.WeightedLink.noConfusionType
#print axioms MssnPresentation.WeightedLink.rec
#print axioms MssnPresentation.WeightedLink.recOn
#print axioms MssnPresentation.WeightedLink.toWire
#print axioms MssnPresentation.WeightedLink.weight
#print axioms MssnPresentation.Word
#print axioms MssnPresentation.Word._sizeOf_1
#print axioms MssnPresentation.Word._sizeOf_inst
#print axioms MssnPresentation.Word.casesOn
#print axioms MssnPresentation.Word.ctorIdx
#print axioms MssnPresentation.Word.head
#print axioms MssnPresentation.Word.mk
#print axioms MssnPresentation.Word.mk._flat_ctor
#print axioms MssnPresentation.Word.mk.inj
#print axioms MssnPresentation.Word.mk.injEq
#print axioms MssnPresentation.Word.mk.noConfusion
#print axioms MssnPresentation.Word.mk.sizeOf_spec
#print axioms MssnPresentation.Word.noConfusion
#print axioms MssnPresentation.Word.noConfusionType
#print axioms MssnPresentation.Word.rec
#print axioms MssnPresentation.Word.recOn
#print axioms MssnPresentation.Word.tail
#print axioms MssnPresentation.Word.toWire
#print axioms MssnPresentation.instDecidableEqBitstream
#print axioms MssnPresentation.instDecidableEqBitstream.decEq
#print axioms MssnPresentation.instDecidableEqBitstream.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqBitstream.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqBitstream.decEq.match_1
#print axioms MssnPresentation.instDecidableEqDirection
#print axioms MssnPresentation.instDecidableEqDirection._proof_1
#print axioms MssnPresentation.instDecidableEqDirection._proof_2
#print axioms MssnPresentation.instDecidableEqEdgeWeightPath
#print axioms MssnPresentation.instDecidableEqEdgeWeightPath.decEq
#print axioms MssnPresentation.instDecidableEqEdgeWeightPath.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqEdgeWeightPath.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqEdgeWeightPath.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqEdgeWeightPath.decEq.match_1
#print axioms MssnPresentation.instDecidableEqGlyph
#print axioms MssnPresentation.instDecidableEqGlyph.decEq
#print axioms MssnPresentation.instDecidableEqGlyph.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqGlyph.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqGlyph.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqGlyph.decEq._proof_4
#print axioms MssnPresentation.instDecidableEqGlyph.decEq._proof_5
#print axioms MssnPresentation.instDecidableEqGlyph.decEq._proof_6
#print axioms MssnPresentation.instDecidableEqGlyph.decEq.match_1
#print axioms MssnPresentation.instDecidableEqGlyphPath
#print axioms MssnPresentation.instDecidableEqGlyphPath.decEq
#print axioms MssnPresentation.instDecidableEqGlyphPath.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqGlyphPath.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqGlyphPath.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqGlyphPath.decEq.match_1
#print axioms MssnPresentation.instDecidableEqGlyphSequence
#print axioms MssnPresentation.instDecidableEqGlyphSequence.decEq
#print axioms MssnPresentation.instDecidableEqGlyphSequence.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqGlyphSequence.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqGlyphSequence.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqGlyphSequence.decEq.match_1
#print axioms MssnPresentation.instDecidableEqIncidenceItem
#print axioms MssnPresentation.instDecidableEqIncidenceItem.decEq
#print axioms MssnPresentation.instDecidableEqIncidenceItem.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqIncidenceItem.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqIncidenceItem.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqIncidenceItem.decEq._proof_4
#print axioms MssnPresentation.instDecidableEqIncidenceItem.decEq._proof_5
#print axioms MssnPresentation.instDecidableEqIncidenceItem.decEq.match_1
#print axioms MssnPresentation.instDecidableEqIncidenceList
#print axioms MssnPresentation.instDecidableEqIncidenceList.decEq
#print axioms MssnPresentation.instDecidableEqIncidenceList.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqIncidenceList.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqIncidenceList.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqIncidenceList.decEq.match_1
#print axioms MssnPresentation.instDecidableEqLabelPath
#print axioms MssnPresentation.instDecidableEqLabelPath.decEq
#print axioms MssnPresentation.instDecidableEqLabelPath.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqLabelPath.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqLabelPath.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqLabelPath.decEq.match_1
#print axioms MssnPresentation.instDecidableEqLabelledPath
#print axioms MssnPresentation.instDecidableEqLabelledPath.decEq
#print axioms MssnPresentation.instDecidableEqLabelledPath.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqLabelledPath.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqLabelledPath.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqLabelledPath.decEq.match_1
#print axioms MssnPresentation.instDecidableEqOctets
#print axioms MssnPresentation.instDecidableEqOctets.decEq
#print axioms MssnPresentation.instDecidableEqOctets.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqOctets.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqOctets.decEq.match_1
#print axioms MssnPresentation.instDecidableEqPathList
#print axioms MssnPresentation.instDecidableEqPathList.decEq
#print axioms MssnPresentation.instDecidableEqPathList.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqPathList.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqPathList.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqPathList.decEq.match_1
#print axioms MssnPresentation.instDecidableEqPrefixTree
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._f
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_4
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_5
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_6
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_7
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._proof_8
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._sunfold
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq._unsafe_rec
#print axioms MssnPresentation.instDecidableEqPrefixTree.decEq.match_1
#print axioms MssnPresentation.instDecidableEqRewriteRule
#print axioms MssnPresentation.instDecidableEqRewriteRule.decEq
#print axioms MssnPresentation.instDecidableEqRewriteRule.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqRewriteRule.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqRewriteRule.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqRewriteRule.decEq.match_1
#print axioms MssnPresentation.instDecidableEqScalar
#print axioms MssnPresentation.instDecidableEqScalar.decEq
#print axioms MssnPresentation.instDecidableEqScalar.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqScalar.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqScalar.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqScalar.decEq._proof_4
#print axioms MssnPresentation.instDecidableEqScalar.decEq.match_1
#print axioms MssnPresentation.instDecidableEqScalarPath
#print axioms MssnPresentation.instDecidableEqScalarPath.decEq
#print axioms MssnPresentation.instDecidableEqScalarPath.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqScalarPath.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqScalarPath.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqScalarPath.decEq.match_1
#print axioms MssnPresentation.instDecidableEqScalarVertex
#print axioms MssnPresentation.instDecidableEqScalarVertex.decEq
#print axioms MssnPresentation.instDecidableEqScalarVertex.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqScalarVertex.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqScalarVertex.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqScalarVertex.decEq.match_1
#print axioms MssnPresentation.instDecidableEqSuffixList
#print axioms MssnPresentation.instDecidableEqSuffixList.decEq
#print axioms MssnPresentation.instDecidableEqSuffixList.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqSuffixList.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqSuffixList.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqSuffixList.decEq.match_1
#print axioms MssnPresentation.instDecidableEqSuffixPath
#print axioms MssnPresentation.instDecidableEqSuffixPath.decEq
#print axioms MssnPresentation.instDecidableEqSuffixPath.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqSuffixPath.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqSuffixPath.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqSuffixPath.decEq.match_1
#print axioms MssnPresentation.instDecidableEqSuffixVertex
#print axioms MssnPresentation.instDecidableEqSuffixVertex.decEq
#print axioms MssnPresentation.instDecidableEqSuffixVertex.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqSuffixVertex.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqSuffixVertex.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqSuffixVertex.decEq.match_1
#print axioms MssnPresentation.instDecidableEqVectorPath
#print axioms MssnPresentation.instDecidableEqVectorPath.decEq
#print axioms MssnPresentation.instDecidableEqVectorPath.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqVectorPath.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqVectorPath.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqVectorPath.decEq.match_1
#print axioms MssnPresentation.instDecidableEqVectorVertex
#print axioms MssnPresentation.instDecidableEqVectorVertex.decEq
#print axioms MssnPresentation.instDecidableEqVectorVertex.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqVectorVertex.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqVectorVertex.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqVectorVertex.decEq._proof_4
#print axioms MssnPresentation.instDecidableEqVectorVertex.decEq.match_1
#print axioms MssnPresentation.instDecidableEqWeightedLink
#print axioms MssnPresentation.instDecidableEqWeightedLink.decEq
#print axioms MssnPresentation.instDecidableEqWeightedLink.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqWeightedLink.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqWeightedLink.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqWeightedLink.decEq.match_1
#print axioms MssnPresentation.instDecidableEqWord
#print axioms MssnPresentation.instDecidableEqWord.decEq
#print axioms MssnPresentation.instDecidableEqWord.decEq._proof_1
#print axioms MssnPresentation.instDecidableEqWord.decEq._proof_2
#print axioms MssnPresentation.instDecidableEqWord.decEq._proof_3
#print axioms MssnPresentation.instDecidableEqWord.decEq.match_1
#print axioms MssnPresentation.instReprBitstream
#print axioms MssnPresentation.instReprBitstream.repr
#print axioms MssnPresentation.instReprDirection
#print axioms MssnPresentation.instReprDirection.repr
#print axioms MssnPresentation.instReprDirection.repr.match_1
#print axioms MssnPresentation.instReprEdgeWeightPath
#print axioms MssnPresentation.instReprEdgeWeightPath.repr
#print axioms MssnPresentation.instReprGlyph
#print axioms MssnPresentation.instReprGlyph.repr
#print axioms MssnPresentation.instReprGlyph.repr.match_1
#print axioms MssnPresentation.instReprGlyphPath
#print axioms MssnPresentation.instReprGlyphPath.repr
#print axioms MssnPresentation.instReprGlyphSequence
#print axioms MssnPresentation.instReprGlyphSequence.repr
#print axioms MssnPresentation.instReprHeadTerm
#print axioms MssnPresentation.instReprHeadTerm.repr
#print axioms MssnPresentation.instReprHeadTerm.repr._unsafe_rec
#print axioms MssnPresentation.instReprHeadTerm.repr.match_1
#print axioms MssnPresentation.instReprIncidenceItem
#print axioms MssnPresentation.instReprIncidenceItem.repr
#print axioms MssnPresentation.instReprIncidenceList
#print axioms MssnPresentation.instReprIncidenceList.repr
#print axioms MssnPresentation.instReprLabelPath
#print axioms MssnPresentation.instReprLabelPath.repr
#print axioms MssnPresentation.instReprLabelledPath
#print axioms MssnPresentation.instReprLabelledPath.repr
#print axioms MssnPresentation.instReprNestedTree
#print axioms MssnPresentation.instReprNestedTree.repr
#print axioms MssnPresentation.instReprNestedTree.repr._unsafe_rec
#print axioms MssnPresentation.instReprNestedTree.repr.match_1
#print axioms MssnPresentation.instReprOctets
#print axioms MssnPresentation.instReprOctets.repr
#print axioms MssnPresentation.instReprPathList
#print axioms MssnPresentation.instReprPathList.repr
#print axioms MssnPresentation.instReprPostfixTree
#print axioms MssnPresentation.instReprPostfixTree.repr
#print axioms MssnPresentation.instReprPostfixTree.repr._unsafe_rec
#print axioms MssnPresentation.instReprPostfixTree.repr.match_1
#print axioms MssnPresentation.instReprPrefixTree
#print axioms MssnPresentation.instReprPrefixTree.repr
#print axioms MssnPresentation.instReprPrefixTree.repr._f
#print axioms MssnPresentation.instReprPrefixTree.repr._sunfold
#print axioms MssnPresentation.instReprPrefixTree.repr._unsafe_rec
#print axioms MssnPresentation.instReprPrefixTree.repr.match_1
#print axioms MssnPresentation.instReprRewriteRule
#print axioms MssnPresentation.instReprRewriteRule.repr
#print axioms MssnPresentation.instReprScalar
#print axioms MssnPresentation.instReprScalar.repr
#print axioms MssnPresentation.instReprScalarPath
#print axioms MssnPresentation.instReprScalarPath.repr
#print axioms MssnPresentation.instReprScalarVertex
#print axioms MssnPresentation.instReprScalarVertex.repr
#print axioms MssnPresentation.instReprSuffixList
#print axioms MssnPresentation.instReprSuffixList.repr
#print axioms MssnPresentation.instReprSuffixPath
#print axioms MssnPresentation.instReprSuffixPath.repr
#print axioms MssnPresentation.instReprSuffixVertex
#print axioms MssnPresentation.instReprSuffixVertex.repr
#print axioms MssnPresentation.instReprVectorPath
#print axioms MssnPresentation.instReprVectorPath.repr
#print axioms MssnPresentation.instReprVectorVertex
#print axioms MssnPresentation.instReprVectorVertex.repr
#print axioms MssnPresentation.instReprWeightedLink
#print axioms MssnPresentation.instReprWeightedLink.repr
#print axioms MssnPresentation.instReprWord
#print axioms MssnPresentation.instReprWord.repr
#print axioms MssnPresentation.instToStringDirection
#print axioms MssnPresentation.instToStringGlyph
#print axioms MssnPresentation.instToStringGlyphPath
#print axioms MssnPresentation.instToStringLabelPath
#print axioms MssnPresentation.instToStringScalar
#print axioms MssnPresentation.instToStringSuffixPath
#print axioms MssnPresentation.instToStringSuffixVertex
#print axioms MssnPresentation.instToStringWord
#print axioms MssnQuantumTransfer.FeedforwardGate
#print axioms MssnQuantumTransfer.FeedforwardGate.I
#print axioms MssnQuantumTransfer.FeedforwardGate.I.elim
#print axioms MssnQuantumTransfer.FeedforwardGate.I.sizeOf_spec
#print axioms MssnQuantumTransfer.FeedforwardGate.X
#print axioms MssnQuantumTransfer.FeedforwardGate.X.elim
#print axioms MssnQuantumTransfer.FeedforwardGate.X.sizeOf_spec
#print axioms MssnQuantumTransfer.FeedforwardGate.XZ
#print axioms MssnQuantumTransfer.FeedforwardGate.XZ.elim
#print axioms MssnQuantumTransfer.FeedforwardGate.XZ.sizeOf_spec
#print axioms MssnQuantumTransfer.FeedforwardGate.Z
#print axioms MssnQuantumTransfer.FeedforwardGate.Z.elim
#print axioms MssnQuantumTransfer.FeedforwardGate.Z.sizeOf_spec
#print axioms MssnQuantumTransfer.FeedforwardGate._sizeOf_1
#print axioms MssnQuantumTransfer.FeedforwardGate._sizeOf_inst
#print axioms MssnQuantumTransfer.FeedforwardGate.casesOn
#print axioms MssnQuantumTransfer.FeedforwardGate.ctorElim
#print axioms MssnQuantumTransfer.FeedforwardGate.ctorElimType
#print axioms MssnQuantumTransfer.FeedforwardGate.ctorIdx
#print axioms MssnQuantumTransfer.FeedforwardGate.noConfusion
#print axioms MssnQuantumTransfer.FeedforwardGate.noConfusionType
#print axioms MssnQuantumTransfer.FeedforwardGate.ofNat
#print axioms MssnQuantumTransfer.FeedforwardGate.ofNat_ctorIdx
#print axioms MssnQuantumTransfer.FeedforwardGate.rec
#print axioms MssnQuantumTransfer.FeedforwardGate.recOn
#print axioms MssnQuantumTransfer.FeedforwardGate.toCtorIdx
#print axioms MssnQuantumTransfer.GaussianRat
#print axioms MssnQuantumTransfer.GaussianRat._sizeOf_1
#print axioms MssnQuantumTransfer.GaussianRat._sizeOf_inst
#print axioms MssnQuantumTransfer.GaussianRat.casesOn
#print axioms MssnQuantumTransfer.GaussianRat.conj
#print axioms MssnQuantumTransfer.GaussianRat.conj._proof_1
#print axioms MssnQuantumTransfer.GaussianRat.ctorIdx
#print axioms MssnQuantumTransfer.GaussianRat.im
#print axioms MssnQuantumTransfer.GaussianRat.mk
#print axioms MssnQuantumTransfer.GaussianRat.mk._flat_ctor
#print axioms MssnQuantumTransfer.GaussianRat.mk.inj
#print axioms MssnQuantumTransfer.GaussianRat.mk.injEq
#print axioms MssnQuantumTransfer.GaussianRat.mk.noConfusion
#print axioms MssnQuantumTransfer.GaussianRat.mk.sizeOf_spec
#print axioms MssnQuantumTransfer.GaussianRat.noConfusion
#print axioms MssnQuantumTransfer.GaussianRat.noConfusionType
#print axioms MssnQuantumTransfer.GaussianRat.normSq
#print axioms MssnQuantumTransfer.GaussianRat.re
#print axioms MssnQuantumTransfer.GaussianRat.rec
#print axioms MssnQuantumTransfer.GaussianRat.recOn
#print axioms MssnQuantumTransfer.RatVal
#print axioms MssnQuantumTransfer.RatVal._sizeOf_1
#print axioms MssnQuantumTransfer.RatVal._sizeOf_inst
#print axioms MssnQuantumTransfer.RatVal.add
#print axioms MssnQuantumTransfer.RatVal.casesOn
#print axioms MssnQuantumTransfer.RatVal.ctorIdx
#print axioms MssnQuantumTransfer.RatVal.den
#print axioms MssnQuantumTransfer.RatVal.den_pos
#print axioms MssnQuantumTransfer.RatVal.eq
#print axioms MssnQuantumTransfer.RatVal.mk
#print axioms MssnQuantumTransfer.RatVal.mk._flat_ctor
#print axioms MssnQuantumTransfer.RatVal.mk.inj
#print axioms MssnQuantumTransfer.RatVal.mk.injEq
#print axioms MssnQuantumTransfer.RatVal.mk.noConfusion
#print axioms MssnQuantumTransfer.RatVal.mk.sizeOf_spec
#print axioms MssnQuantumTransfer.RatVal.mul
#print axioms MssnQuantumTransfer.RatVal.mul._proof_1
#print axioms MssnQuantumTransfer.RatVal.noConfusion
#print axioms MssnQuantumTransfer.RatVal.noConfusionType
#print axioms MssnQuantumTransfer.RatVal.num
#print axioms MssnQuantumTransfer.RatVal.one
#print axioms MssnQuantumTransfer.RatVal.rec
#print axioms MssnQuantumTransfer.RatVal.recOn
#print axioms MssnQuantumTransfer.RatVal.zero
#print axioms MssnQuantumTransfer.bbpsswDistillationF0
#print axioms MssnQuantumTransfer.bbpsswDistillationF1
#print axioms MssnQuantumTransfer.bbpsswDistillationF1._proof_1
#print axioms MssnQuantumTransfer.bbpssw_fixture_ratio_increases
#print axioms MssnQuantumTransfer.declared_ghz_value_is_negative
#print axioms MssnQuantumTransfer.declared_product_value_is_nonnegative
#print axioms MssnQuantumTransfer.equalSuperpositionNormSq
#print axioms MssnQuantumTransfer.equalSuperpositionNormSq._proof_1
#print axioms MssnQuantumTransfer.equalSuperpositionXExpectation
#print axioms MssnQuantumTransfer.equalSuperpositionXExpectation._proof_1
#print axioms MssnQuantumTransfer.equal_superposition_norm_is_two
#print axioms MssnQuantumTransfer.feedforwardSchedule
#print axioms MssnQuantumTransfer.feedforwardSchedule.match_1
#print axioms MssnQuantumTransfer.feedforward_table_entries
#print axioms MssnQuantumTransfer.ghzWitnessTraceGHZ
#print axioms MssnQuantumTransfer.ghzWitnessTraceSeparable
#print axioms MssnQuantumTransfer.instDecidableEqFeedforwardGate
#print axioms MssnQuantumTransfer.instDecidableEqFeedforwardGate._proof_1
#print axioms MssnQuantumTransfer.instDecidableEqFeedforwardGate._proof_2
#print axioms MssnQuantumTransfer.instDecidableEqGaussianRat
#print axioms MssnQuantumTransfer.instDecidableEqGaussianRat.decEq
#print axioms MssnQuantumTransfer.instDecidableEqGaussianRat.decEq._proof_1
#print axioms MssnQuantumTransfer.instDecidableEqGaussianRat.decEq._proof_2
#print axioms MssnQuantumTransfer.instDecidableEqGaussianRat.decEq._proof_3
#print axioms MssnQuantumTransfer.instDecidableEqGaussianRat.decEq.match_1
#print axioms MssnQuantumTransfer.instDecidableEqRatVal
#print axioms MssnQuantumTransfer.instDecidableEqRatVal.decEq
#print axioms MssnQuantumTransfer.instDecidableEqRatVal.decEq._proof_1
#print axioms MssnQuantumTransfer.instDecidableEqRatVal.decEq._proof_2
#print axioms MssnQuantumTransfer.instDecidableEqRatVal.decEq._proof_3
#print axioms MssnQuantumTransfer.instDecidableEqRatVal.decEq._proof_4
#print axioms MssnQuantumTransfer.instDecidableEqRatVal.decEq.match_1
#print axioms MssnQuantumTransfer.instReprFeedforwardGate
#print axioms MssnQuantumTransfer.instReprFeedforwardGate.repr
#print axioms MssnQuantumTransfer.instReprFeedforwardGate.repr.match_1
#print axioms MssnQuantumTransfer.instReprGaussianRat
#print axioms MssnQuantumTransfer.instReprGaussianRat.repr
#print axioms MssnQuantumTransfer.instReprRatVal
#print axioms MssnQuantumTransfer.instReprRatVal.repr
#print axioms MssnQuantumTransfer.projective_ray_expectation_exact_one
#print axioms MssnQuantumTransfer.pythagoreanStateC0
#print axioms MssnQuantumTransfer.pythagoreanStateC0._proof_1
#print axioms MssnQuantumTransfer.pythagoreanStateC1
#print axioms MssnQuantumTransfer.pythagorean_superposition_unit_norm
#print axioms MssnSimplicialGauge.CayleyMenger4D
#print axioms MssnSimplicialGauge.CayleyMenger4D._sizeOf_1
#print axioms MssnSimplicialGauge.CayleyMenger4D._sizeOf_inst
#print axioms MssnSimplicialGauge.CayleyMenger4D.casesOn
#print axioms MssnSimplicialGauge.CayleyMenger4D.ctorIdx
#print axioms MssnSimplicialGauge.CayleyMenger4D.detC
#print axioms MssnSimplicialGauge.CayleyMenger4D.isRealVolume
#print axioms MssnSimplicialGauge.CayleyMenger4D.mk
#print axioms MssnSimplicialGauge.CayleyMenger4D.mk._flat_ctor
#print axioms MssnSimplicialGauge.CayleyMenger4D.mk.inj
#print axioms MssnSimplicialGauge.CayleyMenger4D.mk.injEq
#print axioms MssnSimplicialGauge.CayleyMenger4D.mk.noConfusion
#print axioms MssnSimplicialGauge.CayleyMenger4D.mk.sizeOf_spec
#print axioms MssnSimplicialGauge.CayleyMenger4D.noConfusion
#print axioms MssnSimplicialGauge.CayleyMenger4D.noConfusionType
#print axioms MssnSimplicialGauge.CayleyMenger4D.rec
#print axioms MssnSimplicialGauge.CayleyMenger4D.recOn
#print axioms MssnSimplicialGauge.GroupCarrier
#print axioms MssnSimplicialGauge.GroupCarrier._sizeOf_1
#print axioms MssnSimplicialGauge.GroupCarrier._sizeOf_inst
#print axioms MssnSimplicialGauge.GroupCarrier.casesOn
#print axioms MssnSimplicialGauge.GroupCarrier.ctorIdx
#print axioms MssnSimplicialGauge.GroupCarrier.inv
#print axioms MssnSimplicialGauge.GroupCarrier.inv_mul
#print axioms MssnSimplicialGauge.GroupCarrier.mk
#print axioms MssnSimplicialGauge.GroupCarrier.mk._flat_ctor
#print axioms MssnSimplicialGauge.GroupCarrier.mk.inj
#print axioms MssnSimplicialGauge.GroupCarrier.mk.injEq
#print axioms MssnSimplicialGauge.GroupCarrier.mk.noConfusion
#print axioms MssnSimplicialGauge.GroupCarrier.mk.sizeOf_spec
#print axioms MssnSimplicialGauge.GroupCarrier.mul
#print axioms MssnSimplicialGauge.GroupCarrier.mul_assoc
#print axioms MssnSimplicialGauge.GroupCarrier.mul_inv
#print axioms MssnSimplicialGauge.GroupCarrier.mul_one
#print axioms MssnSimplicialGauge.GroupCarrier.noConfusion
#print axioms MssnSimplicialGauge.GroupCarrier.noConfusionType
#print axioms MssnSimplicialGauge.GroupCarrier.one
#print axioms MssnSimplicialGauge.GroupCarrier.one_mul
#print axioms MssnSimplicialGauge.GroupCarrier.rec
#print axioms MssnSimplicialGauge.GroupCarrier.recOn
#print axioms MssnSimplicialGauge.LinkAssignment
#print axioms MssnSimplicialGauge.LinkAssignment.U
#print axioms MssnSimplicialGauge.LinkAssignment._sizeOf_1
#print axioms MssnSimplicialGauge.LinkAssignment._sizeOf_inst
#print axioms MssnSimplicialGauge.LinkAssignment.casesOn
#print axioms MssnSimplicialGauge.LinkAssignment.ctorIdx
#print axioms MssnSimplicialGauge.LinkAssignment.inv_link
#print axioms MssnSimplicialGauge.LinkAssignment.mk
#print axioms MssnSimplicialGauge.LinkAssignment.mk._flat_ctor
#print axioms MssnSimplicialGauge.LinkAssignment.mk.inj
#print axioms MssnSimplicialGauge.LinkAssignment.mk.injEq
#print axioms MssnSimplicialGauge.LinkAssignment.mk.noConfusion
#print axioms MssnSimplicialGauge.LinkAssignment.mk.sizeOf_spec
#print axioms MssnSimplicialGauge.LinkAssignment.noConfusion
#print axioms MssnSimplicialGauge.LinkAssignment.noConfusionType
#print axioms MssnSimplicialGauge.LinkAssignment.rec
#print axioms MssnSimplicialGauge.LinkAssignment.recOn
#print axioms MssnSimplicialGauge.degenerate4Simplex
#print axioms MssnSimplicialGauge.degenerate_4simplex_fails_volume_reality
#print axioms MssnSimplicialGauge.faceHolonomy
#print axioms MssnSimplicialGauge.orthogonalEuclidean4Simplex
#print axioms MssnSimplicialGauge.orthogonal_4simplex_volume_reality
#print axioms MssnSimplicialGauge.pure_gauge_triangle_is_identity
#print axioms MssnSimplicialGauge.regularUnit4Simplex
#print axioms MssnSimplicialGauge.regular_4simplex_volume_reality
#print axioms MssnSmithNormalForm.InvariantFactorCertificate
#print axioms MssnSmithNormalForm.InvariantFactorCertificate._sizeOf_1
#print axioms MssnSmithNormalForm.InvariantFactorCertificate._sizeOf_inst
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.betti_number
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.casesOn
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.complex_name
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.ctorIdx
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.dimension
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.invariant_factors
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.mk
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.mk._flat_ctor
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.mk.inj
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.mk.injEq
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.mk.noConfusion
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.mk.sizeOf_spec
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.noConfusion
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.noConfusionType
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.rec
#print axioms MssnSmithNormalForm.InvariantFactorCertificate.recOn
#print axioms MssnSmithNormalForm.checkDivisibilityChain
#print axioms MssnSmithNormalForm.checkDivisibilityChain._f
#print axioms MssnSmithNormalForm.checkDivisibilityChain._sunfold
#print axioms MssnSmithNormalForm.checkDivisibilityChain._unsafe_rec
#print axioms MssnSmithNormalForm.checkDivisibilityChain.match_1
#print axioms MssnSmithNormalForm.hasTorsion
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate.decEq
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate.decEq._proof_1
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate.decEq._proof_2
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate.decEq._proof_3
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate.decEq._proof_4
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate.decEq._proof_5
#print axioms MssnSmithNormalForm.instDecidableEqInvariantFactorCertificate.decEq.match_1
#print axioms MssnSmithNormalForm.instReprInvariantFactorCertificate
#print axioms MssnSmithNormalForm.instReprInvariantFactorCertificate.repr
#print axioms MssnSmithNormalForm.kleinBottleCertificate1D
#print axioms MssnSmithNormalForm.klein_bottle_has_2_torsion
#print axioms MssnSmithNormalForm.nondividing_invariant_factors_are_refused
#print axioms MssnSmithNormalForm.rp2Certificate1D
#print axioms MssnSmithNormalForm.rp2_divisibility_chain_valid
#print axioms MssnSmithNormalForm.rp2_has_2_torsion
#print axioms MssnSmithNormalForm.sphere2DCertificate1D
#print axioms MssnSmithNormalForm.sphere_is_torsion_free
#print axioms MssnSmithNormalForm.torsionOrderCount
#print axioms MssnSmithNormalForm.torus2DCertificate1D
#print axioms MssnSmithNormalForm.torus_divisibility_chain_valid
#print axioms MssnSmithNormalForm.torus_is_torsion_free
#print axioms MssnSmithNormalForm.zero_invariant_factor_is_refused
#print axioms PreMssn.BellMixture.Assignment
#print axioms PreMssn.BellMixture.Distribution
#print axioms PreMssn.BellMixture.Distribution._sizeOf_1
#print axioms PreMssn.BellMixture.Distribution._sizeOf_inst
#print axioms PreMssn.BellMixture.Distribution.casesOn
#print axioms PreMssn.BellMixture.Distribution.ctorIdx
#print axioms PreMssn.BellMixture.Distribution.mk
#print axioms PreMssn.BellMixture.Distribution.mk._flat_ctor
#print axioms PreMssn.BellMixture.Distribution.mk.inj
#print axioms PreMssn.BellMixture.Distribution.mk.injEq
#print axioms PreMssn.BellMixture.Distribution.mk.noConfusion
#print axioms PreMssn.BellMixture.Distribution.mk.sizeOf_spec
#print axioms PreMssn.BellMixture.Distribution.noConfusion
#print axioms PreMssn.BellMixture.Distribution.noConfusionType
#print axioms PreMssn.BellMixture.Distribution.nonnegative
#print axioms PreMssn.BellMixture.Distribution.normalized
#print axioms PreMssn.BellMixture.Distribution.rec
#print axioms PreMssn.BellMixture.Distribution.recOn
#print axioms PreMssn.BellMixture.Distribution.weight
#print axioms PreMssn.BellMixture.assignment_enumeration
#print axioms PreMssn.BellMixture.assignment_enumeration._proof_1_1
#print axioms PreMssn.BellMixture.assignment_mem
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_1
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_10
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_11
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_12
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_13
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_14
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_15
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_16
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_2
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_3
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_4
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_5
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_6
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_7
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_8
#print axioms PreMssn.BellMixture.assignment_mem._proof_1_9
#print axioms PreMssn.BellMixture.assignments
#print axioms PreMssn.BellMixture.correlation
#print axioms PreMssn.BellMixture.deterministic_score_bound
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_1
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_10
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_11
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_12
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_13
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_14
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_15
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_16
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_2
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_3
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_4
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_5
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_6
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_7
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_8
#print axioms PreMssn.BellMixture.deterministic_score_bound._proof_1_9
#print axioms PreMssn.BellMixture.fromWeights
#print axioms PreMssn.BellMixture.fromWeights._proof_1
#print axioms PreMssn.BellMixture.mixedCorrelation
#print axioms PreMssn.BellMixture.mixedScore
#print axioms PreMssn.BellMixture.mixed_score_bound
#print axioms PreMssn.BellMixture.runtimeCorrelations
#print axioms PreMssn.BellMixture.score
#print axioms PreMssn.BellMixture.sum_le_sum
#print axioms PreMssn.BellMixture.sum_scaled
#print axioms PreMssn.BellMixture.sum_score
#print axioms PreMssn.BellMixture.sum_score._proof_1_1
#print axioms PreMssn.BellMixture.sum_score._proof_1_2
#print axioms PreMssn.BellMixture.target_has_no_joint_distribution
#print axioms PreMssn.BellMixture.target_has_no_joint_distribution._proof_1_1
#print axioms PreMssn.BellPair.PairDistribution
#print axioms PreMssn.BellPair.PairDistribution._sizeOf_1
#print axioms PreMssn.BellPair.PairDistribution._sizeOf_inst
#print axioms PreMssn.BellPair.PairDistribution.casesOn
#print axioms PreMssn.BellPair.PairDistribution.ctorIdx
#print axioms PreMssn.BellPair.PairDistribution.mk
#print axioms PreMssn.BellPair.PairDistribution.mk._flat_ctor
#print axioms PreMssn.BellPair.PairDistribution.mk.inj
#print axioms PreMssn.BellPair.PairDistribution.mk.injEq
#print axioms PreMssn.BellPair.PairDistribution.mk.noConfusion
#print axioms PreMssn.BellPair.PairDistribution.mk.sizeOf_spec
#print axioms PreMssn.BellPair.PairDistribution.noConfusion
#print axioms PreMssn.BellPair.PairDistribution.noConfusionType
#print axioms PreMssn.BellPair.PairDistribution.nonnegative
#print axioms PreMssn.BellPair.PairDistribution.normalized
#print axioms PreMssn.BellPair.PairDistribution.probability
#print axioms PreMssn.BellPair.PairDistribution.rec
#print axioms PreMssn.BellPair.PairDistribution.recOn
#print axioms PreMssn.BellPair.arbitrary_integer_sign_product
#print axioms PreMssn.BellPair.expectation
#print axioms PreMssn.BellPair.integer_sign_product
#print axioms PreMssn.BellPair.model
#print axioms PreMssn.BellPair.model_correlations
#print axioms PreMssn.BellPair.model_correlations._proof_1_1
#print axioms PreMssn.BellPair.model_uniform_marginals
#print axioms PreMssn.BellPair.numerators
#print axioms PreMssn.BellPair.numerators_represent_distribution
#print axioms PreMssn.BellPair.numerators_represent_distribution._proof_1_1
#print axioms PreMssn.BellPair.numerators_represent_distribution._proof_1_2
#print axioms PreMssn.BellPair.pairDistribution
#print axioms PreMssn.BellPair.pairDistribution._proof_1
#print axioms PreMssn.BellPair.pairDistribution._proof_10
#print axioms PreMssn.BellPair.pairDistribution._proof_11
#print axioms PreMssn.BellPair.pairDistribution._proof_12
#print axioms PreMssn.BellPair.pairDistribution._proof_2
#print axioms PreMssn.BellPair.pairDistribution._proof_3
#print axioms PreMssn.BellPair.pairDistribution._proof_4
#print axioms PreMssn.BellPair.pairDistribution._proof_5
#print axioms PreMssn.BellPair.pairDistribution._proof_6
#print axioms PreMssn.BellPair.pairDistribution._proof_7
#print axioms PreMssn.BellPair.pairDistribution._proof_8
#print axioms PreMssn.BellPair.pairDistribution._proof_9
#print axioms PreMssn.BellPair.pairProbability
#print axioms PreMssn.BellPair.pair_correlation
#print axioms PreMssn.BellPair.pair_correlation._proof_1_1
#print axioms PreMssn.BellPair.pair_correlation._proof_1_2
#print axioms PreMssn.BellPair.sign
#print axioms PreMssn.BellPair.sign_representation
#print axioms PreMssn.BellPair.sign_xor
#print axioms PreMssn.BellPair.target_has_no_deterministic_integer_assignment
#print axioms PreMssn.BellPair.uniform_first_marginal
#print axioms PreMssn.BellPair.uniform_first_marginal._proof_1_1
#print axioms PreMssn.BellPair.uniform_first_marginal._proof_1_2
#print axioms PreMssn.BellPair.uniform_first_marginal._proof_1_3
#print axioms PreMssn.BellPair.uniform_first_marginal._proof_1_4
#print axioms PreMssn.BellPair.uniform_second_marginal
#print axioms PreMssn.BellPair.uniform_second_marginal._proof_1_1
#print axioms PreMssn.BellPair.uniform_second_marginal._proof_1_2
#print axioms PreMssn.BellPair.uniform_second_marginal._proof_1_3
#print axioms PreMssn.BellPair.uniform_second_marginal._proof_1_4
#print axioms PreMssn.ChainFragment
#print axioms PreMssn.ChainFragment._sizeOf_1
#print axioms PreMssn.ChainFragment._sizeOf_inst
#print axioms PreMssn.ChainFragment.boundary
#print axioms PreMssn.ChainFragment.casesOn
#print axioms PreMssn.ChainFragment.ctorIdx
#print axioms PreMssn.ChainFragment.differential
#print axioms PreMssn.ChainFragment.lower
#print axioms PreMssn.ChainFragment.middle
#print axioms PreMssn.ChainFragment.mk
#print axioms PreMssn.ChainFragment.mk._flat_ctor
#print axioms PreMssn.ChainFragment.mk.inj
#print axioms PreMssn.ChainFragment.mk.injEq
#print axioms PreMssn.ChainFragment.mk.noConfusion
#print axioms PreMssn.ChainFragment.mk.sizeOf_spec
#print axioms PreMssn.ChainFragment.noConfusion
#print axioms PreMssn.ChainFragment.noConfusionType
#print axioms PreMssn.ChainFragment.rec
#print axioms PreMssn.ChainFragment.recOn
#print axioms PreMssn.ChainFragment.square_zero
#print axioms PreMssn.ChainFragment.sub
#print axioms PreMssn.ChainFragment.upper
#print axioms PreMssn.ChainFragment.zero
#print axioms PreMssn.ChainHomotopy.Homotopy
#print axioms PreMssn.ChainHomotopy.Homotopy._sizeOf_1
#print axioms PreMssn.ChainHomotopy.Homotopy._sizeOf_inst
#print axioms PreMssn.ChainHomotopy.Homotopy.casesOn
#print axioms PreMssn.ChainHomotopy.Homotopy.ctorIdx
#print axioms PreMssn.ChainHomotopy.Homotopy.equation
#print axioms PreMssn.ChainHomotopy.Homotopy.mk
#print axioms PreMssn.ChainHomotopy.Homotopy.mk._flat_ctor
#print axioms PreMssn.ChainHomotopy.Homotopy.mk.inj
#print axioms PreMssn.ChainHomotopy.Homotopy.mk.injEq
#print axioms PreMssn.ChainHomotopy.Homotopy.mk.noConfusion
#print axioms PreMssn.ChainHomotopy.Homotopy.mk.sizeOf_spec
#print axioms PreMssn.ChainHomotopy.Homotopy.noConfusion
#print axioms PreMssn.ChainHomotopy.Homotopy.noConfusionType
#print axioms PreMssn.ChainHomotopy.Homotopy.raiseLower
#print axioms PreMssn.ChainHomotopy.Homotopy.raiseMiddle
#print axioms PreMssn.ChainHomotopy.Homotopy.rec
#print axioms PreMssn.ChainHomotopy.Homotopy.recOn
#print axioms PreMssn.ChainHomotopy.compose
#print axioms PreMssn.ChainHomotopy.compose._proof_1
#print axioms PreMssn.ChainHomotopy.compose._proof_2
#print axioms PreMssn.ChainHomotopy.homology_compose
#print axioms PreMssn.ChainHomotopy.homology_identity
#print axioms PreMssn.ChainHomotopy.homotopy_induces_equal_maps
#print axioms PreMssn.ChainHomotopy.homotopy_retraction
#print axioms PreMssn.ChainHomotopy.homotopy_retraction_injective
#print axioms PreMssn.ChainHomotopy.identity
#print axioms PreMssn.ChainHomotopy.identity._proof_1
#print axioms PreMssn.ChainHomotopy.identity._proof_2
#print axioms PreMssn.ChainHomotopy.triangle_has_no_homotopy_retraction
#print axioms PreMssn.ChainMap
#print axioms PreMssn.ChainMap._sizeOf_1
#print axioms PreMssn.ChainMap._sizeOf_inst
#print axioms PreMssn.ChainMap.boundary_commutes
#print axioms PreMssn.ChainMap.casesOn
#print axioms PreMssn.ChainMap.ctorIdx
#print axioms PreMssn.ChainMap.differential_commutes
#print axioms PreMssn.ChainMap.lower
#print axioms PreMssn.ChainMap.middle
#print axioms PreMssn.ChainMap.mk
#print axioms PreMssn.ChainMap.mk._flat_ctor
#print axioms PreMssn.ChainMap.mk.inj
#print axioms PreMssn.ChainMap.mk.injEq
#print axioms PreMssn.ChainMap.mk.noConfusion
#print axioms PreMssn.ChainMap.mk.sizeOf_spec
#print axioms PreMssn.ChainMap.noConfusion
#print axioms PreMssn.ChainMap.noConfusionType
#print axioms PreMssn.ChainMap.rec
#print axioms PreMssn.ChainMap.recOn
#print axioms PreMssn.ChainMap.sub_preserved
#print axioms PreMssn.ChainMap.upper
#print axioms PreMssn.ChainMap.zero_preserved
#print axioms PreMssn.Cochain.IntegralCohomology
#print axioms PreMssn.Cochain.coboundary_formula
#print axioms PreMssn.Cochain.coboundary_square_zero
#print axioms PreMssn.Cochain.cohomology_pullback_surjective
#print axioms PreMssn.Cochain.cohomology_retraction
#print axioms PreMssn.Cochain.dual
#print axioms PreMssn.Cochain.dual._proof_1
#print axioms PreMssn.Cochain.dualMorphism
#print axioms PreMssn.Cochain.dualMorphism._proof_1
#print axioms PreMssn.Cochain.dualMorphism._proof_2
#print axioms PreMssn.Cochain.dual_differential
#print axioms PreMssn.Cochain.homAdd
#print axioms PreMssn.Cochain.homAdd._proof_1
#print axioms PreMssn.Cochain.homAdd._proof_2
#print axioms PreMssn.Cochain.homGroup
#print axioms PreMssn.Cochain.homGroup._proof_1
#print axioms PreMssn.Cochain.homGroup._proof_2
#print axioms PreMssn.Cochain.homGroup._proof_3
#print axioms PreMssn.Cochain.homGroup._proof_4
#print axioms PreMssn.Cochain.homGroup._proof_5
#print axioms PreMssn.Cochain.homNeg
#print axioms PreMssn.Cochain.homNeg._proof_1
#print axioms PreMssn.Cochain.homNeg._proof_2
#print axioms PreMssn.Cochain.hom_ext
#print axioms PreMssn.Cochain.precompose
#print axioms PreMssn.Cochain.precompose._proof_1
#print axioms PreMssn.Cochain.precompose._proof_2
#print axioms PreMssn.Cochain.triangleCochain
#print axioms PreMssn.Cochain.triangleCochain._proof_1
#print axioms PreMssn.Cochain.triangleCochain._proof_2
#print axioms PreMssn.Cochain.triangleCochain._proof_3
#print axioms PreMssn.Cochain.triangleCoordinate
#print axioms PreMssn.Cochain.triangle_constant_not_repairable
#print axioms PreMssn.Cochain.triangle_constant_not_repairable._proof_1_1
#print axioms PreMssn.Cochain.triangle_coordinate_correct
#print axioms PreMssn.Cochain.triangle_face_coboundary
#print axioms PreMssn.Cochain.triangle_potential_circulation
#print axioms PreMssn.Cochain.triangle_potential_circulation._proof_1_1
#print axioms PreMssn.Cochain.triangle_potential_coboundary
#print axioms PreMssn.Cochain.triangle_potential_coboundary._proof_1_1
#print axioms PreMssn.Cochain.triangle_repair_exact_iff
#print axioms PreMssn.Cochain.triangle_repair_exact_iff._proof_1_1
#print axioms PreMssn.Cochain.triangle_repair_exact_iff._proof_1_2
#print axioms PreMssn.Cochain.triangle_repair_exact_iff._proof_1_3
#print axioms PreMssn.Cochain.triangle_repair_exact_iff._proof_1_4
#print axioms PreMssn.Cochain.triangle_repair_invariant
#print axioms PreMssn.Cochain.triangle_repair_invariant._proof_1_1
#print axioms PreMssn.DiscreteCategory.Equivalence
#print axioms PreMssn.DiscreteCategory.Equivalence._sizeOf_1
#print axioms PreMssn.DiscreteCategory.Equivalence._sizeOf_inst
#print axioms PreMssn.DiscreteCategory.Equivalence.backward
#print axioms PreMssn.DiscreteCategory.Equivalence.casesOn
#print axioms PreMssn.DiscreteCategory.Equivalence.counit
#print axioms PreMssn.DiscreteCategory.Equivalence.ctorIdx
#print axioms PreMssn.DiscreteCategory.Equivalence.forward
#print axioms PreMssn.DiscreteCategory.Equivalence.left_inverse
#print axioms PreMssn.DiscreteCategory.Equivalence.mk
#print axioms PreMssn.DiscreteCategory.Equivalence.mk._flat_ctor
#print axioms PreMssn.DiscreteCategory.Equivalence.mk.inj
#print axioms PreMssn.DiscreteCategory.Equivalence.mk.injEq
#print axioms PreMssn.DiscreteCategory.Equivalence.mk.noConfusion
#print axioms PreMssn.DiscreteCategory.Equivalence.mk.sizeOf_spec
#print axioms PreMssn.DiscreteCategory.Equivalence.noConfusion
#print axioms PreMssn.DiscreteCategory.Equivalence.noConfusionType
#print axioms PreMssn.DiscreteCategory.Equivalence.rec
#print axioms PreMssn.DiscreteCategory.Equivalence.recOn
#print axioms PreMssn.DiscreteCategory.Equivalence.right_inverse
#print axioms PreMssn.DiscreteCategory.Equivalence.unit
#print axioms PreMssn.DiscreteCategory.Functor
#print axioms PreMssn.DiscreteCategory.Functor._sizeOf_1
#print axioms PreMssn.DiscreteCategory.Functor._sizeOf_inst
#print axioms PreMssn.DiscreteCategory.Functor.casesOn
#print axioms PreMssn.DiscreteCategory.Functor.comp
#print axioms PreMssn.DiscreteCategory.Functor.ctorIdx
#print axioms PreMssn.DiscreteCategory.Functor.identity
#print axioms PreMssn.DiscreteCategory.Functor.map
#print axioms PreMssn.DiscreteCategory.Functor.map._proof_1
#print axioms PreMssn.DiscreteCategory.Functor.map_compose
#print axioms PreMssn.DiscreteCategory.Functor.map_identity
#print axioms PreMssn.DiscreteCategory.Functor.mk
#print axioms PreMssn.DiscreteCategory.Functor.mk._flat_ctor
#print axioms PreMssn.DiscreteCategory.Functor.mk.inj
#print axioms PreMssn.DiscreteCategory.Functor.mk.injEq
#print axioms PreMssn.DiscreteCategory.Functor.mk.noConfusion
#print axioms PreMssn.DiscreteCategory.Functor.mk.sizeOf_spec
#print axioms PreMssn.DiscreteCategory.Functor.noConfusion
#print axioms PreMssn.DiscreteCategory.Functor.noConfusionType
#print axioms PreMssn.DiscreteCategory.Functor.obj
#print axioms PreMssn.DiscreteCategory.Functor.rec
#print axioms PreMssn.DiscreteCategory.Functor.recOn
#print axioms PreMssn.DiscreteCategory.Hom
#print axioms PreMssn.DiscreteCategory.NaturalIso
#print axioms PreMssn.DiscreteCategory.NaturalIso._sizeOf_1
#print axioms PreMssn.DiscreteCategory.NaturalIso._sizeOf_inst
#print axioms PreMssn.DiscreteCategory.NaturalIso.casesOn
#print axioms PreMssn.DiscreteCategory.NaturalIso.component
#print axioms PreMssn.DiscreteCategory.NaturalIso.component_left_inverse
#print axioms PreMssn.DiscreteCategory.NaturalIso.component_right_inverse
#print axioms PreMssn.DiscreteCategory.NaturalIso.ctorIdx
#print axioms PreMssn.DiscreteCategory.NaturalIso.mk
#print axioms PreMssn.DiscreteCategory.NaturalIso.mk._flat_ctor
#print axioms PreMssn.DiscreteCategory.NaturalIso.mk.inj
#print axioms PreMssn.DiscreteCategory.NaturalIso.mk.injEq
#print axioms PreMssn.DiscreteCategory.NaturalIso.mk.noConfusion
#print axioms PreMssn.DiscreteCategory.NaturalIso.mk.sizeOf_spec
#print axioms PreMssn.DiscreteCategory.NaturalIso.naturality
#print axioms PreMssn.DiscreteCategory.NaturalIso.noConfusion
#print axioms PreMssn.DiscreteCategory.NaturalIso.noConfusionType
#print axioms PreMssn.DiscreteCategory.NaturalIso.rec
#print axioms PreMssn.DiscreteCategory.NaturalIso.recOn
#print axioms PreMssn.DiscreteCategory.NaturalIso.symm
#print axioms PreMssn.DiscreteCategory.NaturalIso.symm._proof_1
#print axioms PreMssn.DiscreteCategory.NaturalIso.symm._proof_2
#print axioms PreMssn.DiscreteCategory.composeHom
#print axioms PreMssn.DiscreteCategory.composeHom._proof_1
#print axioms PreMssn.DiscreteCategory.compose_assoc
#print axioms PreMssn.DiscreteCategory.compose_identity
#print axioms PreMssn.DiscreteCategory.equivalence_object_bijection
#print axioms PreMssn.DiscreteCategory.finite_equivalence_card_eq
#print axioms PreMssn.DiscreteCategory.finite_equivalence_card_eq._proof_1_1
#print axioms PreMssn.DiscreteCategory.identityHom
#print axioms PreMssn.DiscreteCategory.identity_compose
#print axioms PreMssn.DiscreteCategory.instSubsingletonHom
#print axioms PreMssn.DiscreteCategory.two_and_twenty_six_not_equivalent
#print axioms PreMssn.DiscreteCategory.two_and_twenty_six_not_equivalent._proof_1_1
#print axioms PreMssn.FiniteCoordinates.Kernel
#print axioms PreMssn.FiniteCoordinates.ReducedH0
#print axioms PreMssn.FiniteCoordinates.Vector
#print axioms PreMssn.FiniteCoordinates.augmentation
#print axioms PreMssn.FiniteCoordinates.basis
#print axioms PreMssn.FiniteCoordinates.basis.eq_1
#print axioms PreMssn.FiniteCoordinates.carrierIso
#print axioms PreMssn.FiniteCoordinates.carrierIso._proof_1
#print axioms PreMssn.FiniteCoordinates.carrierIso._proof_2
#print axioms PreMssn.FiniteCoordinates.complete
#print axioms PreMssn.FiniteCoordinates.complete.eq_1
#print axioms PreMssn.FiniteCoordinates.complete_total_zero
#print axioms PreMssn.FiniteCoordinates.coordinate
#print axioms PreMssn.FiniteCoordinates.coordinate._proof_1
#print axioms PreMssn.FiniteCoordinates.coordinate._proof_2
#print axioms PreMssn.FiniteCoordinates.coordinate_multiple_gen
#print axioms PreMssn.FiniteCoordinates.coordinates
#print axioms PreMssn.FiniteCoordinates.coordinates_synthesize
#print axioms PreMssn.FiniteCoordinates.coordinates_synthesize._simp_1_1
#print axioms PreMssn.FiniteCoordinates.coordinates_synthesize._simp_1_2
#print axioms PreMssn.FiniteCoordinates.freeFiniteIso
#print axioms PreMssn.FiniteCoordinates.freeFiniteIso._proof_1
#print axioms PreMssn.FiniteCoordinates.fromVector
#print axioms PreMssn.FiniteCoordinates.graphAugmentation
#print axioms PreMssn.FiniteCoordinates.graphH0Iso
#print axioms PreMssn.FiniteCoordinates.graphReducedH0Iso
#print axioms PreMssn.FiniteCoordinates.graphReducedH0Iso._proof_1
#print axioms PreMssn.FiniteCoordinates.graph_augmentation_coordinates
#print axioms PreMssn.FiniteCoordinates.kernelGroup
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_1
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_2
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_3
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_4
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_5
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_6
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_7
#print axioms PreMssn.FiniteCoordinates.kernelGroup._proof_8
#print axioms PreMssn.FiniteCoordinates.kernelIso
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_1
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_10
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_11
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_12
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_2
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_3
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_4
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_5
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_6
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_7
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_8
#print axioms PreMssn.FiniteCoordinates.kernelIso._proof_9
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_1
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_2
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_3
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_4
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_5
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_6
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_7
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_8
#print axioms PreMssn.FiniteCoordinates.reducedVectorIso._proof_9
#print axioms PreMssn.FiniteCoordinates.shift_coordinate_succ
#print axioms PreMssn.FiniteCoordinates.shift_coordinate_zero
#print axioms PreMssn.FiniteCoordinates.shift_coordinate_zero._simp_1_1
#print axioms PreMssn.FiniteCoordinates.synthesize
#print axioms PreMssn.FiniteCoordinates.synthesize._f
#print axioms PreMssn.FiniteCoordinates.synthesize._proof_1
#print axioms PreMssn.FiniteCoordinates.synthesize._sunfold
#print axioms PreMssn.FiniteCoordinates.synthesize._unsafe_rec
#print axioms PreMssn.FiniteCoordinates.synthesize.match_1
#print axioms PreMssn.FiniteCoordinates.synthesize_add
#print axioms PreMssn.FiniteCoordinates.synthesize_basis
#print axioms PreMssn.FiniteCoordinates.synthesize_basis._simp_1_1
#print axioms PreMssn.FiniteCoordinates.synthesize_basis._simp_1_2
#print axioms PreMssn.FiniteCoordinates.synthesize_zero
#print axioms PreMssn.FiniteCoordinates.total
#print axioms PreMssn.FiniteCoordinates.total._f
#print axioms PreMssn.FiniteCoordinates.total._sunfold
#print axioms PreMssn.FiniteCoordinates.total._unsafe_rec
#print axioms PreMssn.FiniteCoordinates.total_add
#print axioms PreMssn.FiniteCoordinates.total_add._proof_1_1
#print axioms PreMssn.FiniteCoordinates.total_basis
#print axioms PreMssn.FiniteCoordinates.total_basis._simp_1_1
#print axioms PreMssn.FiniteCoordinates.total_basis._simp_1_2
#print axioms PreMssn.FiniteCoordinates.total_zero
#print axioms PreMssn.FiniteCoordinates.vectorGroup
#print axioms PreMssn.FiniteCoordinates.vectorGroup._proof_1
#print axioms PreMssn.FiniteCoordinates.vectorGroup._proof_2
#print axioms PreMssn.FiniteCoordinates.vectorGroup._proof_3
#print axioms PreMssn.FiniteCoordinates.vectorGroup._proof_4
#print axioms PreMssn.FiniteCoordinates.vectorGroup._proof_5
#print axioms PreMssn.FreeAbelian.Expr
#print axioms PreMssn.FreeAbelian.Expr._sizeOf_1
#print axioms PreMssn.FreeAbelian.Expr._sizeOf_inst
#print axioms PreMssn.FreeAbelian.Expr.add
#print axioms PreMssn.FreeAbelian.Expr.add.elim
#print axioms PreMssn.FreeAbelian.Expr.add.inj
#print axioms PreMssn.FreeAbelian.Expr.add.injEq
#print axioms PreMssn.FreeAbelian.Expr.add.noConfusion
#print axioms PreMssn.FreeAbelian.Expr.add.sizeOf_spec
#print axioms PreMssn.FreeAbelian.Expr.below
#print axioms PreMssn.FreeAbelian.Expr.brecOn
#print axioms PreMssn.FreeAbelian.Expr.brecOn.eq
#print axioms PreMssn.FreeAbelian.Expr.brecOn.go
#print axioms PreMssn.FreeAbelian.Expr.casesOn
#print axioms PreMssn.FreeAbelian.Expr.ctorElim
#print axioms PreMssn.FreeAbelian.Expr.ctorElimType
#print axioms PreMssn.FreeAbelian.Expr.ctorIdx
#print axioms PreMssn.FreeAbelian.Expr.gen
#print axioms PreMssn.FreeAbelian.Expr.gen.elim
#print axioms PreMssn.FreeAbelian.Expr.gen.inj
#print axioms PreMssn.FreeAbelian.Expr.gen.injEq
#print axioms PreMssn.FreeAbelian.Expr.gen.noConfusion
#print axioms PreMssn.FreeAbelian.Expr.gen.sizeOf_spec
#print axioms PreMssn.FreeAbelian.Expr.neg
#print axioms PreMssn.FreeAbelian.Expr.neg.elim
#print axioms PreMssn.FreeAbelian.Expr.neg.inj
#print axioms PreMssn.FreeAbelian.Expr.neg.injEq
#print axioms PreMssn.FreeAbelian.Expr.neg.noConfusion
#print axioms PreMssn.FreeAbelian.Expr.neg.sizeOf_spec
#print axioms PreMssn.FreeAbelian.Expr.noConfusion
#print axioms PreMssn.FreeAbelian.Expr.noConfusionType
#print axioms PreMssn.FreeAbelian.Expr.rec
#print axioms PreMssn.FreeAbelian.Expr.recOn
#print axioms PreMssn.FreeAbelian.Expr.zero
#print axioms PreMssn.FreeAbelian.Expr.zero.elim
#print axioms PreMssn.FreeAbelian.Expr.zero.sizeOf_spec
#print axioms PreMssn.FreeAbelian.Free
#print axioms PreMssn.FreeAbelian.Rel
#print axioms PreMssn.FreeAbelian.Rel.add
#print axioms PreMssn.FreeAbelian.Rel.add_assoc
#print axioms PreMssn.FreeAbelian.Rel.add_comm
#print axioms PreMssn.FreeAbelian.Rel.add_zero
#print axioms PreMssn.FreeAbelian.Rel.below
#print axioms PreMssn.FreeAbelian.Rel.below.add
#print axioms PreMssn.FreeAbelian.Rel.below.add_assoc
#print axioms PreMssn.FreeAbelian.Rel.below.add_comm
#print axioms PreMssn.FreeAbelian.Rel.below.add_zero
#print axioms PreMssn.FreeAbelian.Rel.below.casesOn
#print axioms PreMssn.FreeAbelian.Rel.below.neg
#print axioms PreMssn.FreeAbelian.Rel.below.neg_add_cancel
#print axioms PreMssn.FreeAbelian.Rel.below.rec
#print axioms PreMssn.FreeAbelian.Rel.below.refl
#print axioms PreMssn.FreeAbelian.Rel.below.symm
#print axioms PreMssn.FreeAbelian.Rel.below.trans
#print axioms PreMssn.FreeAbelian.Rel.brecOn
#print axioms PreMssn.FreeAbelian.Rel.casesOn
#print axioms PreMssn.FreeAbelian.Rel.neg
#print axioms PreMssn.FreeAbelian.Rel.neg_add_cancel
#print axioms PreMssn.FreeAbelian.Rel.rec
#print axioms PreMssn.FreeAbelian.Rel.recOn
#print axioms PreMssn.FreeAbelian.Rel.refl
#print axioms PreMssn.FreeAbelian.Rel.symm
#print axioms PreMssn.FreeAbelian.Rel.trans
#print axioms PreMssn.FreeAbelian.exprSetoid
#print axioms PreMssn.FreeAbelian.exprSetoid._proof_1
#print axioms PreMssn.FreeAbelian.extend
#print axioms PreMssn.FreeAbelian.extend._proof_1
#print axioms PreMssn.FreeAbelian.extend._proof_2
#print axioms PreMssn.FreeAbelian.extend_gen
#print axioms PreMssn.FreeAbelian.extension_unique
#print axioms PreMssn.FreeAbelian.freeAdd
#print axioms PreMssn.FreeAbelian.freeAdd._proof_1
#print axioms PreMssn.FreeAbelian.freeGroup
#print axioms PreMssn.FreeAbelian.freeGroup._proof_1
#print axioms PreMssn.FreeAbelian.freeGroup._proof_2
#print axioms PreMssn.FreeAbelian.freeGroup._proof_3
#print axioms PreMssn.FreeAbelian.freeGroup._proof_4
#print axioms PreMssn.FreeAbelian.freeGroup._proof_5
#print axioms PreMssn.FreeAbelian.freeNeg
#print axioms PreMssn.FreeAbelian.freeNeg._proof_1
#print axioms PreMssn.FreeAbelian.gen
#print axioms PreMssn.FreeAbelian.hom_ext
#print axioms PreMssn.FreeAbelian.interpret
#print axioms PreMssn.FreeAbelian.interpret._f
#print axioms PreMssn.FreeAbelian.interpret._sunfold
#print axioms PreMssn.FreeAbelian.interpret._unsafe_rec
#print axioms PreMssn.FreeAbelian.interpret.match_1
#print axioms PreMssn.FreeAbelian.interpret_respects
#print axioms PreMssn.FreeAbelian.map
#print axioms PreMssn.FreeAbelian.map_gen
#print axioms PreMssn.FreeAbelian.ofExpr
#print axioms PreMssn.FreeGroup.AsMultiplicative
#print axioms PreMssn.FreeGroup.AsMultiplicative._sizeOf_1
#print axioms PreMssn.FreeGroup.AsMultiplicative._sizeOf_inst
#print axioms PreMssn.FreeGroup.AsMultiplicative.casesOn
#print axioms PreMssn.FreeGroup.AsMultiplicative.ctorIdx
#print axioms PreMssn.FreeGroup.AsMultiplicative.ext
#print axioms PreMssn.FreeGroup.AsMultiplicative.mk
#print axioms PreMssn.FreeGroup.AsMultiplicative.mk._flat_ctor
#print axioms PreMssn.FreeGroup.AsMultiplicative.mk.inj
#print axioms PreMssn.FreeGroup.AsMultiplicative.mk.injEq
#print axioms PreMssn.FreeGroup.AsMultiplicative.mk.noConfusion
#print axioms PreMssn.FreeGroup.AsMultiplicative.mk.sizeOf_spec
#print axioms PreMssn.FreeGroup.AsMultiplicative.noConfusion
#print axioms PreMssn.FreeGroup.AsMultiplicative.noConfusionType
#print axioms PreMssn.FreeGroup.AsMultiplicative.rec
#print axioms PreMssn.FreeGroup.AsMultiplicative.recOn
#print axioms PreMssn.FreeGroup.AsMultiplicative.val
#print axioms PreMssn.FreeGroup.Expr
#print axioms PreMssn.FreeGroup.Expr._sizeOf_1
#print axioms PreMssn.FreeGroup.Expr._sizeOf_inst
#print axioms PreMssn.FreeGroup.Expr.below
#print axioms PreMssn.FreeGroup.Expr.brecOn
#print axioms PreMssn.FreeGroup.Expr.brecOn.eq
#print axioms PreMssn.FreeGroup.Expr.brecOn.go
#print axioms PreMssn.FreeGroup.Expr.casesOn
#print axioms PreMssn.FreeGroup.Expr.ctorElim
#print axioms PreMssn.FreeGroup.Expr.ctorElimType
#print axioms PreMssn.FreeGroup.Expr.ctorIdx
#print axioms PreMssn.FreeGroup.Expr.gen
#print axioms PreMssn.FreeGroup.Expr.gen.elim
#print axioms PreMssn.FreeGroup.Expr.gen.inj
#print axioms PreMssn.FreeGroup.Expr.gen.injEq
#print axioms PreMssn.FreeGroup.Expr.gen.noConfusion
#print axioms PreMssn.FreeGroup.Expr.gen.sizeOf_spec
#print axioms PreMssn.FreeGroup.Expr.inv
#print axioms PreMssn.FreeGroup.Expr.inv.elim
#print axioms PreMssn.FreeGroup.Expr.inv.inj
#print axioms PreMssn.FreeGroup.Expr.inv.injEq
#print axioms PreMssn.FreeGroup.Expr.inv.noConfusion
#print axioms PreMssn.FreeGroup.Expr.inv.sizeOf_spec
#print axioms PreMssn.FreeGroup.Expr.mul
#print axioms PreMssn.FreeGroup.Expr.mul.elim
#print axioms PreMssn.FreeGroup.Expr.mul.inj
#print axioms PreMssn.FreeGroup.Expr.mul.injEq
#print axioms PreMssn.FreeGroup.Expr.mul.noConfusion
#print axioms PreMssn.FreeGroup.Expr.mul.sizeOf_spec
#print axioms PreMssn.FreeGroup.Expr.noConfusion
#print axioms PreMssn.FreeGroup.Expr.noConfusionType
#print axioms PreMssn.FreeGroup.Expr.one
#print axioms PreMssn.FreeGroup.Expr.one.elim
#print axioms PreMssn.FreeGroup.Expr.one.sizeOf_spec
#print axioms PreMssn.FreeGroup.Expr.rec
#print axioms PreMssn.FreeGroup.Expr.recOn
#print axioms PreMssn.FreeGroup.Free
#print axioms PreMssn.FreeGroup.Group
#print axioms PreMssn.FreeGroup.Group.casesOn
#print axioms PreMssn.FreeGroup.Group.ctorIdx
#print axioms PreMssn.FreeGroup.Group.inverse
#print axioms PreMssn.FreeGroup.Group.inverse_mul
#print axioms PreMssn.FreeGroup.Group.mk
#print axioms PreMssn.FreeGroup.Group.mk._flat_ctor
#print axioms PreMssn.FreeGroup.Group.mk.noConfusion
#print axioms PreMssn.FreeGroup.Group.mul_assoc
#print axioms PreMssn.FreeGroup.Group.mul_inverse
#print axioms PreMssn.FreeGroup.Group.mul_one
#print axioms PreMssn.FreeGroup.Group.noConfusion
#print axioms PreMssn.FreeGroup.Group.noConfusionType
#print axioms PreMssn.FreeGroup.Group.one_mul
#print axioms PreMssn.FreeGroup.Group.rec
#print axioms PreMssn.FreeGroup.Group.recOn
#print axioms PreMssn.FreeGroup.Group.toMul
#print axioms PreMssn.FreeGroup.Group.toOne
#print axioms PreMssn.FreeGroup.Hom
#print axioms PreMssn.FreeGroup.Hom._sizeOf_1
#print axioms PreMssn.FreeGroup.Hom._sizeOf_inst
#print axioms PreMssn.FreeGroup.Hom.casesOn
#print axioms PreMssn.FreeGroup.Hom.comp
#print axioms PreMssn.FreeGroup.Hom.comp._proof_1
#print axioms PreMssn.FreeGroup.Hom.comp._proof_2
#print axioms PreMssn.FreeGroup.Hom.comp._proof_3
#print axioms PreMssn.FreeGroup.Hom.ctorIdx
#print axioms PreMssn.FreeGroup.Hom.map_inv
#print axioms PreMssn.FreeGroup.Hom.map_mul
#print axioms PreMssn.FreeGroup.Hom.map_one
#print axioms PreMssn.FreeGroup.Hom.mk
#print axioms PreMssn.FreeGroup.Hom.mk._flat_ctor
#print axioms PreMssn.FreeGroup.Hom.mk.inj
#print axioms PreMssn.FreeGroup.Hom.mk.injEq
#print axioms PreMssn.FreeGroup.Hom.mk.noConfusion
#print axioms PreMssn.FreeGroup.Hom.mk.sizeOf_spec
#print axioms PreMssn.FreeGroup.Hom.noConfusion
#print axioms PreMssn.FreeGroup.Hom.noConfusionType
#print axioms PreMssn.FreeGroup.Hom.rec
#print axioms PreMssn.FreeGroup.Hom.recOn
#print axioms PreMssn.FreeGroup.Hom.toFun
#print axioms PreMssn.FreeGroup.Perm
#print axioms PreMssn.FreeGroup.Perm._sizeOf_1
#print axioms PreMssn.FreeGroup.Perm._sizeOf_inst
#print axioms PreMssn.FreeGroup.Perm.backward
#print axioms PreMssn.FreeGroup.Perm.casesOn
#print axioms PreMssn.FreeGroup.Perm.ctorIdx
#print axioms PreMssn.FreeGroup.Perm.ext
#print axioms PreMssn.FreeGroup.Perm.forward
#print axioms PreMssn.FreeGroup.Perm.left_inverse
#print axioms PreMssn.FreeGroup.Perm.mk
#print axioms PreMssn.FreeGroup.Perm.mk._flat_ctor
#print axioms PreMssn.FreeGroup.Perm.mk.inj
#print axioms PreMssn.FreeGroup.Perm.mk.injEq
#print axioms PreMssn.FreeGroup.Perm.mk.noConfusion
#print axioms PreMssn.FreeGroup.Perm.mk.sizeOf_spec
#print axioms PreMssn.FreeGroup.Perm.noConfusion
#print axioms PreMssn.FreeGroup.Perm.noConfusionType
#print axioms PreMssn.FreeGroup.Perm.rec
#print axioms PreMssn.FreeGroup.Perm.recOn
#print axioms PreMssn.FreeGroup.Perm.right_inverse
#print axioms PreMssn.FreeGroup.Rel
#print axioms PreMssn.FreeGroup.Rel.below
#print axioms PreMssn.FreeGroup.Rel.below.casesOn
#print axioms PreMssn.FreeGroup.Rel.below.inv
#print axioms PreMssn.FreeGroup.Rel.below.inverse_mul
#print axioms PreMssn.FreeGroup.Rel.below.mul
#print axioms PreMssn.FreeGroup.Rel.below.mul_assoc
#print axioms PreMssn.FreeGroup.Rel.below.mul_inverse
#print axioms PreMssn.FreeGroup.Rel.below.mul_one
#print axioms PreMssn.FreeGroup.Rel.below.one_mul
#print axioms PreMssn.FreeGroup.Rel.below.rec
#print axioms PreMssn.FreeGroup.Rel.below.refl
#print axioms PreMssn.FreeGroup.Rel.below.symm
#print axioms PreMssn.FreeGroup.Rel.below.trans
#print axioms PreMssn.FreeGroup.Rel.brecOn
#print axioms PreMssn.FreeGroup.Rel.casesOn
#print axioms PreMssn.FreeGroup.Rel.inv
#print axioms PreMssn.FreeGroup.Rel.inverse_mul
#print axioms PreMssn.FreeGroup.Rel.mul
#print axioms PreMssn.FreeGroup.Rel.mul_assoc
#print axioms PreMssn.FreeGroup.Rel.mul_inverse
#print axioms PreMssn.FreeGroup.Rel.mul_one
#print axioms PreMssn.FreeGroup.Rel.one_mul
#print axioms PreMssn.FreeGroup.Rel.rec
#print axioms PreMssn.FreeGroup.Rel.recOn
#print axioms PreMssn.FreeGroup.Rel.refl
#print axioms PreMssn.FreeGroup.Rel.symm
#print axioms PreMssn.FreeGroup.Rel.trans
#print axioms PreMssn.FreeGroup.abelianFactor
#print axioms PreMssn.FreeGroup.abelianFactorHom
#print axioms PreMssn.FreeGroup.abelianFactorHom._proof_1
#print axioms PreMssn.FreeGroup.abelianFactorHom._proof_2
#print axioms PreMssn.FreeGroup.abelianFactorHom._proof_3
#print axioms PreMssn.FreeGroup.abelianization
#print axioms PreMssn.FreeGroup.abelianization_factor_unique
#print axioms PreMssn.FreeGroup.abelianization_factors
#print axioms PreMssn.FreeGroup.abelianized_commutator
#print axioms PreMssn.FreeGroup.additiveFreeGroup
#print axioms PreMssn.FreeGroup.additiveFreeGroup._proof_1
#print axioms PreMssn.FreeGroup.additiveFreeGroup._proof_2
#print axioms PreMssn.FreeGroup.additiveFreeGroup._proof_3
#print axioms PreMssn.FreeGroup.additiveFreeGroup._proof_4
#print axioms PreMssn.FreeGroup.additiveFreeGroup._proof_5
#print axioms PreMssn.FreeGroup.commutator
#print axioms PreMssn.FreeGroup.commutator.eq_1
#print axioms PreMssn.FreeGroup.exprSetoid
#print axioms PreMssn.FreeGroup.exprSetoid._proof_1
#print axioms PreMssn.FreeGroup.extend
#print axioms PreMssn.FreeGroup.extend._proof_1
#print axioms PreMssn.FreeGroup.extend._proof_2
#print axioms PreMssn.FreeGroup.extend._proof_3
#print axioms PreMssn.FreeGroup.extend_gen
#print axioms PreMssn.FreeGroup.extension_unique
#print axioms PreMssn.FreeGroup.freeGroup
#print axioms PreMssn.FreeGroup.freeGroup._proof_1
#print axioms PreMssn.FreeGroup.freeGroup._proof_2
#print axioms PreMssn.FreeGroup.freeGroup._proof_3
#print axioms PreMssn.FreeGroup.freeGroup._proof_4
#print axioms PreMssn.FreeGroup.freeGroup._proof_5
#print axioms PreMssn.FreeGroup.freeInv
#print axioms PreMssn.FreeGroup.freeInv._proof_1
#print axioms PreMssn.FreeGroup.freeMul
#print axioms PreMssn.FreeGroup.freeMul._proof_1
#print axioms PreMssn.FreeGroup.gen
#print axioms PreMssn.FreeGroup.generatorPermutation
#print axioms PreMssn.FreeGroup.hom_ext
#print axioms PreMssn.FreeGroup.instCoeFunHomForall
#print axioms PreMssn.FreeGroup.interpret
#print axioms PreMssn.FreeGroup.interpret._f
#print axioms PreMssn.FreeGroup.interpret._sunfold
#print axioms PreMssn.FreeGroup.interpret._unsafe_rec
#print axioms PreMssn.FreeGroup.interpret.match_1
#print axioms PreMssn.FreeGroup.interpret_respects
#print axioms PreMssn.FreeGroup.inv
#print axioms PreMssn.FreeGroup.multiplicativeGroup
#print axioms PreMssn.FreeGroup.multiplicativeGroup._proof_1
#print axioms PreMssn.FreeGroup.multiplicativeGroup._proof_2
#print axioms PreMssn.FreeGroup.multiplicativeGroup._proof_3
#print axioms PreMssn.FreeGroup.multiplicativeGroup._proof_4
#print axioms PreMssn.FreeGroup.multiplicativeGroup._proof_5
#print axioms PreMssn.FreeGroup.ofExpr
#print axioms PreMssn.FreeGroup.permutationGroup
#print axioms PreMssn.FreeGroup.permutationGroup._proof_1
#print axioms PreMssn.FreeGroup.permutationGroup._proof_2
#print axioms PreMssn.FreeGroup.permutationGroup._proof_3
#print axioms PreMssn.FreeGroup.permutationGroup._proof_4
#print axioms PreMssn.FreeGroup.permutationGroup._proof_5
#print axioms PreMssn.FreeGroup.permutationGroup._proof_6
#print axioms PreMssn.FreeGroup.permutationGroup._proof_7
#print axioms PreMssn.FreeGroup.swap01
#print axioms PreMssn.FreeGroup.swap01._proof_1
#print axioms PreMssn.FreeGroup.swap01_squared
#print axioms PreMssn.FreeGroup.swap01_squared._proof_1_1
#print axioms PreMssn.FreeGroup.swap12
#print axioms PreMssn.FreeGroup.swap12_squared
#print axioms PreMssn.FreeGroup.swap12_squared._proof_1_1
#print axioms PreMssn.FreeGroup.two_generator_commutator_nontrivial
#print axioms PreMssn.FreeGroup.two_generator_commutator_nontrivial._proof_1_1
#print axioms PreMssn.FreeWord.Letter
#print axioms PreMssn.FreeWord.Reduced
#print axioms PreMssn.FreeWord.Reduced.below
#print axioms PreMssn.FreeWord.Reduced.below.casesOn
#print axioms PreMssn.FreeWord.Reduced.below.cons
#print axioms PreMssn.FreeWord.Reduced.below.nil
#print axioms PreMssn.FreeWord.Reduced.below.rec
#print axioms PreMssn.FreeWord.Reduced.brecOn
#print axioms PreMssn.FreeWord.Reduced.casesOn
#print axioms PreMssn.FreeWord.Reduced.cons
#print axioms PreMssn.FreeWord.Reduced.nil
#print axioms PreMssn.FreeWord.Reduced.rec
#print axioms PreMssn.FreeWord.Reduced.recOn
#print axioms PreMssn.FreeWord.ReducedWord
#print axioms PreMssn.FreeWord.action
#print axioms PreMssn.FreeWord.action_value
#print axioms PreMssn.FreeWord.emptyWord
#print axioms PreMssn.FreeWord.equality_iff_normal_form
#print axioms PreMssn.FreeWord.flip
#print axioms PreMssn.FreeWord.flip.eq_1
#print axioms PreMssn.FreeWord.flip_flip
#print axioms PreMssn.FreeWord.flip_ne_self
#print axioms PreMssn.FreeWord.flip_value
#print axioms PreMssn.FreeWord.generatorAction
#print axioms PreMssn.FreeWord.inv_inv
#print axioms PreMssn.FreeWord.inv_mul
#print axioms PreMssn.FreeWord.left_cancel
#print axioms PreMssn.FreeWord.letterPermutation
#print axioms PreMssn.FreeWord.letterPermutation._proof_1
#print axioms PreMssn.FreeWord.letterPermutation._proof_2
#print axioms PreMssn.FreeWord.letterValue
#print axioms PreMssn.FreeWord.letterValue.eq_1
#print axioms PreMssn.FreeWord.letter_action
#print axioms PreMssn.FreeWord.mul_inv
#print axioms PreMssn.FreeWord.normalForm
#print axioms PreMssn.FreeWord.normal_form_value
#print axioms PreMssn.FreeWord.push
#print axioms PreMssn.FreeWord.push.eq_1
#print axioms PreMssn.FreeWord.push.eq_2
#print axioms PreMssn.FreeWord.push.match_1
#print axioms PreMssn.FreeWord.pushWord
#print axioms PreMssn.FreeWord.pushWord._proof_1
#print axioms PreMssn.FreeWord.push_flip
#print axioms PreMssn.FreeWord.push_reduced
#print axioms PreMssn.FreeWord.push_value
#print axioms PreMssn.FreeWord.reduce
#print axioms PreMssn.FreeWord.reduce._f
#print axioms PreMssn.FreeWord.reduce._sunfold
#print axioms PreMssn.FreeWord.reduce._unsafe_rec
#print axioms PreMssn.FreeWord.reduce_correct
#print axioms PreMssn.FreeWord.reduce_idempotent
#print axioms PreMssn.FreeWord.reduced_tail
#print axioms PreMssn.FreeWord.reduced_value_normal_form
#print axioms PreMssn.FreeWord.solve_left
#print axioms PreMssn.FreeWord.value
#print axioms PreMssn.FreeWord.value._f
#print axioms PreMssn.FreeWord.value._sunfold
#print axioms PreMssn.FreeWord.value._unsafe_rec
#print axioms PreMssn.FreeWord.value.eq_1
#print axioms PreMssn.FreeWord.value.eq_2
#print axioms PreMssn.FreeWord.value.eq_def
#print axioms PreMssn.FreeWord.word_equality_iff_reduction
#print axioms PreMssn.GraphExtensions.Enumeration
#print axioms PreMssn.GraphExtensions.Enumeration._sizeOf_1
#print axioms PreMssn.GraphExtensions.Enumeration._sizeOf_inst
#print axioms PreMssn.GraphExtensions.Enumeration.casesOn
#print axioms PreMssn.GraphExtensions.Enumeration.ctorIdx
#print axioms PreMssn.GraphExtensions.Enumeration.left_inverse
#print axioms PreMssn.GraphExtensions.Enumeration.map
#print axioms PreMssn.GraphExtensions.Enumeration.mk
#print axioms PreMssn.GraphExtensions.Enumeration.mk._flat_ctor
#print axioms PreMssn.GraphExtensions.Enumeration.mk.inj
#print axioms PreMssn.GraphExtensions.Enumeration.mk.injEq
#print axioms PreMssn.GraphExtensions.Enumeration.mk.noConfusion
#print axioms PreMssn.GraphExtensions.Enumeration.mk.sizeOf_spec
#print axioms PreMssn.GraphExtensions.Enumeration.noConfusion
#print axioms PreMssn.GraphExtensions.Enumeration.noConfusionType
#print axioms PreMssn.GraphExtensions.Enumeration.number
#print axioms PreMssn.GraphExtensions.Enumeration.rec
#print axioms PreMssn.GraphExtensions.Enumeration.recOn
#print axioms PreMssn.GraphExtensions.Enumeration.representative
#print axioms PreMssn.GraphExtensions.Enumeration.right_inverse
#print axioms PreMssn.GraphExtensions.addEdge
#print axioms PreMssn.GraphExtensions.addEdge.match_1
#print axioms PreMssn.GraphExtensions.componentMap
#print axioms PreMssn.GraphExtensions.componentMap._proof_1
#print axioms PreMssn.GraphExtensions.component_count_after_edge
#print axioms PreMssn.GraphExtensions.component_count_after_edge._proof_1_1
#print axioms PreMssn.GraphExtensions.component_count_after_edge._proof_1_2
#print axioms PreMssn.GraphExtensions.component_count_maximum
#print axioms PreMssn.GraphExtensions.component_count_maximum._proof_1_1
#print axioms PreMssn.GraphExtensions.component_map_injective_iff
#print axioms PreMssn.GraphExtensions.component_map_surjective
#print axioms PreMssn.GraphExtensions.connected_added_iff
#print axioms PreMssn.GraphExtensions.connected_eq_of_loops
#print axioms PreMssn.GraphExtensions.connected_old
#print axioms PreMssn.GraphExtensions.enumeration_collision_card_lt
#print axioms PreMssn.GraphExtensions.enumeration_injection_card_le
#print axioms PreMssn.GraphExtensions.enumeration_map_surjective
#print axioms PreMssn.GraphExtensions.enumeration_surjection_card_le
#print axioms PreMssn.GraphExtensions.finite_collision_card_lt
#print axioms PreMssn.GraphExtensions.finite_collision_card_lt._proof_1_1
#print axioms PreMssn.GraphExtensions.finite_surjection_card_le
#print axioms PreMssn.GraphExtensions.graphH1Complex
#print axioms PreMssn.GraphExtensions.graphH1Complex._proof_1
#print axioms PreMssn.GraphExtensions.loopCycle
#print axioms PreMssn.GraphExtensions.loopH1Class
#print axioms PreMssn.GraphExtensions.loop_h1_nonzero
#print axioms PreMssn.GraphHomology.Component
#print axioms PreMssn.GraphHomology.Connected
#print axioms PreMssn.GraphHomology.Connected.below
#print axioms PreMssn.GraphHomology.Connected.below.casesOn
#print axioms PreMssn.GraphHomology.Connected.below.edge
#print axioms PreMssn.GraphHomology.Connected.below.rec
#print axioms PreMssn.GraphHomology.Connected.below.refl
#print axioms PreMssn.GraphHomology.Connected.below.symm
#print axioms PreMssn.GraphHomology.Connected.below.trans
#print axioms PreMssn.GraphHomology.Connected.brecOn
#print axioms PreMssn.GraphHomology.Connected.casesOn
#print axioms PreMssn.GraphHomology.Connected.edge
#print axioms PreMssn.GraphHomology.Connected.rec
#print axioms PreMssn.GraphHomology.Connected.recOn
#print axioms PreMssn.GraphHomology.Connected.refl
#print axioms PreMssn.GraphHomology.Connected.symm
#print axioms PreMssn.GraphHomology.Connected.trans
#print axioms PreMssn.GraphHomology.Finite.adjacent
#print axioms PreMssn.GraphHomology.Finite.componentTotals
#print axioms PreMssn.GraphHomology.Finite.reach
#print axioms PreMssn.GraphHomology.Finite.reach._f
#print axioms PreMssn.GraphHomology.Finite.reach._sunfold
#print axioms PreMssn.GraphHomology.Finite.reach._unsafe_rec
#print axioms PreMssn.GraphHomology.Finite.reach.match_1
#print axioms PreMssn.GraphHomology.Finite.root
#print axioms PreMssn.GraphHomology.Graph
#print axioms PreMssn.GraphHomology.Graph.Edge
#print axioms PreMssn.GraphHomology.Graph.Vertex
#print axioms PreMssn.GraphHomology.Graph._sizeOf_1
#print axioms PreMssn.GraphHomology.Graph._sizeOf_inst
#print axioms PreMssn.GraphHomology.Graph.casesOn
#print axioms PreMssn.GraphHomology.Graph.ctorIdx
#print axioms PreMssn.GraphHomology.Graph.mk
#print axioms PreMssn.GraphHomology.Graph.mk._flat_ctor
#print axioms PreMssn.GraphHomology.Graph.mk.inj
#print axioms PreMssn.GraphHomology.Graph.mk.injEq
#print axioms PreMssn.GraphHomology.Graph.mk.noConfusion
#print axioms PreMssn.GraphHomology.Graph.mk.sizeOf_spec
#print axioms PreMssn.GraphHomology.Graph.noConfusion
#print axioms PreMssn.GraphHomology.Graph.noConfusionType
#print axioms PreMssn.GraphHomology.Graph.rec
#print axioms PreMssn.GraphHomology.Graph.recOn
#print axioms PreMssn.GraphHomology.Graph.source
#print axioms PreMssn.GraphHomology.Graph.target
#print axioms PreMssn.GraphHomology.H0
#print axioms PreMssn.GraphHomology.asCycle
#print axioms PreMssn.GraphHomology.asCycle._proof_1
#print axioms PreMssn.GraphHomology.asCycle._proof_2
#print axioms PreMssn.GraphHomology.asCycle._proof_3
#print axioms PreMssn.GraphHomology.asCycle._proof_4
#print axioms PreMssn.GraphHomology.asCycle._proof_5
#print axioms PreMssn.GraphHomology.boundary
#print axioms PreMssn.GraphHomology.boundary_gen
#print axioms PreMssn.GraphHomology.complex
#print axioms PreMssn.GraphHomology.complex._proof_1
#print axioms PreMssn.GraphHomology.component
#print axioms PreMssn.GraphHomology.componentClass
#print axioms PreMssn.GraphHomology.componentProjection
#print axioms PreMssn.GraphHomology.componentProjection_boundary
#print axioms PreMssn.GraphHomology.componentSetoid
#print axioms PreMssn.GraphHomology.componentSetoid._proof_1
#print axioms PreMssn.GraphHomology.component_eq_iff
#print axioms PreMssn.GraphHomology.cycleValue
#print axioms PreMssn.GraphHomology.cycleValue._proof_1
#print axioms PreMssn.GraphHomology.cycleValue._proof_2
#print axioms PreMssn.GraphHomology.fromComponents
#print axioms PreMssn.GraphHomology.fromH0
#print axioms PreMssn.GraphHomology.fromH0._proof_1
#print axioms PreMssn.GraphHomology.from_to
#print axioms PreMssn.GraphHomology.from_to_vertex
#print axioms PreMssn.GraphHomology.h0ComponentIso
#print axioms PreMssn.GraphHomology.homologyH0Iso
#print axioms PreMssn.GraphHomology.homologyH0Iso._proof_1
#print axioms PreMssn.GraphHomology.homologyH0Iso._proof_2
#print axioms PreMssn.GraphHomology.loop_boundary_zero
#print axioms PreMssn.GraphHomology.punitGroup
#print axioms PreMssn.GraphHomology.punitGroup._proof_1
#print axioms PreMssn.GraphHomology.punitGroup._proof_2
#print axioms PreMssn.GraphHomology.punitGroup._proof_3
#print axioms PreMssn.GraphHomology.punitGroup._proof_4
#print axioms PreMssn.GraphHomology.punitGroup._proof_5
#print axioms PreMssn.GraphHomology.toComponents
#print axioms PreMssn.GraphHomology.toH0
#print axioms PreMssn.GraphHomology.toH0._proof_1
#print axioms PreMssn.GraphHomology.to_from
#print axioms PreMssn.GraphHomology.vertexClass
#print axioms PreMssn.GraphHomology.vertexClass_connected
#print axioms PreMssn.GraphHomology.vertex_class_eq_iff_connected
#print axioms PreMssn.GraphRetraction.chain_retraction_iff_connected
#print axioms PreMssn.GraphRetraction.edgeInclusion
#print axioms PreMssn.GraphRetraction.edgeRetraction
#print axioms PreMssn.GraphRetraction.edgeRetraction.match_1
#print axioms PreMssn.GraphRetraction.edge_retraction_fixes_old
#print axioms PreMssn.GraphRetraction.inclusion
#print axioms PreMssn.GraphRetraction.inclusion._proof_1
#print axioms PreMssn.GraphRetraction.inclusion._proof_2
#print axioms PreMssn.GraphRetraction.inclusion_boundary
#print axioms PreMssn.GraphRetraction.inclusion_vertex
#print axioms PreMssn.GraphRetraction.middle_retraction_iff_connected
#print axioms PreMssn.GraphRetraction.path_chain
#print axioms PreMssn.GraphRetraction.retraction
#print axioms PreMssn.GraphRetraction.retraction._proof_1
#print axioms PreMssn.GraphRetraction.retraction._proof_2
#print axioms PreMssn.GraphRetraction.retraction_boundary
#print axioms PreMssn.GraphRetraction.vertexHomology
#print axioms PreMssn.GraphRetraction.vertex_homology_eq_iff
#print axioms PreMssn.Homologous
#print axioms PreMssn.Homology.AddHom
#print axioms PreMssn.Homology.AddHom._sizeOf_1
#print axioms PreMssn.Homology.AddHom._sizeOf_inst
#print axioms PreMssn.Homology.AddHom.casesOn
#print axioms PreMssn.Homology.AddHom.comp
#print axioms PreMssn.Homology.AddHom.comp._proof_1
#print axioms PreMssn.Homology.AddHom.comp._proof_2
#print axioms PreMssn.Homology.AddHom.ctorIdx
#print axioms PreMssn.Homology.AddHom.identity
#print axioms PreMssn.Homology.AddHom.identity._proof_1
#print axioms PreMssn.Homology.AddHom.identity._proof_2
#print axioms PreMssn.Homology.AddHom.map_add
#print axioms PreMssn.Homology.AddHom.map_neg
#print axioms PreMssn.Homology.AddHom.map_sub
#print axioms PreMssn.Homology.AddHom.map_zero
#print axioms PreMssn.Homology.AddHom.mk
#print axioms PreMssn.Homology.AddHom.mk._flat_ctor
#print axioms PreMssn.Homology.AddHom.mk.inj
#print axioms PreMssn.Homology.AddHom.mk.injEq
#print axioms PreMssn.Homology.AddHom.mk.noConfusion
#print axioms PreMssn.Homology.AddHom.mk.sizeOf_spec
#print axioms PreMssn.Homology.AddHom.noConfusion
#print axioms PreMssn.Homology.AddHom.noConfusionType
#print axioms PreMssn.Homology.AddHom.rec
#print axioms PreMssn.Homology.AddHom.recOn
#print axioms PreMssn.Homology.AddHom.toFun
#print axioms PreMssn.Homology.AddHom.zero
#print axioms PreMssn.Homology.AddHom.zero._proof_1
#print axioms PreMssn.Homology.AddIso
#print axioms PreMssn.Homology.AddIso._sizeOf_1
#print axioms PreMssn.Homology.AddIso._sizeOf_inst
#print axioms PreMssn.Homology.AddIso.backward
#print axioms PreMssn.Homology.AddIso.casesOn
#print axioms PreMssn.Homology.AddIso.comp
#print axioms PreMssn.Homology.AddIso.comp._proof_1
#print axioms PreMssn.Homology.AddIso.comp._proof_2
#print axioms PreMssn.Homology.AddIso.ctorIdx
#print axioms PreMssn.Homology.AddIso.forward
#print axioms PreMssn.Homology.AddIso.left_inverse
#print axioms PreMssn.Homology.AddIso.mk
#print axioms PreMssn.Homology.AddIso.mk._flat_ctor
#print axioms PreMssn.Homology.AddIso.mk.inj
#print axioms PreMssn.Homology.AddIso.mk.injEq
#print axioms PreMssn.Homology.AddIso.mk.noConfusion
#print axioms PreMssn.Homology.AddIso.mk.sizeOf_spec
#print axioms PreMssn.Homology.AddIso.noConfusion
#print axioms PreMssn.Homology.AddIso.noConfusionType
#print axioms PreMssn.Homology.AddIso.rec
#print axioms PreMssn.Homology.AddIso.recOn
#print axioms PreMssn.Homology.AddIso.right_inverse
#print axioms PreMssn.Homology.Complex
#print axioms PreMssn.Homology.Complex._sizeOf_1
#print axioms PreMssn.Homology.Complex._sizeOf_inst
#print axioms PreMssn.Homology.Complex.boundary
#print axioms PreMssn.Homology.Complex.casesOn
#print axioms PreMssn.Homology.Complex.ctorIdx
#print axioms PreMssn.Homology.Complex.differential
#print axioms PreMssn.Homology.Complex.lower
#print axioms PreMssn.Homology.Complex.lowerGroup
#print axioms PreMssn.Homology.Complex.middle
#print axioms PreMssn.Homology.Complex.middleGroup
#print axioms PreMssn.Homology.Complex.mk
#print axioms PreMssn.Homology.Complex.mk._flat_ctor
#print axioms PreMssn.Homology.Complex.mk.inj
#print axioms PreMssn.Homology.Complex.mk.injEq
#print axioms PreMssn.Homology.Complex.mk.noConfusion
#print axioms PreMssn.Homology.Complex.mk.sizeOf_spec
#print axioms PreMssn.Homology.Complex.noConfusion
#print axioms PreMssn.Homology.Complex.noConfusionType
#print axioms PreMssn.Homology.Complex.rec
#print axioms PreMssn.Homology.Complex.recOn
#print axioms PreMssn.Homology.Complex.square_zero
#print axioms PreMssn.Homology.Complex.upper
#print axioms PreMssn.Homology.Complex.upperGroup
#print axioms PreMssn.Homology.Cycle
#print axioms PreMssn.Homology.Homology
#print axioms PreMssn.Homology.ImageQuotient
#print axioms PreMssn.Homology.ImageRel
#print axioms PreMssn.Homology.Morphism
#print axioms PreMssn.Homology.Morphism._sizeOf_1
#print axioms PreMssn.Homology.Morphism._sizeOf_inst
#print axioms PreMssn.Homology.Morphism.boundary_commutes
#print axioms PreMssn.Homology.Morphism.casesOn
#print axioms PreMssn.Homology.Morphism.ctorIdx
#print axioms PreMssn.Homology.Morphism.differential_commutes
#print axioms PreMssn.Homology.Morphism.lower
#print axioms PreMssn.Homology.Morphism.middle
#print axioms PreMssn.Homology.Morphism.mk
#print axioms PreMssn.Homology.Morphism.mk._flat_ctor
#print axioms PreMssn.Homology.Morphism.mk.inj
#print axioms PreMssn.Homology.Morphism.mk.injEq
#print axioms PreMssn.Homology.Morphism.mk.noConfusion
#print axioms PreMssn.Homology.Morphism.mk.sizeOf_spec
#print axioms PreMssn.Homology.Morphism.noConfusion
#print axioms PreMssn.Homology.Morphism.noConfusionType
#print axioms PreMssn.Homology.Morphism.rec
#print axioms PreMssn.Homology.Morphism.recOn
#print axioms PreMssn.Homology.Morphism.upper
#print axioms PreMssn.Homology.boundaryCycle
#print axioms PreMssn.Homology.boundaryCycle._proof_1
#print axioms PreMssn.Homology.boundaryCycle._proof_2
#print axioms PreMssn.Homology.boundaryCycle._proof_3
#print axioms PreMssn.Homology.boundaryCycle._proof_4
#print axioms PreMssn.Homology.cycleGroup
#print axioms PreMssn.Homology.cycleGroup._proof_1
#print axioms PreMssn.Homology.cycleGroup._proof_2
#print axioms PreMssn.Homology.cycleGroup._proof_3
#print axioms PreMssn.Homology.cycleGroup._proof_4
#print axioms PreMssn.Homology.cycleGroup._proof_5
#print axioms PreMssn.Homology.cycleGroup._proof_6
#print axioms PreMssn.Homology.cycleGroup._proof_7
#print axioms PreMssn.Homology.cycleGroup._proof_8
#print axioms PreMssn.Homology.cycleGroup._proof_9
#print axioms PreMssn.Homology.cycleMap
#print axioms PreMssn.Homology.cycleMap._proof_1
#print axioms PreMssn.Homology.cycleMap._proof_2
#print axioms PreMssn.Homology.cycleMap._proof_3
#print axioms PreMssn.Homology.cycleMap._proof_4
#print axioms PreMssn.Homology.cycleMap._proof_5
#print axioms PreMssn.Homology.cycleMap_boundary
#print axioms PreMssn.Homology.cycleMap_respects_classes
#print axioms PreMssn.Homology.homologyMap
#print axioms PreMssn.Homology.homologyMap._proof_1
#print axioms PreMssn.Homology.homologyMap._proof_2
#print axioms PreMssn.Homology.homologyMap._proof_3
#print axioms PreMssn.Homology.imageRel_add
#print axioms PreMssn.Homology.imageRel_neg
#print axioms PreMssn.Homology.imageRel_refl
#print axioms PreMssn.Homology.imageRel_symm
#print axioms PreMssn.Homology.imageRel_trans
#print axioms PreMssn.Homology.imageSetoid
#print axioms PreMssn.Homology.imageSetoid._proof_1
#print axioms PreMssn.Homology.induced_homology_injective
#print axioms PreMssn.Homology.induced_homology_retraction
#print axioms PreMssn.Homology.instCoeFunAddHomForall
#print axioms PreMssn.Homology.integerClass
#print axioms PreMssn.Homology.integerComplex
#print axioms PreMssn.Homology.integerComplex._proof_1
#print axioms PreMssn.Homology.integerComplex._proof_2
#print axioms PreMssn.Homology.integerComplex._proof_3
#print axioms PreMssn.Homology.integerCycle
#print axioms PreMssn.Homology.integerCycle._proof_1
#print axioms PreMssn.Homology.integerRepresentative
#print axioms PreMssn.Homology.integer_class_eq_iff
#print axioms PreMssn.Homology.integer_class_zero_iff
#print axioms PreMssn.Homology.integer_representative_classifies
#print axioms PreMssn.Homology.integer_representative_classifies._proof_1_1
#print axioms PreMssn.Homology.integer_representative_classifies._proof_1_2
#print axioms PreMssn.Homology.integral_two_torsion_doubles_to_zero
#print axioms PreMssn.Homology.integral_two_torsion_nonzero
#print axioms PreMssn.Homology.integral_two_torsion_nonzero._proof_1_1
#print axioms PreMssn.Homology.quotientAdd
#print axioms PreMssn.Homology.quotientAdd._proof_1
#print axioms PreMssn.Homology.quotientDescend
#print axioms PreMssn.Homology.quotientDescend._proof_1
#print axioms PreMssn.Homology.quotientDescend._proof_2
#print axioms PreMssn.Homology.quotientGroup
#print axioms PreMssn.Homology.quotientGroup._proof_1
#print axioms PreMssn.Homology.quotientGroup._proof_2
#print axioms PreMssn.Homology.quotientGroup._proof_3
#print axioms PreMssn.Homology.quotientGroup._proof_4
#print axioms PreMssn.Homology.quotientGroup._proof_5
#print axioms PreMssn.Homology.quotientNeg
#print axioms PreMssn.Homology.quotientNeg._proof_1
#print axioms PreMssn.Homology.quotientProjection
#print axioms PreMssn.Homology.quotientProjection._proof_1
#print axioms PreMssn.Homology.quotientProjection._proof_2
#print axioms PreMssn.Homology.quotientSub
#print axioms PreMssn.Homology.quotientZero
#print axioms PreMssn.Homology.quotient_class_eq_iff
#print axioms PreMssn.Homology.quotient_class_zero_iff
#print axioms PreMssn.IntegerAction.fromInteger
#print axioms PreMssn.IntegerAction.fromInteger._proof_1
#print axioms PreMssn.IntegerAction.hom_multiple
#print axioms PreMssn.IntegerAction.hom_nsmul
#print axioms PreMssn.IntegerAction.integer_induction
#print axioms PreMssn.IntegerAction.integer_induction._proof_1_1
#print axioms PreMssn.IntegerAction.multiple
#print axioms PreMssn.IntegerAction.multiple.match_1
#print axioms PreMssn.IntegerAction.multiple_add
#print axioms PreMssn.IntegerAction.multiple_add._proof_1_1
#print axioms PreMssn.IntegerAction.multiple_add._proof_1_2
#print axioms PreMssn.IntegerAction.multiple_integer
#print axioms PreMssn.IntegerAction.multiple_one
#print axioms PreMssn.IntegerAction.multiple_pred
#print axioms PreMssn.IntegerAction.multiple_pred._proof_1_1
#print axioms PreMssn.IntegerAction.multiple_succ
#print axioms PreMssn.IntegerAction.multiple_succ._proof_1_1
#print axioms PreMssn.IntegerAction.multiple_zero
#print axioms PreMssn.IntegerAction.nsmul_integer
#print axioms PreMssn.IsBoundary
#print axioms PreMssn.IsCycle
#print axioms PreMssn.Observation.D2Edge
#print axioms PreMssn.Observation.D2Map
#print axioms PreMssn.Observation.D2Map._sizeOf_1
#print axioms PreMssn.Observation.D2Map._sizeOf_inst
#print axioms PreMssn.Observation.D2Map.casesOn
#print axioms PreMssn.Observation.D2Map.ctorIdx
#print axioms PreMssn.Observation.D2Map.mk
#print axioms PreMssn.Observation.D2Map.mk._flat_ctor
#print axioms PreMssn.Observation.D2Map.mk.inj
#print axioms PreMssn.Observation.D2Map.mk.injEq
#print axioms PreMssn.Observation.D2Map.mk.noConfusion
#print axioms PreMssn.Observation.D2Map.mk.sizeOf_spec
#print axioms PreMssn.Observation.D2Map.noConfusion
#print axioms PreMssn.Observation.D2Map.noConfusionType
#print axioms PreMssn.Observation.D2Map.preserves
#print axioms PreMssn.Observation.D2Map.rec
#print axioms PreMssn.Observation.D2Map.recOn
#print axioms PreMssn.Observation.D2Map.vertices
#print axioms PreMssn.Observation.Observed
#print axioms PreMssn.Observation.SameProfile
#print axioms PreMssn.Observation.collapsed_quotient_barrier
#print axioms PreMssn.Observation.empty_profiles_equal
#print axioms PreMssn.Observation.pointedMap
#print axioms PreMssn.Observation.pointedMap._proof_1
#print axioms PreMssn.Observation.pointed_map_endpoints
#print axioms PreMssn.Observation.pointed_map_exists_unique
#print axioms PreMssn.Observation.pointed_map_unique
#print axioms PreMssn.Observation.profileClass
#print axioms PreMssn.Observation.profileSetoid
#print axioms PreMssn.Observation.profileSetoid._proof_1
#print axioms PreMssn.Observation.profile_class_eq_iff
#print axioms PreMssn.Observation.task_descent_iff
#print axioms PreMssn.Observation.task_descent_unique
#print axioms PreMssn.Replay.bit
#print axioms PreMssn.Replay.decimalDigit
#print axioms PreMssn.Replay.endpointPairs
#print axioms PreMssn.Replay.endpointPairs._f
#print axioms PreMssn.Replay.endpointPairs._sunfold
#print axioms PreMssn.Replay.endpointPairs._unsafe_rec
#print axioms PreMssn.Replay.endpointPairs.match_1
#print axioms PreMssn.Replay.factorOK
#print axioms PreMssn.Replay.intCSV
#print axioms PreMssn.Replay.natural
#print axioms PreMssn.Replay.nums
#print axioms PreMssn.Replay.nums.match_1
#print axioms PreMssn.Replay.run
#print axioms PreMssn.Replay.run._sparseCasesOn_1
#print axioms PreMssn.Replay.run.match_1
#print axioms PreMssn.Replay.run.match_10
#print axioms PreMssn.Replay.run.match_4
#print axioms PreMssn.Replay.run.match_6
#print axioms PreMssn.Replay.run.match_8
#print axioms PreMssn.Replay.traceEdges
#print axioms PreMssn.Replay.traceEdges._f
#print axioms PreMssn.Replay.traceEdges._sparseCasesOn_1
#print axioms PreMssn.Replay.traceEdges._sunfold
#print axioms PreMssn.Replay.traceEdges._unsafe_rec
#print axioms PreMssn.Replay.traceEdges.match_1
#print axioms PreMssn.Replay.wordRecovery
#print axioms PreMssn.Replay.wordRecovery.match_1
#print axioms PreMssn.ReportImage
#print axioms PreMssn.TriangleDegree.class_eq_iff
#print axioms PreMssn.TriangleDegree.classify
#print axioms PreMssn.TriangleDegree.classify.eq_1
#print axioms PreMssn.TriangleDegree.classify_diagonal
#print axioms PreMssn.TriangleDegree.classify_refuses_iff
#print axioms PreMssn.TriangleDegree.classify_refuses_iff._simp_1_2
#print axioms PreMssn.TriangleDegree.complex
#print axioms PreMssn.TriangleDegree.complex._proof_1
#print axioms PreMssn.TriangleDegree.coordinate
#print axioms PreMssn.TriangleDegree.coordinate._proof_1
#print axioms PreMssn.TriangleDegree.coordinate._proof_2
#print axioms PreMssn.TriangleDegree.cycle
#print axioms PreMssn.TriangleDegree.cycle._proof_1
#print axioms PreMssn.TriangleDegree.cycleClass
#print axioms PreMssn.TriangleDegree.degree_two_torsion
#print axioms PreMssn.TriangleDegree.diagonalHom
#print axioms PreMssn.TriangleDegree.diagonalHom._proof_1
#print axioms PreMssn.TriangleDegree.diagonalHom._proof_2
#print axioms PreMssn.TriangleDegree.encoded_classification
#print axioms PreMssn.TriangleDegree.faceBoundary
#print axioms PreMssn.TriangleDegree.faceBoundary._proof_1
#print axioms PreMssn.TriangleDegree.faceBoundary._proof_2
#print axioms PreMssn.TriangleDegree.fromInteger
#print axioms PreMssn.TriangleDegree.fromInteger._proof_1
#print axioms PreMssn.TriangleDegree.fromInteger._proof_2
#print axioms PreMssn.TriangleDegree.h1Iso
#print axioms PreMssn.TriangleDegree.h1Iso._proof_1
#print axioms PreMssn.TriangleDegree.h1Iso._proof_2
#print axioms PreMssn.TriangleDegree.toInteger
#print axioms PreMssn.TriangleDegree.toInteger._proof_1
#print axioms PreMssn.TriangleDegree.toInteger._proof_2
#print axioms PreMssn.TriangleHomology.Chain
#print axioms PreMssn.TriangleHomology.Chain._sizeOf_1
#print axioms PreMssn.TriangleHomology.Chain._sizeOf_inst
#print axioms PreMssn.TriangleHomology.Chain.casesOn
#print axioms PreMssn.TriangleHomology.Chain.ctorIdx
#print axioms PreMssn.TriangleHomology.Chain.ext
#print axioms PreMssn.TriangleHomology.Chain.mk
#print axioms PreMssn.TriangleHomology.Chain.mk._flat_ctor
#print axioms PreMssn.TriangleHomology.Chain.mk.inj
#print axioms PreMssn.TriangleHomology.Chain.mk.injEq
#print axioms PreMssn.TriangleHomology.Chain.mk.noConfusion
#print axioms PreMssn.TriangleHomology.Chain.mk.sizeOf_spec
#print axioms PreMssn.TriangleHomology.Chain.noConfusion
#print axioms PreMssn.TriangleHomology.Chain.noConfusionType
#print axioms PreMssn.TriangleHomology.Chain.rec
#print axioms PreMssn.TriangleHomology.Chain.recOn
#print axioms PreMssn.TriangleHomology.Chain.x
#print axioms PreMssn.TriangleHomology.Chain.y
#print axioms PreMssn.TriangleHomology.Chain.z
#print axioms PreMssn.TriangleHomology.attachment
#print axioms PreMssn.TriangleHomology.attachment._proof_1
#print axioms PreMssn.TriangleHomology.attachment._proof_2
#print axioms PreMssn.TriangleHomology.attachment_has_no_chain_retraction
#print axioms PreMssn.TriangleHomology.attachment_kills_h1
#print axioms PreMssn.TriangleHomology.chainGroup
#print axioms PreMssn.TriangleHomology.chainGroup._proof_1
#print axioms PreMssn.TriangleHomology.chainGroup._proof_2
#print axioms PreMssn.TriangleHomology.chainGroup._proof_3
#print axioms PreMssn.TriangleHomology.chainGroup._proof_4
#print axioms PreMssn.TriangleHomology.chainGroup._proof_5
#print axioms PreMssn.TriangleHomology.classify
#print axioms PreMssn.TriangleHomology.classify.eq_1
#print axioms PreMssn.TriangleHomology.classify_filled
#print axioms PreMssn.TriangleHomology.classify_refuses_iff
#print axioms PreMssn.TriangleHomology.classify_refuses_iff._simp_1_2
#print axioms PreMssn.TriangleHomology.classify_unfilled
#print axioms PreMssn.TriangleHomology.cycleCoordinate
#print axioms PreMssn.TriangleHomology.cycleCoordinate._proof_1
#print axioms PreMssn.TriangleHomology.cycleCoordinate._proof_2
#print axioms PreMssn.TriangleHomology.diagonal
#print axioms PreMssn.TriangleHomology.diagonal.eq_1
#print axioms PreMssn.TriangleHomology.differential
#print axioms PreMssn.TriangleHomology.differential._proof_1
#print axioms PreMssn.TriangleHomology.differential._proof_2
#print axioms PreMssn.TriangleHomology.differential._proof_3
#print axioms PreMssn.TriangleHomology.differential._proof_4
#print axioms PreMssn.TriangleHomology.differential._proof_5
#print axioms PreMssn.TriangleHomology.faceBoundary
#print axioms PreMssn.TriangleHomology.faceBoundary._proof_1
#print axioms PreMssn.TriangleHomology.faceBoundary._proof_2
#print axioms PreMssn.TriangleHomology.filledComplex
#print axioms PreMssn.TriangleHomology.filledComplex._proof_1
#print axioms PreMssn.TriangleHomology.filledH1Iso
#print axioms PreMssn.TriangleHomology.filledH1Iso._proof_1
#print axioms PreMssn.TriangleHomology.filledH1Iso._proof_2
#print axioms PreMssn.TriangleHomology.filled_cycle_is_boundary
#print axioms PreMssn.TriangleHomology.filled_h1_zero
#print axioms PreMssn.TriangleHomology.fromInteger
#print axioms PreMssn.TriangleHomology.instDecidableEqChain
#print axioms PreMssn.TriangleHomology.instDecidableEqChain.decEq
#print axioms PreMssn.TriangleHomology.instDecidableEqChain.decEq._proof_1
#print axioms PreMssn.TriangleHomology.instDecidableEqChain.decEq._proof_2
#print axioms PreMssn.TriangleHomology.instDecidableEqChain.decEq._proof_3
#print axioms PreMssn.TriangleHomology.instDecidableEqChain.decEq._proof_4
#print axioms PreMssn.TriangleHomology.instDecidableEqChain.decEq.match_1
#print axioms PreMssn.TriangleHomology.instReprChain
#print axioms PreMssn.TriangleHomology.instReprChain.repr
#print axioms PreMssn.TriangleHomology.kernel_coordinates_iff
#print axioms PreMssn.TriangleHomology.kernel_iff
#print axioms PreMssn.TriangleHomology.kernel_iff._proof_1_1
#print axioms PreMssn.TriangleHomology.kernel_iff._proof_1_2
#print axioms PreMssn.TriangleHomology.kernel_unique_coordinate
#print axioms PreMssn.TriangleHomology.paper_boundary_matches
#print axioms PreMssn.TriangleHomology.toInteger
#print axioms PreMssn.TriangleHomology.toInteger._proof_1
#print axioms PreMssn.TriangleHomology.unfilledClass
#print axioms PreMssn.TriangleHomology.unfilledComplex
#print axioms PreMssn.TriangleHomology.unfilledComplex._proof_1
#print axioms PreMssn.TriangleHomology.unfilledCycle
#print axioms PreMssn.TriangleHomology.unfilledCycle._proof_1
#print axioms PreMssn.TriangleHomology.unfilledCycle._proof_2
#print axioms PreMssn.TriangleHomology.unfilledCycle._proof_3
#print axioms PreMssn.TriangleHomology.unfilledCycle._proof_4
#print axioms PreMssn.TriangleHomology.unfilledCycle._proof_5
#print axioms PreMssn.TriangleHomology.unfilledH1Iso
#print axioms PreMssn.TriangleHomology.unfilledH1Iso._proof_1
#print axioms PreMssn.TriangleHomology.unfilledH1Iso._proof_2
#print axioms PreMssn.TriangleHomology.unfilled_class_eq_iff
#print axioms PreMssn.TriangleHomology.unfilled_generator_nonzero
#print axioms PreMssn.UnionComponents.EdgeCarrier
#print axioms PreMssn.UnionComponents.EdgeCarrier._f
#print axioms PreMssn.UnionComponents.EdgeCarrier._sunfold
#print axioms PreMssn.UnionComponents.EdgeCarrier._unsafe_rec
#print axioms PreMssn.UnionComponents.EdgeCarrier.match_1
#print axioms PreMssn.UnionComponents.Representative
#print axioms PreMssn.UnionComponents.canonical
#print axioms PreMssn.UnionComponents.canonical_eq_iff
#print axioms PreMssn.UnionComponents.canonical_eq_iff_h0
#print axioms PreMssn.UnionComponents.canonical_idempotent
#print axioms PreMssn.UnionComponents.canonical_label
#print axioms PreMssn.UnionComponents.canonical_mem
#print axioms PreMssn.UnionComponents.componentRepresentative
#print axioms PreMssn.UnionComponents.componentRepresentative._proof_1
#print axioms PreMssn.UnionComponents.componentRepresentative._proof_2
#print axioms PreMssn.UnionComponents.componentTotals
#print axioms PreMssn.UnionComponents.component_representative_inverse
#print axioms PreMssn.UnionComponents.computedH0Iso
#print axioms PreMssn.UnionComponents.connected_nil_iff
#print axioms PreMssn.UnionComponents.find_minimum
#print axioms PreMssn.UnionComponents.graph
#print axioms PreMssn.UnionComponents.label_idempotent
#print axioms PreMssn.UnionComponents.labels
#print axioms PreMssn.UnionComponents.labels._f
#print axioms PreMssn.UnionComponents.labels._sunfold
#print axioms PreMssn.UnionComponents.labels._unsafe_rec
#print axioms PreMssn.UnionComponents.labels.eq_1
#print axioms PreMssn.UnionComponents.labels.eq_2
#print axioms PreMssn.UnionComponents.labels.eq_def
#print axioms PreMssn.UnionComponents.labels.match_1
#print axioms PreMssn.UnionComponents.labels_eq_iff_connected
#print axioms PreMssn.UnionComponents.labels_eq_iff_h0
#print axioms PreMssn.UnionComponents.merge
#print axioms PreMssn.UnionComponents.merge.eq_1
#print axioms PreMssn.UnionComponents.merge_a
#print axioms PreMssn.UnionComponents.merge_b
#print axioms PreMssn.UnionComponents.merge_eq_iff
#print axioms PreMssn.UnionComponents.naturalRoot
#print axioms PreMssn.UnionComponents.naturalRoot.eq_1
#print axioms PreMssn.UnionComponents.natural_root_eq_iff_connected
#print axioms PreMssn.UnionComponents.natural_root_minimum
#print axioms PreMssn.UnionComponents.old_connected
#print axioms PreMssn.UnionComponents.range_ordered
#print axioms PreMssn.UnionComponents.representative_component_inverse
#print axioms PreMssn.UnionComponents.source
#print axioms PreMssn.UnionComponents.source._f
#print axioms PreMssn.UnionComponents.source._proof_1
#print axioms PreMssn.UnionComponents.source._sunfold
#print axioms PreMssn.UnionComponents.source._unsafe_rec
#print axioms PreMssn.UnionComponents.source.match_1
#print axioms PreMssn.UnionComponents.target
#print axioms PreMssn.UnionComponents.target._f
#print axioms PreMssn.UnionComponents.target._sunfold
#print axioms PreMssn.UnionComponents.target._unsafe_rec
#print axioms PreMssn.UnionComponents.vertex_connected_to_label
#print axioms PreMssn.WedgeHomology.asCycle
#print axioms PreMssn.WedgeHomology.asCycle._proof_1
#print axioms PreMssn.WedgeHomology.asCycle._proof_2
#print axioms PreMssn.WedgeHomology.asCycle._proof_3
#print axioms PreMssn.WedgeHomology.asCycle._proof_4
#print axioms PreMssn.WedgeHomology.boundary_zero
#print axioms PreMssn.WedgeHomology.commutatorClass
#print axioms PreMssn.WedgeHomology.commutator_class_zero
#print axioms PreMssn.WedgeHomology.commutator_distinction
#print axioms PreMssn.WedgeHomology.cycleValue
#print axioms PreMssn.WedgeHomology.cycleValue._proof_1
#print axioms PreMssn.WedgeHomology.cycleValue._proof_2
#print axioms PreMssn.WedgeHomology.edgeNumber
#print axioms PreMssn.WedgeHomology.edgeNumber._proof_1
#print axioms PreMssn.WedgeHomology.edge_number_left
#print axioms PreMssn.WedgeHomology.edge_number_left._proof_1_1
#print axioms PreMssn.WedgeHomology.edge_number_right
#print axioms PreMssn.WedgeHomology.edge_number_right._proof_1_1
#print axioms PreMssn.WedgeHomology.fromFree
#print axioms PreMssn.WedgeHomology.numberedEdge
#print axioms PreMssn.WedgeHomology.toFree
#print axioms PreMssn.WedgeHomology.toFree._proof_1
#print axioms PreMssn.WedgeHomology.wedge
#print axioms PreMssn.WedgeHomology.wedgeH1Coordinates
#print axioms PreMssn.WedgeHomology.wedgeH1Iso
#print axioms PreMssn.WedgeHomology.wedgeH1Iso._proof_1
#print axioms PreMssn.WedgeHomology.wedgeH1Iso._proof_2
#print axioms PreMssn.WordIso
#print axioms PreMssn.WordIso._sizeOf_1
#print axioms PreMssn.WordIso._sizeOf_inst
#print axioms PreMssn.WordIso.backward
#print axioms PreMssn.WordIso.backward_append
#print axioms PreMssn.WordIso.backward_empty
#print axioms PreMssn.WordIso.casesOn
#print axioms PreMssn.WordIso.ctorIdx
#print axioms PreMssn.WordIso.forward
#print axioms PreMssn.WordIso.forward_append
#print axioms PreMssn.WordIso.forward_empty
#print axioms PreMssn.WordIso.left_inverse
#print axioms PreMssn.WordIso.mk
#print axioms PreMssn.WordIso.mk._flat_ctor
#print axioms PreMssn.WordIso.mk.inj
#print axioms PreMssn.WordIso.mk.injEq
#print axioms PreMssn.WordIso.mk.noConfusion
#print axioms PreMssn.WordIso.mk.sizeOf_spec
#print axioms PreMssn.WordIso.noConfusion
#print axioms PreMssn.WordIso.noConfusionType
#print axioms PreMssn.WordIso.rec
#print axioms PreMssn.WordIso.recOn
#print axioms PreMssn.WordIso.right_inverse
#print axioms PreMssn.WordIso.symm
#print axioms PreMssn.WordRecovery.EdgeSyntax
#print axioms PreMssn.WordRecovery.EdgeSyntax._sizeOf_1
#print axioms PreMssn.WordRecovery.EdgeSyntax._sizeOf_inst
#print axioms PreMssn.WordRecovery.EdgeSyntax.arrow
#print axioms PreMssn.WordRecovery.EdgeSyntax.casesOn
#print axioms PreMssn.WordRecovery.EdgeSyntax.ctorIdx
#print axioms PreMssn.WordRecovery.EdgeSyntax.first
#print axioms PreMssn.WordRecovery.EdgeSyntax.last
#print axioms PreMssn.WordRecovery.EdgeSyntax.mk
#print axioms PreMssn.WordRecovery.EdgeSyntax.mk._flat_ctor
#print axioms PreMssn.WordRecovery.EdgeSyntax.mk.inj
#print axioms PreMssn.WordRecovery.EdgeSyntax.mk.injEq
#print axioms PreMssn.WordRecovery.EdgeSyntax.mk.noConfusion
#print axioms PreMssn.WordRecovery.EdgeSyntax.mk.sizeOf_spec
#print axioms PreMssn.WordRecovery.EdgeSyntax.noConfusion
#print axioms PreMssn.WordRecovery.EdgeSyntax.noConfusionType
#print axioms PreMssn.WordRecovery.EdgeSyntax.rec
#print axioms PreMssn.WordRecovery.EdgeSyntax.recOn
#print axioms PreMssn.WordRecovery.Image
#print axioms PreMssn.WordRecovery.decimal_encoding_append
#print axioms PreMssn.WordRecovery.decimal_encoding_injective
#print axioms PreMssn.WordRecovery.decimal_encoding_length
#print axioms PreMssn.WordRecovery.decimal_encoding_length._proof_1_3
#print axioms PreMssn.WordRecovery.decimal_encoding_not_surjective
#print axioms PreMssn.WordRecovery.decimal_encoding_not_surjective._proof_1_1
#print axioms PreMssn.WordRecovery.decimal_roundtrip
#print axioms PreMssn.WordRecovery.decodeDecimal
#print axioms PreMssn.WordRecovery.decodeDecimal._f
#print axioms PreMssn.WordRecovery.decodeDecimal._sparseCasesOn_1
#print axioms PreMssn.WordRecovery.decodeDecimal._sparseCasesOn_1.else_eq
#print axioms PreMssn.WordRecovery.decodeDecimal._sunfold
#print axioms PreMssn.WordRecovery.decodeDecimal._unsafe_rec
#print axioms PreMssn.WordRecovery.decodeDecimal.eq_1
#print axioms PreMssn.WordRecovery.decodeDecimal.eq_2
#print axioms PreMssn.WordRecovery.decodeDecimal.eq_3
#print axioms PreMssn.WordRecovery.decodeDecimal.eq_def
#print axioms PreMssn.WordRecovery.decodeDecimal.match_1
#print axioms PreMssn.WordRecovery.decodeDigit
#print axioms PreMssn.WordRecovery.decodeEdge
#print axioms PreMssn.WordRecovery.decode_encoded_digit
#print axioms PreMssn.WordRecovery.decode_encoded_digit._proof_1_1
#print axioms PreMssn.WordRecovery.digitCode
#print axioms PreMssn.WordRecovery.digitCode.eq_1
#print axioms PreMssn.WordRecovery.digitValue
#print axioms PreMssn.WordRecovery.embed
#print axioms PreMssn.WordRecovery.embed.eq_1
#print axioms PreMssn.WordRecovery.embed_injective
#print axioms PreMssn.WordRecovery.encodeDecimal
#print axioms PreMssn.WordRecovery.encodeDecimal.eq_1
#print axioms PreMssn.WordRecovery.eraseWord
#print axioms PreMssn.WordRecovery.eraseWord.eq_1
#print axioms PreMssn.WordRecovery.erasure_homomorphism
#print axioms PreMssn.WordRecovery.erasure_loses_new
#print axioms PreMssn.WordRecovery.erasure_recovers_old
#print axioms PreMssn.WordRecovery.image_recovery_iff_injective
#print axioms PreMssn.WordRecovery.includeLanguage
#print axioms PreMssn.WordRecovery.intoImage
#print axioms PreMssn.WordRecovery.intoImage._proof_1
#print axioms PreMssn.WordRecovery.language_retraction
#print axioms PreMssn.WordRecovery.map_injective
#print axioms PreMssn.WordRecovery.recoverWord
#print axioms PreMssn.WordRecovery.recoverWord._f
#print axioms PreMssn.WordRecovery.recoverWord._sunfold
#print axioms PreMssn.WordRecovery.recoverWord._unsafe_rec
#print axioms PreMssn.WordRecovery.recoverWord.eq_1
#print axioms PreMssn.WordRecovery.recoverWord.eq_2
#print axioms PreMssn.WordRecovery.recoverWord.eq_def
#print axioms PreMssn.WordRecovery.recoverWord.match_1
#print axioms PreMssn.WordRecovery.recoverWord.match_3
#print axioms PreMssn.WordRecovery.recover_old_word
#print axioms PreMssn.WordRecovery.recover_word_refuses_iff
#print axioms PreMssn.WordRecovery.recover_word_sound
#print axioms PreMssn.WordRecovery.renaming_inverse_iff_bijective
#print axioms PreMssn.WordRecovery.renaming_word_roundtrip
#print axioms PreMssn.WordRecovery.restrictLanguage
#print axioms PreMssn.WordRecovery.reversal_preserves_edge_multiset
#print axioms PreMssn.WordRecovery.reverseEdge
#print axioms PreMssn.WordRecovery.reverseTrace
#print axioms PreMssn.WordRecovery.reverseTrace.eq_1
#print axioms PreMssn.WordRecovery.reverse_edge_preserves_direction
#print axioms PreMssn.WordRecovery.reversed_edge_list
#print axioms PreMssn.alphabet_filter_retraction
#print axioms PreMssn.binaryCode
#print axioms PreMssn.binaryCode._f
#print axioms PreMssn.binaryCode._sunfold
#print axioms PreMssn.binaryCode._unsafe_rec
#print axioms PreMssn.binaryCode.match_1
#print axioms PreMssn.bridge_boundary_nonzero
#print axioms PreMssn.chain_map_cycles
#print axioms PreMssn.chain_retraction_cannot_kill
#print axioms PreMssn.chain_retraction_reflects_boundaries
#print axioms PreMssn.chain_retraction_reflects_homology
#print axioms PreMssn.chsh
#print axioms PreMssn.code_aa_b_collision
#print axioms PreMssn.code_ab_ba_collision
#print axioms PreMssn.code_not_injective
#print axioms PreMssn.collapsed_observation_barrier
#print axioms PreMssn.demand_accounting
#print axioms PreMssn.demand_accounting._proof_1_1
#print axioms PreMssn.demand_register_nodup
#print axioms PreMssn.deterministic_sign_product
#print axioms PreMssn.empty_observations
#print axioms PreMssn.filter_partition
#print axioms PreMssn.filter_partition._proof_1_1
#print axioms PreMssn.filter_partition._proof_1_2
#print axioms PreMssn.finite_injection_card_le
#print axioms PreMssn.finite_word_iso_card_eq
#print axioms PreMssn.finite_word_iso_card_eq._proof_1_1
#print axioms PreMssn.history_factor_unique
#print axioms PreMssn.history_report_criterion
#print axioms PreMssn.irreflexive_endpoints
#print axioms PreMssn.missed_chsh_orientation
#print axioms PreMssn.old_image_injective
#print axioms PreMssn.refineReport
#print axioms PreMssn.refine_preserves
#print axioms PreMssn.refine_separates
#print axioms PreMssn.triangleBoundary
#print axioms PreMssn.triangleBoundary.eq_1
#print axioms PreMssn.triangle_cycle
#print axioms PreMssn.triangle_cycle_nonzero
#print axioms PreMssn.triangle_face_square_zero
#print axioms PreMssn.triangle_not_two_colored
#print axioms PreMssn.unequal_finite_alphabets_not_iso
#print axioms PreMssn.unitAtom
#print axioms PreMssn.word_atom_iff_singleton
#print axioms PreMssn.word_iso_alphabet_bijection
#print axioms PreMssn.word_iso_preserves_atoms
#print axioms SnCarrier.BasePresentation
#print axioms SnCarrier.BasePresentation._sizeOf_1
#print axioms SnCarrier.BasePresentation._sizeOf_inst
#print axioms SnCarrier.BasePresentation.casesOn
#print axioms SnCarrier.BasePresentation.ctorElim
#print axioms SnCarrier.BasePresentation.ctorElimType
#print axioms SnCarrier.BasePresentation.ctorIdx
#print axioms SnCarrier.BasePresentation.ground
#print axioms SnCarrier.BasePresentation.ground.elim
#print axioms SnCarrier.BasePresentation.ground.inj
#print axioms SnCarrier.BasePresentation.ground.injEq
#print axioms SnCarrier.BasePresentation.ground.noConfusion
#print axioms SnCarrier.BasePresentation.ground.sizeOf_spec
#print axioms SnCarrier.BasePresentation.noConfusion
#print axioms SnCarrier.BasePresentation.noConfusionType
#print axioms SnCarrier.BasePresentation.rec
#print axioms SnCarrier.BasePresentation.recOn
#print axioms SnCarrier.BasePresentation.relation
#print axioms SnCarrier.BasePresentation.relation.elim
#print axioms SnCarrier.BasePresentation.relation.inj
#print axioms SnCarrier.BasePresentation.relation.injEq
#print axioms SnCarrier.BasePresentation.relation.noConfusion
#print axioms SnCarrier.BasePresentation.relation.sizeOf_spec
#print axioms SnCarrier.BasePresentation.supplied
#print axioms SnCarrier.BasePresentation.supplied.elim
#print axioms SnCarrier.BasePresentation.supplied.inj
#print axioms SnCarrier.BasePresentation.supplied.injEq
#print axioms SnCarrier.BasePresentation.supplied.noConfusion
#print axioms SnCarrier.BasePresentation.supplied.sizeOf_spec
#print axioms SnCarrier.BasePresentation.toPresentation
#print axioms SnCarrier.BasePresentation.toPresentation.eq_1
#print axioms SnCarrier.BasePresentation.toPresentation.eq_2
#print axioms SnCarrier.BasePresentation.toPresentation.eq_3
#print axioms SnCarrier.Carrier
#print axioms SnCarrier.RetractOutcome
#print axioms SnCarrier.RetractOutcome._sizeOf_1
#print axioms SnCarrier.RetractOutcome._sizeOf_inst
#print axioms SnCarrier.RetractOutcome.accepted
#print axioms SnCarrier.RetractOutcome.accepted.elim
#print axioms SnCarrier.RetractOutcome.accepted.inj
#print axioms SnCarrier.RetractOutcome.accepted.injEq
#print axioms SnCarrier.RetractOutcome.accepted.noConfusion
#print axioms SnCarrier.RetractOutcome.accepted.sizeOf_spec
#print axioms SnCarrier.RetractOutcome.casesOn
#print axioms SnCarrier.RetractOutcome.ctorElim
#print axioms SnCarrier.RetractOutcome.ctorElimType
#print axioms SnCarrier.RetractOutcome.ctorIdx
#print axioms SnCarrier.RetractOutcome.noConfusion
#print axioms SnCarrier.RetractOutcome.noConfusionType
#print axioms SnCarrier.RetractOutcome.nonDescent
#print axioms SnCarrier.RetractOutcome.nonDescent.elim
#print axioms SnCarrier.RetractOutcome.nonDescent.sizeOf_spec
#print axioms SnCarrier.RetractOutcome.rec
#print axioms SnCarrier.RetractOutcome.recOn
#print axioms SnCarrier.activeObstructions
#print axioms SnCarrier.carrierCard
#print axioms SnCarrier.carrierCard.match_1
#print axioms SnCarrier.cumulativeHistory
#print axioms SnCarrier.instDecidableEqBasePresentation
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_1
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_10
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_11
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_12
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_2
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_3
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_4
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_5
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_6
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_7
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_8
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq._proof_9
#print axioms SnCarrier.instDecidableEqBasePresentation.decEq.match_1
#print axioms SnCarrier.instDecidableEqRetractOutcome
#print axioms SnCarrier.instDecidableEqRetractOutcome.decEq
#print axioms SnCarrier.instDecidableEqRetractOutcome.decEq._proof_1
#print axioms SnCarrier.instDecidableEqRetractOutcome.decEq._proof_2
#print axioms SnCarrier.instDecidableEqRetractOutcome.decEq._proof_3
#print axioms SnCarrier.instDecidableEqRetractOutcome.decEq._proof_4
#print axioms SnCarrier.instDecidableEqRetractOutcome.decEq.match_1
#print axioms SnCarrier.instReprBasePresentation
#print axioms SnCarrier.instReprBasePresentation.repr
#print axioms SnCarrier.instReprBasePresentation.repr.match_1
#print axioms SnCarrier.instReprRetractOutcome
#print axioms SnCarrier.instReprRetractOutcome.repr
#print axioms SnCarrier.instReprRetractOutcome.repr.match_1
#print axioms SnCarrier.retractionDownMap
#print axioms SnCarrier.retractionDownMap._sparseCasesOn_1
#print axioms SnCarrier.retractionDownMap._sparseCasesOn_4
#print axioms SnCarrier.retractionDownMap._sparseCasesOn_4.else_eq
#print axioms SnCarrier.retractionDownMap.eq_1
#print axioms SnCarrier.retractionDownMap.eq_2
#print axioms SnCarrier.retractionDownMap.match_1
#print axioms SnCarrier.retractionDownMap.match_4
#print axioms SnCarrier.sectionLift
#print axioms SnCarrier.sectionLift.eq_1
#print axioms SnCarrier.sectionLift.eq_2
#print axioms SnCarrier.sectionLift.eq_3
#print axioms SnCarrier.sectionLift.eq_4
#print axioms SnCarrier.sectionLift.eq_5
#print axioms SnCarrier.sectionLift.match_1
#print axioms SnPresentation.DirectedCut
#print axioms SnPresentation.DirectedCut._sizeOf_1
#print axioms SnPresentation.DirectedCut._sizeOf_inst
#print axioms SnPresentation.DirectedCut.casesOn
#print axioms SnPresentation.DirectedCut.ctorIdx
#print axioms SnPresentation.DirectedCut.mk
#print axioms SnPresentation.DirectedCut.mk._flat_ctor
#print axioms SnPresentation.DirectedCut.mk.inj
#print axioms SnPresentation.DirectedCut.mk.injEq
#print axioms SnPresentation.DirectedCut.mk.noConfusion
#print axioms SnPresentation.DirectedCut.mk.sizeOf_spec
#print axioms SnPresentation.DirectedCut.noConfusion
#print axioms SnPresentation.DirectedCut.noConfusionType
#print axioms SnPresentation.DirectedCut.rec
#print axioms SnPresentation.DirectedCut.recOn
#print axioms SnPresentation.DirectedCut.src
#print axioms SnPresentation.DirectedCut.tgt
#print axioms SnPresentation.DirectedCut.toWire
#print axioms SnPresentation.Glyph
#print axioms SnPresentation.Glyph._sizeOf_1
#print axioms SnPresentation.Glyph._sizeOf_inst
#print axioms SnPresentation.Glyph.casesOn
#print axioms SnPresentation.Glyph.ctorElim
#print axioms SnPresentation.Glyph.ctorElimType
#print axioms SnPresentation.Glyph.ctorIdx
#print axioms SnPresentation.Glyph.digit
#print axioms SnPresentation.Glyph.digit.elim
#print axioms SnPresentation.Glyph.digit.inj
#print axioms SnPresentation.Glyph.digit.injEq
#print axioms SnPresentation.Glyph.digit.noConfusion
#print axioms SnPresentation.Glyph.digit.sizeOf_spec
#print axioms SnPresentation.Glyph.latin
#print axioms SnPresentation.Glyph.latin.elim
#print axioms SnPresentation.Glyph.latin.inj
#print axioms SnPresentation.Glyph.latin.injEq
#print axioms SnPresentation.Glyph.latin.noConfusion
#print axioms SnPresentation.Glyph.latin.sizeOf_spec
#print axioms SnPresentation.Glyph.noConfusion
#print axioms SnPresentation.Glyph.noConfusionType
#print axioms SnPresentation.Glyph.rec
#print axioms SnPresentation.Glyph.recOn
#print axioms SnPresentation.Glyph.toString
#print axioms SnPresentation.GroundToken
#print axioms SnPresentation.GroundToken._sizeOf_1
#print axioms SnPresentation.GroundToken._sizeOf_inst
#print axioms SnPresentation.GroundToken.casesOn
#print axioms SnPresentation.GroundToken.ctorIdx
#print axioms SnPresentation.GroundToken.mk
#print axioms SnPresentation.GroundToken.mk._flat_ctor
#print axioms SnPresentation.GroundToken.mk.inj
#print axioms SnPresentation.GroundToken.mk.injEq
#print axioms SnPresentation.GroundToken.mk.noConfusion
#print axioms SnPresentation.GroundToken.mk.sizeOf_spec
#print axioms SnPresentation.GroundToken.noConfusion
#print axioms SnPresentation.GroundToken.noConfusionType
#print axioms SnPresentation.GroundToken.raw
#print axioms SnPresentation.GroundToken.raw._default
#print axioms SnPresentation.GroundToken.rec
#print axioms SnPresentation.GroundToken.recOn
#print axioms SnPresentation.GroundToken.toWire
#print axioms SnPresentation.InnerBody
#print axioms SnPresentation.InnerBody._sizeOf_1
#print axioms SnPresentation.InnerBody._sizeOf_inst
#print axioms SnPresentation.InnerBody.arrow
#print axioms SnPresentation.InnerBody.arrow.elim
#print axioms SnPresentation.InnerBody.arrow.inj
#print axioms SnPresentation.InnerBody.arrow.injEq
#print axioms SnPresentation.InnerBody.arrow.noConfusion
#print axioms SnPresentation.InnerBody.arrow.sizeOf_spec
#print axioms SnPresentation.InnerBody.casesOn
#print axioms SnPresentation.InnerBody.ctorElim
#print axioms SnPresentation.InnerBody.ctorElimType
#print axioms SnPresentation.InnerBody.ctorIdx
#print axioms SnPresentation.InnerBody.glyphs
#print axioms SnPresentation.InnerBody.glyphs.elim
#print axioms SnPresentation.InnerBody.glyphs.inj
#print axioms SnPresentation.InnerBody.glyphs.injEq
#print axioms SnPresentation.InnerBody.glyphs.noConfusion
#print axioms SnPresentation.InnerBody.glyphs.sizeOf_spec
#print axioms SnPresentation.InnerBody.noConfusion
#print axioms SnPresentation.InnerBody.noConfusionType
#print axioms SnPresentation.InnerBody.pair
#print axioms SnPresentation.InnerBody.pair.elim
#print axioms SnPresentation.InnerBody.pair.inj
#print axioms SnPresentation.InnerBody.pair.injEq
#print axioms SnPresentation.InnerBody.pair.noConfusion
#print axioms SnPresentation.InnerBody.pair.sizeOf_spec
#print axioms SnPresentation.InnerBody.rec
#print axioms SnPresentation.InnerBody.recOn
#print axioms SnPresentation.InnerBody.toWire
#print axioms SnPresentation.NonDescent
#print axioms SnPresentation.NonDescent._sizeOf_1
#print axioms SnPresentation.NonDescent._sizeOf_inst
#print axioms SnPresentation.NonDescent.casesOn
#print axioms SnPresentation.NonDescent.ctorIdx
#print axioms SnPresentation.NonDescent.mk
#print axioms SnPresentation.NonDescent.mk._flat_ctor
#print axioms SnPresentation.NonDescent.mk.inj
#print axioms SnPresentation.NonDescent.mk.injEq
#print axioms SnPresentation.NonDescent.mk.noConfusion
#print axioms SnPresentation.NonDescent.mk.sizeOf_spec
#print axioms SnPresentation.NonDescent.noConfusion
#print axioms SnPresentation.NonDescent.noConfusionType
#print axioms SnPresentation.NonDescent.raw
#print axioms SnPresentation.NonDescent.raw._default
#print axioms SnPresentation.NonDescent.rec
#print axioms SnPresentation.NonDescent.recOn
#print axioms SnPresentation.NonDescent.toWire
#print axioms SnPresentation.RelationToken
#print axioms SnPresentation.RelationToken._sizeOf_1
#print axioms SnPresentation.RelationToken._sizeOf_inst
#print axioms SnPresentation.RelationToken.casesOn
#print axioms SnPresentation.RelationToken.ctorElim
#print axioms SnPresentation.RelationToken.ctorElimType
#print axioms SnPresentation.RelationToken.ctorIdx
#print axioms SnPresentation.RelationToken.cut
#print axioms SnPresentation.RelationToken.cut.elim
#print axioms SnPresentation.RelationToken.cut.inj
#print axioms SnPresentation.RelationToken.cut.injEq
#print axioms SnPresentation.RelationToken.cut.noConfusion
#print axioms SnPresentation.RelationToken.cut.sizeOf_spec
#print axioms SnPresentation.RelationToken.noConfusion
#print axioms SnPresentation.RelationToken.noConfusionType
#print axioms SnPresentation.RelationToken.pair
#print axioms SnPresentation.RelationToken.pair.elim
#print axioms SnPresentation.RelationToken.pair.inj
#print axioms SnPresentation.RelationToken.pair.injEq
#print axioms SnPresentation.RelationToken.pair.noConfusion
#print axioms SnPresentation.RelationToken.pair.sizeOf_spec
#print axioms SnPresentation.RelationToken.rec
#print axioms SnPresentation.RelationToken.recOn
#print axioms SnPresentation.RelationToken.simplex
#print axioms SnPresentation.RelationToken.simplex.elim
#print axioms SnPresentation.RelationToken.simplex.inj
#print axioms SnPresentation.RelationToken.simplex.injEq
#print axioms SnPresentation.RelationToken.simplex.noConfusion
#print axioms SnPresentation.RelationToken.simplex.sizeOf_spec
#print axioms SnPresentation.RelationToken.toWire
#print axioms SnPresentation.RetainedPair
#print axioms SnPresentation.RetainedPair._sizeOf_1
#print axioms SnPresentation.RetainedPair._sizeOf_inst
#print axioms SnPresentation.RetainedPair.casesOn
#print axioms SnPresentation.RetainedPair.ctorIdx
#print axioms SnPresentation.RetainedPair.first
#print axioms SnPresentation.RetainedPair.mk
#print axioms SnPresentation.RetainedPair.mk._flat_ctor
#print axioms SnPresentation.RetainedPair.mk.inj
#print axioms SnPresentation.RetainedPair.mk.injEq
#print axioms SnPresentation.RetainedPair.mk.noConfusion
#print axioms SnPresentation.RetainedPair.mk.sizeOf_spec
#print axioms SnPresentation.RetainedPair.noConfusion
#print axioms SnPresentation.RetainedPair.noConfusionType
#print axioms SnPresentation.RetainedPair.rec
#print axioms SnPresentation.RetainedPair.recOn
#print axioms SnPresentation.RetainedPair.second
#print axioms SnPresentation.RetainedPair.toWire
#print axioms SnPresentation.RetractionMap
#print axioms SnPresentation.RetractionMap._sizeOf_1
#print axioms SnPresentation.RetractionMap._sizeOf_inst
#print axioms SnPresentation.RetractionMap.body
#print axioms SnPresentation.RetractionMap.casesOn
#print axioms SnPresentation.RetractionMap.ctorIdx
#print axioms SnPresentation.RetractionMap.mk
#print axioms SnPresentation.RetractionMap.mk._flat_ctor
#print axioms SnPresentation.RetractionMap.mk.inj
#print axioms SnPresentation.RetractionMap.mk.injEq
#print axioms SnPresentation.RetractionMap.mk.noConfusion
#print axioms SnPresentation.RetractionMap.mk.sizeOf_spec
#print axioms SnPresentation.RetractionMap.noConfusion
#print axioms SnPresentation.RetractionMap.noConfusionType
#print axioms SnPresentation.RetractionMap.rec
#print axioms SnPresentation.RetractionMap.recOn
#print axioms SnPresentation.RetractionMap.stage
#print axioms SnPresentation.RetractionMap.toWire
#print axioms SnPresentation.SectionLift
#print axioms SnPresentation.SectionLift._sizeOf_1
#print axioms SnPresentation.SectionLift._sizeOf_inst
#print axioms SnPresentation.SectionLift.body
#print axioms SnPresentation.SectionLift.casesOn
#print axioms SnPresentation.SectionLift.ctorIdx
#print axioms SnPresentation.SectionLift.mk
#print axioms SnPresentation.SectionLift.mk._flat_ctor
#print axioms SnPresentation.SectionLift.mk.inj
#print axioms SnPresentation.SectionLift.mk.injEq
#print axioms SnPresentation.SectionLift.mk.noConfusion
#print axioms SnPresentation.SectionLift.mk.sizeOf_spec
#print axioms SnPresentation.SectionLift.noConfusion
#print axioms SnPresentation.SectionLift.noConfusionType
#print axioms SnPresentation.SectionLift.rec
#print axioms SnPresentation.SectionLift.recOn
#print axioms SnPresentation.SectionLift.stage
#print axioms SnPresentation.SectionLift.toWire
#print axioms SnPresentation.SimplexCut
#print axioms SnPresentation.SimplexCut._sizeOf_1
#print axioms SnPresentation.SimplexCut._sizeOf_inst
#print axioms SnPresentation.SimplexCut.casesOn
#print axioms SnPresentation.SimplexCut.ctorIdx
#print axioms SnPresentation.SimplexCut.mk
#print axioms SnPresentation.SimplexCut.mk._flat_ctor
#print axioms SnPresentation.SimplexCut.mk.inj
#print axioms SnPresentation.SimplexCut.mk.injEq
#print axioms SnPresentation.SimplexCut.mk.noConfusion
#print axioms SnPresentation.SimplexCut.mk.sizeOf_spec
#print axioms SnPresentation.SimplexCut.noConfusion
#print axioms SnPresentation.SimplexCut.noConfusionType
#print axioms SnPresentation.SimplexCut.rec
#print axioms SnPresentation.SimplexCut.recOn
#print axioms SnPresentation.SimplexCut.toWire
#print axioms SnPresentation.SimplexCut.v0
#print axioms SnPresentation.SimplexCut.v1
#print axioms SnPresentation.SnPresentation
#print axioms SnPresentation.SnPresentation._sizeOf_1
#print axioms SnPresentation.SnPresentation._sizeOf_inst
#print axioms SnPresentation.SnPresentation.casesOn
#print axioms SnPresentation.SnPresentation.ctorElim
#print axioms SnPresentation.SnPresentation.ctorElimType
#print axioms SnPresentation.SnPresentation.ctorIdx
#print axioms SnPresentation.SnPresentation.ground
#print axioms SnPresentation.SnPresentation.ground.elim
#print axioms SnPresentation.SnPresentation.ground.inj
#print axioms SnPresentation.SnPresentation.ground.injEq
#print axioms SnPresentation.SnPresentation.ground.noConfusion
#print axioms SnPresentation.SnPresentation.ground.sizeOf_spec
#print axioms SnPresentation.SnPresentation.lift
#print axioms SnPresentation.SnPresentation.lift.elim
#print axioms SnPresentation.SnPresentation.lift.inj
#print axioms SnPresentation.SnPresentation.lift.injEq
#print axioms SnPresentation.SnPresentation.lift.noConfusion
#print axioms SnPresentation.SnPresentation.lift.sizeOf_spec
#print axioms SnPresentation.SnPresentation.noConfusion
#print axioms SnPresentation.SnPresentation.noConfusionType
#print axioms SnPresentation.SnPresentation.nonDescent
#print axioms SnPresentation.SnPresentation.nonDescent.elim
#print axioms SnPresentation.SnPresentation.nonDescent.inj
#print axioms SnPresentation.SnPresentation.nonDescent.injEq
#print axioms SnPresentation.SnPresentation.nonDescent.noConfusion
#print axioms SnPresentation.SnPresentation.nonDescent.sizeOf_spec
#print axioms SnPresentation.SnPresentation.rec
#print axioms SnPresentation.SnPresentation.recOn
#print axioms SnPresentation.SnPresentation.relation
#print axioms SnPresentation.SnPresentation.relation.elim
#print axioms SnPresentation.SnPresentation.relation.inj
#print axioms SnPresentation.SnPresentation.relation.injEq
#print axioms SnPresentation.SnPresentation.relation.noConfusion
#print axioms SnPresentation.SnPresentation.relation.sizeOf_spec
#print axioms SnPresentation.SnPresentation.retraction
#print axioms SnPresentation.SnPresentation.retraction.elim
#print axioms SnPresentation.SnPresentation.retraction.inj
#print axioms SnPresentation.SnPresentation.retraction.injEq
#print axioms SnPresentation.SnPresentation.retraction.noConfusion
#print axioms SnPresentation.SnPresentation.retraction.sizeOf_spec
#print axioms SnPresentation.SnPresentation.supplied
#print axioms SnPresentation.SnPresentation.supplied.elim
#print axioms SnPresentation.SnPresentation.supplied.inj
#print axioms SnPresentation.SnPresentation.supplied.injEq
#print axioms SnPresentation.SnPresentation.supplied.noConfusion
#print axioms SnPresentation.SnPresentation.supplied.sizeOf_spec
#print axioms SnPresentation.SnPresentation.toWire
#print axioms SnPresentation.SuppliedToken
#print axioms SnPresentation.SuppliedToken._sizeOf_1
#print axioms SnPresentation.SuppliedToken._sizeOf_inst
#print axioms SnPresentation.SuppliedToken.casesOn
#print axioms SnPresentation.SuppliedToken.ctorIdx
#print axioms SnPresentation.SuppliedToken.mark
#print axioms SnPresentation.SuppliedToken.mk
#print axioms SnPresentation.SuppliedToken.mk._flat_ctor
#print axioms SnPresentation.SuppliedToken.mk.inj
#print axioms SnPresentation.SuppliedToken.mk.injEq
#print axioms SnPresentation.SuppliedToken.mk.noConfusion
#print axioms SnPresentation.SuppliedToken.mk.sizeOf_spec
#print axioms SnPresentation.SuppliedToken.noConfusion
#print axioms SnPresentation.SuppliedToken.noConfusionType
#print axioms SnPresentation.SuppliedToken.rec
#print axioms SnPresentation.SuppliedToken.recOn
#print axioms SnPresentation.SuppliedToken.toWire
#print axioms SnPresentation.instDecidableEqDirectedCut
#print axioms SnPresentation.instDecidableEqDirectedCut.decEq
#print axioms SnPresentation.instDecidableEqDirectedCut.decEq._proof_1
#print axioms SnPresentation.instDecidableEqDirectedCut.decEq._proof_2
#print axioms SnPresentation.instDecidableEqDirectedCut.decEq._proof_3
#print axioms SnPresentation.instDecidableEqDirectedCut.decEq.match_1
#print axioms SnPresentation.instDecidableEqGlyph
#print axioms SnPresentation.instDecidableEqGlyph.decEq
#print axioms SnPresentation.instDecidableEqGlyph.decEq._proof_1
#print axioms SnPresentation.instDecidableEqGlyph.decEq._proof_2
#print axioms SnPresentation.instDecidableEqGlyph.decEq._proof_3
#print axioms SnPresentation.instDecidableEqGlyph.decEq._proof_4
#print axioms SnPresentation.instDecidableEqGlyph.decEq._proof_5
#print axioms SnPresentation.instDecidableEqGlyph.decEq._proof_6
#print axioms SnPresentation.instDecidableEqGlyph.decEq.match_1
#print axioms SnPresentation.instDecidableEqGroundToken
#print axioms SnPresentation.instDecidableEqGroundToken.decEq
#print axioms SnPresentation.instDecidableEqGroundToken.decEq._proof_1
#print axioms SnPresentation.instDecidableEqGroundToken.decEq._proof_2
#print axioms SnPresentation.instDecidableEqGroundToken.decEq.match_1
#print axioms SnPresentation.instDecidableEqInnerBody
#print axioms SnPresentation.instDecidableEqInnerBody.decEq
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_1
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_10
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_11
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_12
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_13
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_14
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_2
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_3
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_4
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_5
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_6
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_7
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_8
#print axioms SnPresentation.instDecidableEqInnerBody.decEq._proof_9
#print axioms SnPresentation.instDecidableEqInnerBody.decEq.match_1
#print axioms SnPresentation.instDecidableEqNonDescent
#print axioms SnPresentation.instDecidableEqNonDescent.decEq
#print axioms SnPresentation.instDecidableEqNonDescent.decEq._proof_1
#print axioms SnPresentation.instDecidableEqNonDescent.decEq._proof_2
#print axioms SnPresentation.instDecidableEqNonDescent.decEq.match_1
#print axioms SnPresentation.instDecidableEqRelationToken
#print axioms SnPresentation.instDecidableEqRelationToken.decEq
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_1
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_10
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_11
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_12
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_2
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_3
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_4
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_5
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_6
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_7
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_8
#print axioms SnPresentation.instDecidableEqRelationToken.decEq._proof_9
#print axioms SnPresentation.instDecidableEqRelationToken.decEq.match_1
#print axioms SnPresentation.instDecidableEqRetainedPair
#print axioms SnPresentation.instDecidableEqRetainedPair.decEq
#print axioms SnPresentation.instDecidableEqRetainedPair.decEq._proof_1
#print axioms SnPresentation.instDecidableEqRetainedPair.decEq._proof_2
#print axioms SnPresentation.instDecidableEqRetainedPair.decEq._proof_3
#print axioms SnPresentation.instDecidableEqRetainedPair.decEq.match_1
#print axioms SnPresentation.instDecidableEqRetractionMap
#print axioms SnPresentation.instDecidableEqRetractionMap.decEq
#print axioms SnPresentation.instDecidableEqRetractionMap.decEq._proof_1
#print axioms SnPresentation.instDecidableEqRetractionMap.decEq._proof_2
#print axioms SnPresentation.instDecidableEqRetractionMap.decEq._proof_3
#print axioms SnPresentation.instDecidableEqRetractionMap.decEq.match_1
#print axioms SnPresentation.instDecidableEqSectionLift
#print axioms SnPresentation.instDecidableEqSectionLift.decEq
#print axioms SnPresentation.instDecidableEqSectionLift.decEq._proof_1
#print axioms SnPresentation.instDecidableEqSectionLift.decEq._proof_2
#print axioms SnPresentation.instDecidableEqSectionLift.decEq._proof_3
#print axioms SnPresentation.instDecidableEqSectionLift.decEq.match_1
#print axioms SnPresentation.instDecidableEqSimplexCut
#print axioms SnPresentation.instDecidableEqSimplexCut.decEq
#print axioms SnPresentation.instDecidableEqSimplexCut.decEq._proof_1
#print axioms SnPresentation.instDecidableEqSimplexCut.decEq._proof_2
#print axioms SnPresentation.instDecidableEqSimplexCut.decEq._proof_3
#print axioms SnPresentation.instDecidableEqSimplexCut.decEq.match_1
#print axioms SnPresentation.instDecidableEqSnPresentation
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_1
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_10
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_11
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_12
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_13
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_14
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_15
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_16
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_17
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_18
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_19
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_2
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_20
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_21
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_22
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_23
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_24
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_25
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_26
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_27
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_28
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_29
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_3
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_30
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_31
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_32
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_33
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_34
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_35
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_36
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_37
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_38
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_39
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_4
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_40
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_41
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_42
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_5
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_6
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_7
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_8
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq._proof_9
#print axioms SnPresentation.instDecidableEqSnPresentation.decEq.match_1
#print axioms SnPresentation.instDecidableEqSuppliedToken
#print axioms SnPresentation.instDecidableEqSuppliedToken.decEq
#print axioms SnPresentation.instDecidableEqSuppliedToken.decEq._proof_1
#print axioms SnPresentation.instDecidableEqSuppliedToken.decEq._proof_2
#print axioms SnPresentation.instDecidableEqSuppliedToken.decEq.match_1
#print axioms SnPresentation.instReprDirectedCut
#print axioms SnPresentation.instReprDirectedCut.repr
#print axioms SnPresentation.instReprGlyph
#print axioms SnPresentation.instReprGlyph.repr
#print axioms SnPresentation.instReprGlyph.repr.match_1
#print axioms SnPresentation.instReprGroundToken
#print axioms SnPresentation.instReprGroundToken.repr
#print axioms SnPresentation.instReprInnerBody
#print axioms SnPresentation.instReprInnerBody.repr
#print axioms SnPresentation.instReprInnerBody.repr.match_1
#print axioms SnPresentation.instReprNonDescent
#print axioms SnPresentation.instReprNonDescent.repr
#print axioms SnPresentation.instReprRelationToken
#print axioms SnPresentation.instReprRelationToken.repr
#print axioms SnPresentation.instReprRelationToken.repr.match_1
#print axioms SnPresentation.instReprRetainedPair
#print axioms SnPresentation.instReprRetainedPair.repr
#print axioms SnPresentation.instReprRetractionMap
#print axioms SnPresentation.instReprRetractionMap.repr
#print axioms SnPresentation.instReprSectionLift
#print axioms SnPresentation.instReprSectionLift.repr
#print axioms SnPresentation.instReprSimplexCut
#print axioms SnPresentation.instReprSimplexCut.repr
#print axioms SnPresentation.instReprSnPresentation
#print axioms SnPresentation.instReprSnPresentation.repr
#print axioms SnPresentation.instReprSnPresentation.repr.match_1
#print axioms SnPresentation.instReprSuppliedToken
#print axioms SnPresentation.instReprSuppliedToken.repr
#print axioms SnPresentation.instToStringGlyph
#print axioms SnPresentation.instToStringSnPresentation
#print axioms SnTheorems.descent_refusal_on_mismatched_stage
#print axioms SnTheorems.dual_ledger_independence_at_stage_4
#print axioms SnTheorems.ground_carrier_empty
#print axioms SnTheorems.ground_presentation_vs_carrier
#print axioms SnTheorems.irrefl_witness_distinct
#print axioms SnTheorems.old_image_base
#print axioms SnTheorems.old_image_directed_cut
#print axioms SnTheorems.old_image_ground
#print axioms SnTheorems.old_image_retained_pair
#print axioms SnTheorems.old_image_simplex_cut
#print axioms SnTheorems.old_image_supplied
#print axioms SnTheorems.refusal_token_refused
#print axioms _private.FreeWord.0.PreMssn.FreeWord.push.match_1.eq_1
#print axioms _private.FreeWord.0.PreMssn.FreeWord.push.match_1.eq_2
#print axioms _private.FreeWord.0.PreMssn.FreeWord.push.match_1.splitter
#print axioms _private.IntegerAction.0.npowRec.match_1.eq_1
#print axioms _private.IntegerAction.0.npowRec.match_1.eq_2
#print axioms _private.IntegerAction.0.npowRec.match_1.splitter
#print axioms _private.MssnSyntax.0.List.map_unattach.match_1.eq_1
#print axioms _private.MssnSyntax.0.List.map_unattach.match_1.splitter
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprHeadTerm.repr.match_1._arg_pusher
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprHeadTerm.repr.match_1.eq_1
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprHeadTerm.repr.match_1.eq_2
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprHeadTerm.repr.match_1.splitter
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprNestedTree.repr.match_1._arg_pusher
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprNestedTree.repr.match_1.eq_1
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprNestedTree.repr.match_1.eq_2
#print axioms _private.MssnSyntax.0.MssnPresentation.instReprNestedTree.repr.match_1.splitter
#print axioms _private.SnTheorems.0.SnCarrier.instReprBasePresentation.repr.match_1.eq_1
#print axioms _private.SnTheorems.0.SnCarrier.instReprBasePresentation.repr.match_1.eq_2
#print axioms _private.SnTheorems.0.SnCarrier.instReprBasePresentation.repr.match_1.eq_3
#print axioms _private.SnTheorems.0.SnCarrier.instReprBasePresentation.repr.match_1.splitter
#print axioms _private.SnTheorems.0.SnCarrier.retractionDownMap.match_4.eq_1
#print axioms _private.SnTheorems.0.SnCarrier.retractionDownMap.match_4.eq_2
#print axioms _private.SnTheorems.0.SnCarrier.retractionDownMap.match_4.splitter
#print axioms _private.SnTheorems.0.SnCarrier.retractionDownMap.match_4.splitter._sparseCasesOn_2
#print axioms _private.SnTheorems.0.SnCarrier.sectionLift.match_1.eq_1
#print axioms _private.SnTheorems.0.SnCarrier.sectionLift.match_1.eq_2
#print axioms _private.SnTheorems.0.SnCarrier.sectionLift.match_1.eq_3
#print axioms _private.SnTheorems.0.SnCarrier.sectionLift.match_1.eq_4
#print axioms _private.SnTheorems.0.SnCarrier.sectionLift.match_1.eq_5
#print axioms _private.SnTheorems.0.SnCarrier.sectionLift.match_1.splitter
#print axioms _private.UnionComponents.0.PreMssn.UnionComponents.labels.match_1.eq_1
#print axioms _private.UnionComponents.0.PreMssn.UnionComponents.labels.match_1.eq_2
#print axioms _private.UnionComponents.0.PreMssn.UnionComponents.labels.match_1.splitter
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.decodeDecimal.match_1.eq_1
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.decodeDecimal.match_1.eq_2
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.decodeDecimal.match_1.eq_3
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.decodeDecimal.match_1.splitter
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.recoverWord.match_1.eq_1
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.recoverWord.match_1.eq_2
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.recoverWord.match_1.splitter
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.recoverWord.match_3.eq_1
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.recoverWord.match_3.eq_2
#print axioms _private.WordRecovery.0.PreMssn.WordRecovery.recoverWord.match_3.splitter
#print axioms main
#print axioms nsmulRec.eq_1
#print axioms nsmulRec.eq_2
#print axioms nsmulRec.eq_def

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/ChainHomotopy.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/ChainHomotopy.lean`
- sha256: `e4c8041f398dc7e8813b786d861e7a8378e264d551ad8438fa65d4855014de20`
- words: 476

```lean
import Cochain

/-! Chain homotopies induce equal homology homomorphisms. Consequently a chain
map split up to homotopy is still injective on homology. These results concern
the same actual kernel/image quotients as the strict retraction theorem. -/
namespace PreMssn.ChainHomotopy
open Homology
open Lean.Grind AddCommMonoid AddCommGroup
universe u

def identity (C : Complex.{u}) : Morphism C C where
  upper := AddHom.identity _
  middle := AddHom.identity _
  lower := AddHom.identity _
  boundary_commutes _ := rfl
  differential_commutes _ := rfl

def compose {C D E : Complex.{u}} (g : Morphism D E) (f : Morphism C D) : Morphism C E where
  upper := g.upper.comp f.upper
  middle := g.middle.comp f.middle
  lower := g.lower.comp f.lower
  boundary_commutes a := by
    change g.middle (f.middle (C.boundary a)) = E.boundary (g.upper (f.upper a))
    rw [f.boundary_commutes, g.boundary_commutes]
  differential_commutes a := by
    change g.lower (f.lower (C.differential a)) = E.differential (g.middle (f.middle a))
    rw [f.differential_commutes, g.differential_commutes]

theorem homology_identity (C : Complex.{u}) (q : Homology C) : homologyMap (identity C) q = q := by
  induction q using Quotient.inductionOn with
  | _ z => rfl

theorem homology_compose {C D E : Complex.{u}} (g : Morphism D E) (f : Morphism C D)
    (q : Homology C) : homologyMap (compose g f) q = homologyMap g (homologyMap f q) := by
  induction q using Quotient.inductionOn with
  | _ z => rfl

structure Homotopy {C D : Complex.{u}} (f g : Morphism C D) where
  raiseMiddle : AddHom C.middle D.upper
  raiseLower : AddHom C.lower D.middle
  equation : ∀ a, f.middle a =
    g.middle a + D.boundary (raiseMiddle a) + raiseLower (C.differential a)

/-- The boundary term is exactly a witness for equality in quotient homology. -/
theorem homotopy_induces_equal_maps {C D : Complex.{u}} {f g : Morphism C D}
    (h : Homotopy f g) (q : Homology C) : homologyMap f q = homologyMap g q := by
  induction q using Quotient.inductionOn with
  | _ z =>
    apply Quotient.sound
    refine ⟨h.raiseMiddle z.val, ?_⟩
    apply Subtype.ext
    change f.middle z.val = g.middle z.val + D.boundary (h.raiseMiddle z.val)
    have hz := h.equation z.val
    rw [z.property, h.raiseLower.map_zero, add_zero] at hz
    exact hz

theorem homotopy_retraction {C D : Complex.{u}} (i : Morphism C D) (r : Morphism D C)
    (h : Homotopy (compose r i) (identity C)) (q : Homology C) :
    homologyMap r (homologyMap i q) = q := by
  rw [← homology_compose, homotopy_induces_equal_maps h, homology_identity]

theorem homotopy_retraction_injective {C D : Complex.{u}}
    (i : Morphism C D) (r : Morphism D C)
    (h : Homotopy (compose r i) (identity C)) (x y : Homology C)
    (same : homologyMap i x = homologyMap i y) : x=y := by
  have back := congrArg (homologyMap r) same
  simpa only [homotopy_retraction i r h] using back

theorem triangle_has_no_homotopy_retraction :
    ¬∃ r : Morphism TriangleHomology.filledComplex TriangleHomology.unfilledComplex,
      Nonempty (Homotopy (compose r TriangleHomology.attachment)
        (identity TriangleHomology.unfilledComplex)) := by
  rintro ⟨r,⟨h⟩⟩
  apply TriangleHomology.unfilled_generator_nonzero
  apply homotopy_retraction_injective TriangleHomology.attachment r h
  rw [TriangleHomology.attachment_kills_h1, (homologyMap TriangleHomology.attachment).map_zero]

end PreMssn.ChainHomotopy

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Cochain.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Cochain.lean`
- sha256: `6b18ea730355ca987bae296c05568383f7bdff2bcd7decb29d2b11657bc6f99a`
- words: 1114

```lean
import TriangleHomology

/-! The dual cochain construction. Cochains are actual additive homomorphisms
into an arbitrary abelian coefficient group. Coboundary is precomposition with
the chain differential, and the square-zero equation is proved pointwise. -/
namespace PreMssn.Cochain
open Lean.Grind
open AddCommMonoid AddCommGroup
open Homology
universe u v

theorem hom_ext {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    {f g : AddHom A B} (h : ∀ a, f a = g a) : f = g := by
  cases f with
  | mk ff fz fa =>
    cases g with
    | mk gf gz ga =>
      have hf : ff = gf := funext h
      cases hf
      rfl

def homAdd {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f g : AddHom A B) : AddHom A B where
  toFun a := f a + g a
  map_zero := by rw [f.map_zero, g.map_zero, zero_add]
  map_add a b := by
    rw [f.map_add, g.map_add, add_assoc, add_left_comm (f b) (g a), ← add_assoc]

def homNeg {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom A B) : AddHom A B where
  toFun a := -f a
  map_zero := by rw [f.map_zero, neg_zero]
  map_add a b := by rw [f.map_add, neg_add]

instance homGroup {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] :
    AddCommGroup (AddHom A B) where
  zero := AddHom.zero A B
  add := homAdd
  neg := homNeg
  sub f g := homAdd f (homNeg g)
  add_zero f := hom_ext (fun a => add_zero (f a))
  add_comm f g := hom_ext (fun a => add_comm (f a) (g a))
  add_assoc f g h := hom_ext (fun a => add_assoc (f a) (g a) (h a))
  neg_add_cancel f := hom_ext (fun a => neg_add_cancel (f a))
  sub_eq_add_neg _ _ := rfl

/-- Precomposition reverses the arrow, and is additive in the cochain. -/
def precompose {A : Type u} {B : Type u} {R : Type v}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup R] (d : AddHom A B) :
    AddHom (AddHom B R) (AddHom A R) where
  toFun φ := φ.comp d
  map_zero := hom_ext (fun _ => rfl)
  map_add _ _ := hom_ext (fun _ => rfl)

def dual (C : Complex.{u}) (R : Type v) [AddCommGroup R] : Complex where
  upper := AddHom C.lower R
  middle := AddHom C.middle R
  lower := AddHom C.upper R
  boundary := precompose C.differential
  differential := precompose C.boundary
  square_zero φ := hom_ext (fun b => by
    change φ (C.differential (C.boundary b)) = 0
    rw [C.square_zero, φ.map_zero])

theorem dual_differential (C : Complex.{u}) (R : Type v) [AddCommGroup R] :
    (dual C R).differential = precompose C.boundary := rfl

theorem coboundary_formula (C : Complex.{u}) (R : Type v) [AddCommGroup R]
    (φ : AddHom C.middle R) (b : C.upper) :
    (precompose C.boundary φ).toFun b = φ (C.boundary b) := rfl

theorem coboundary_square_zero (C : Complex.{u}) (R : Type v) [AddCommGroup R]
    (φ : AddHom C.lower R) :
    (dual C R).differential ((dual C R).boundary φ) = 0 := (dual C R).square_zero φ

abbrev IntegralCohomology (C : Complex.{u}) := Homology (dual C Int)

/-- A chain map pulls cochains back, reversing its direction. -/
def dualMorphism {C D : Complex.{u}} (i : Morphism C D) (R : Type v) [AddCommGroup R] :
    Morphism (dual D R) (dual C R) where
  upper := precompose i.lower
  middle := precompose i.middle
  lower := precompose i.upper
  boundary_commutes φ := hom_ext (fun a =>
    congrArg (show AddHom D.lower R from φ).toFun (i.differential_commutes a).symm)
  differential_commutes φ := hom_ext (fun a =>
    congrArg (show AddHom D.middle R from φ).toFun (i.boundary_commutes a).symm)

theorem cohomology_retraction {C D : Complex.{u}} (i : Morphism C D) (r : Morphism D C)
    (fixes : ∀ a, r.middle (i.middle a) = a) (R : Type v) [AddCommGroup R]
    (q : Homology (dual C R)) :
    homologyMap (dualMorphism i R) (homologyMap (dualMorphism r R) q) = q := by
  apply induced_homology_retraction (dualMorphism r R) (dualMorphism i R) _ q
  intro φ
  apply hom_ext
  intro a
  exact congrArg (show AddHom C.middle R from φ).toFun (fixes a)

theorem cohomology_pullback_surjective {C D : Complex.{u}}
    (i : Morphism C D) (r : Morphism D C)
    (fixes : ∀ a, r.middle (i.middle a) = a) (R : Type v) [AddCommGroup R]
    (q : Homology (dual C R)) :
    ∃ p, homologyMap (dualMorphism i R) p = q :=
  ⟨homologyMap (dualMorphism r R) q, cohomology_retraction i r fixes R q⟩

def triangleCochain (p q r : Int) : AddHom TriangleHomology.Chain Int where
  toFun a := p * a.x + q * a.y + r * a.z
  map_zero := by
    change p * 0 + q * 0 + r * 0 = 0
    simp
  map_add a b := by
    change p * (a.x + b.x) + q * (a.y + b.y) + r * (a.z + b.z) =
      (p * a.x + q * a.y + r * a.z) + (p * b.x + q * b.y + r * b.z)
    simp only [Int.mul_add]
    omega

/-- For the attached face, the integral coboundary is the sum of its edge
cochain coordinates. This relates the runtime formula to precomposition. -/
theorem triangle_face_coboundary (p q r k : Int) :
    (precompose TriangleHomology.faceBoundary (triangleCochain p q r)).toFun k =
      (p + q + r) * k := by
  change p * k + q * k + r * k = (p + q + r) * k
  simp only [Int.add_mul]

def triangleCoordinate (p q r : Int) : Int := p + q + r

theorem triangle_coordinate_correct (p q r : Int) :
    triangleCoordinate p q r =
      (precompose TriangleHomology.faceBoundary (triangleCochain p q r)).toFun 1 := by
  rw [triangle_face_coboundary, Int.mul_one]
  rfl

/-- The vertex-potential repair used at the WDP handoff has zero circulation. -/
theorem triangle_potential_coboundary (a b c : Int) :
    precompose TriangleHomology.differential (triangleCochain a b c) =
      triangleCochain (b-a) (c-b) (a-c) := by
  apply hom_ext
  intro z
  change a*(z.z-z.x) + b*(z.x-z.y) + c*(z.y-z.z) =
    (b-a)*z.x + (c-b)*z.y + (a-c)*z.z
  simp only [Int.mul_sub, Int.sub_mul]
  omega

theorem triangle_potential_circulation (a b c : Int) :
    triangleCoordinate (b-a) (c-b) (a-c) = 0 := by
  unfold triangleCoordinate
  omega

theorem triangle_repair_invariant (p q r a b c : Int) :
    triangleCoordinate (p-(b-a)) (q-(c-b)) (r-(a-c)) = triangleCoordinate p q r := by
  unfold triangleCoordinate
  omega

/-- Zero circulation is also sufficient for an integral potential repair. -/
theorem triangle_repair_exact_iff (p q r : Int) :
    (∃ a b c : Int, p=b-a ∧ q=c-b ∧ r=a-c) ↔ triangleCoordinate p q r = 0 := by
  unfold triangleCoordinate
  constructor
  · rintro ⟨a,b,c,hp,hq,hr⟩
    omega
  · intro h
    exact ⟨0,p,p+q,by omega,by omega,by omega⟩

theorem triangle_constant_not_repairable (a b c : Int) :
    ¬ (1-(b-a)=0 ∧ 1-(c-b)=0 ∧ 1-(a-c)=0) := by omega

end PreMssn.Cochain

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/DiscreteCategory.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/DiscreteCategory.lean`
- sha256: `65ff3acab692ce5276b5c595c39d36dd16476a9bbb8faeeabc7eb44dbf47cbf9`
- words: 770

```lean
import Paper

/-! The discrete categories used in the finite alphabet example. Homs are
lifted equality proofs, with actual identity/composition and functor laws.
An equivalence includes natural isomorphisms for both composites. -/
namespace PreMssn.DiscreteCategory
universe u v w

def Hom {A : Type u} (a b : A) := PLift (a = b)

instance {A : Type u} {a b : A} : Subsingleton (Hom a b) :=
  ⟨fun x y => by cases x; cases y; rfl⟩

def identityHom {A : Type u} (a : A) : Hom a a := ⟨rfl⟩
def composeHom {A : Type u} {a b c : A} (g : Hom b c) (f : Hom a b) : Hom a c :=
  ⟨f.down.trans g.down⟩

theorem identity_compose {A : Type u} {a b : A} (f : Hom a b) :
    composeHom (identityHom b) f = f := Subsingleton.elim _ _
theorem compose_identity {A : Type u} {a b : A} (f : Hom a b) :
    composeHom f (identityHom a) = f := Subsingleton.elim _ _
theorem compose_assoc {A : Type u} {a b c d : A}
    (h : Hom c d) (g : Hom b c) (f : Hom a b) :
    composeHom (composeHom h g) f = composeHom h (composeHom g f) :=
  Subsingleton.elim _ _

structure Functor (A : Type u) (B : Type v) where
  obj : A → B

def Functor.map {A : Type u} {B : Type v} (F : Functor A B)
    {a b : A} (f : Hom a b) : Hom (F.obj a) (F.obj b) := ⟨congrArg F.obj f.down⟩

theorem Functor.map_identity {A : Type u} {B : Type v} (F : Functor A B) (a : A) :
    F.map (identityHom a) = identityHom (F.obj a) := Subsingleton.elim _ _
theorem Functor.map_compose {A : Type u} {B : Type v} (F : Functor A B)
    {a b c : A} (g : Hom b c) (f : Hom a b) :
    F.map (composeHom g f) = composeHom (F.map g) (F.map f) := Subsingleton.elim _ _

def Functor.identity (A : Type u) : Functor A A := ⟨fun a => a⟩
def Functor.comp {A : Type u} {B : Type v} {C : Type w}
    (G : Functor B C) (F : Functor A B) : Functor A C := ⟨fun a => G.obj (F.obj a)⟩

structure NaturalIso {A : Type u} {B : Type v} (F G : Functor A B) where
  component : ∀ a, Hom (F.obj a) (G.obj a)
  naturality : ∀ a b (f : Hom a b),
    composeHom (component b) (F.map f) = composeHom (G.map f) (component a)

def NaturalIso.symm {A : Type u} {B : Type v} {F G : Functor A B}
    (e : NaturalIso F G) : NaturalIso G F where
  component a := ⟨(e.component a).down.symm⟩
  naturality _ _ _ := Subsingleton.elim _ _

theorem NaturalIso.component_left_inverse {A : Type u} {B : Type v}
    {F G : Functor A B} (e : NaturalIso F G) (a : A) :
    composeHom (e.symm.component a) (e.component a) = identityHom (F.obj a) :=
  Subsingleton.elim _ _
theorem NaturalIso.component_right_inverse {A : Type u} {B : Type v}
    {F G : Functor A B} (e : NaturalIso F G) (a : A) :
    composeHom (e.component a) (e.symm.component a) = identityHom (G.obj a) :=
  Subsingleton.elim _ _

structure Equivalence (A : Type u) (B : Type v) where
  forward : Functor A B
  backward : Functor B A
  unit : NaturalIso (Functor.identity A) (backward.comp forward)
  counit : NaturalIso (forward.comp backward) (Functor.identity B)

theorem Equivalence.left_inverse {A : Type u} {B : Type v}
    (e : Equivalence A B) (a : A) : e.backward.obj (e.forward.obj a) = a :=
  (e.unit.component a).down.symm

theorem Equivalence.right_inverse {A : Type u} {B : Type v}
    (e : Equivalence A B) (b : B) : e.forward.obj (e.backward.obj b) = b :=
  (e.counit.component b).down

theorem equivalence_object_bijection {A : Type u} {B : Type v}
    (e : Equivalence A B) :
    (∀ a a', e.forward.obj a = e.forward.obj a' → a = a') ∧
    (∀ b, ∃ a, e.forward.obj a = b) := by
  constructor
  · intro a a' h
    rw [← e.left_inverse a, ← e.left_inverse a', h]
  · intro b
    exact ⟨e.backward.obj b, e.right_inverse b⟩

theorem finite_equivalence_card_eq {n m : Nat} (e : Equivalence (Fin n) (Fin m)) :
    n = m := by
  have left := finite_injection_card_le e.forward.obj
    (equivalence_object_bijection e).1
  have right := finite_injection_card_le e.backward.obj (fun a b h => by
    rw [← e.right_inverse a, ← e.right_inverse b, h])
  omega

theorem two_and_twenty_six_not_equivalent :
    ¬Nonempty (Equivalence (Fin 2) (Fin 26)) := by
  rintro ⟨e⟩
  have h := finite_equivalence_card_eq e
  omega

end PreMssn.DiscreteCategory

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FiniteCoordinates.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FiniteCoordinates.lean`
- sha256: `e838331a8017559c652e0f1644831abcd7534d8d72452b87c887a54cfc9a4f35`
- words: 2295

```lean
import IntegerAction
import GraphHomology

/-! Explicit integral coordinates of finite free abelian groups. Both maps and
their inverse equations are constructed. Coefficients use the canonical integer
action proved in IntegerAction.lean, including negative coefficients. -/
namespace PreMssn.FiniteCoordinates
open Lean.Grind
open AddCommMonoid AddCommGroup
open Homology FreeAbelian IntegerAction
universe u v w

abbrev Vector (n : Nat) := Fin n → Int

instance vectorGroup (n : Nat) : AddCommGroup (Vector n) where
  zero := fun _ => 0
  add a b := fun i => a i + b i
  neg a := fun i => -a i
  sub a b := fun i => a i - b i
  add_zero a := funext (fun i => Int.add_zero (a i))
  add_comm a b := funext (fun i => Int.add_comm (a i) (b i))
  add_assoc a b c := funext (fun i => Int.add_assoc (a i) (b i) (c i))
  neg_add_cancel a := funext (fun i => neg_add_cancel (a i))
  sub_eq_add_neg _ _ := funext (fun _ => Int.sub_eq_add_neg)

def basis {n : Nat} (i : Fin n) : Vector n := fun j => if i = j then 1 else 0

def coordinates {n : Nat} : AddHom (Free (Fin n)) (Vector n) := extend basis

def coordinate {n : Nat} (i : Fin n) : AddHom (Free (Fin n)) Int where
  toFun q := coordinates q i
  map_zero := rfl
  map_add a b := congrArg (fun v : Vector n => v i) (coordinates.map_add a b)

theorem coordinate_multiple_gen {n : Nat} (k : Int) (i j : Fin n) :
    coordinate j (multiple k (gen i)) = k * (if i = j then 1 else 0) := by
  rw [hom_multiple, multiple_integer]
  rfl

theorem shift_coordinate_zero {n : Nat} (q : Free (Fin n)) :
    coordinate (0 : Fin (n+1)) (FreeAbelian.map Fin.succ q) = 0 := by
  apply hom_ext ((coordinate (0 : Fin (n+1))).comp (FreeAbelian.map Fin.succ))
    (AddHom.zero (Free (Fin n)) Int) _ q
  intro i
  change (if i.succ = 0 then (1 : Int) else 0) = 0
  simp [Fin.succ_ne_zero]

theorem shift_coordinate_succ {n : Nat} (q : Free (Fin n)) (j : Fin n) :
    coordinate j.succ (FreeAbelian.map Fin.succ q) = coordinate j q := by
  apply hom_ext ((coordinate j.succ).comp (FreeAbelian.map Fin.succ)) (coordinate j) _ q
  intro i
  change (if i.succ = j.succ then (1 : Int) else 0) = if i = j then 1 else 0
  simp

def synthesize : (n : Nat) → Vector n → Free (Fin n)
  | 0, _ => 0
  | n+1, a => multiple (a 0) (gen 0) +
      FreeAbelian.map Fin.succ (synthesize n (fun i => a i.succ))

theorem synthesize_zero (n : Nat) : synthesize n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change multiple 0 (gen 0) + FreeAbelian.map Fin.succ (synthesize n 0) = 0
    rw [multiple_zero, ih, (FreeAbelian.map Fin.succ).map_zero, zero_add]

theorem synthesize_add (n : Nat) (a b : Vector n) :
    synthesize n (a+b) = synthesize n a + synthesize n b := by
  induction n with
  | zero => exact (zero_add 0).symm
  | succ n ih =>
    change multiple (a 0 + b 0) (gen 0) +
      FreeAbelian.map Fin.succ (synthesize n (fun i : Fin n => a i.succ + b i.succ)) =
      (multiple (a 0) (gen 0) + FreeAbelian.map Fin.succ (synthesize n (fun i => a i.succ))) +
      (multiple (b 0) (gen 0) + FreeAbelian.map Fin.succ (synthesize n (fun i => b i.succ)))
    rw [multiple_add, show synthesize n (fun i : Fin n => a i.succ + b i.succ) =
      synthesize n (fun i => a i.succ) + synthesize n (fun i => b i.succ) from ih _ _,
      (FreeAbelian.map Fin.succ).map_add]
    rw [add_assoc, add_left_comm (multiple (b 0) (gen 0))
      (FreeAbelian.map Fin.succ (synthesize n (fun i => a i.succ))), ← add_assoc]

def fromVector {n : Nat} : AddHom (Vector n) (Free (Fin n)) where
  toFun := synthesize n
  map_zero := synthesize_zero n
  map_add := synthesize_add n

theorem coordinates_synthesize (n : Nat) (a : Vector n) :
    coordinates (synthesize n a) = a := by
  induction n with
  | zero => exact funext (fun i => Fin.elim0 i)
  | succ n ih =>
    funext j
    refine Fin.cases (motive := fun j => coordinates (synthesize (n+1) a) j = a j) ?_ ?_ j
    · change coordinate (0 : Fin (n+1))
        (multiple (a 0) (gen 0) + FreeAbelian.map Fin.succ (synthesize n (fun i => a i.succ))) = a 0
      rw [(coordinate _).map_add, coordinate_multiple_gen, shift_coordinate_zero]
      simp
    · intro j
      change coordinate j.succ
        (multiple (a 0) (gen 0) + FreeAbelian.map Fin.succ (synthesize n (fun i => a i.succ))) = a j.succ
      rw [(coordinate _).map_add, coordinate_multiple_gen, shift_coordinate_succ]
      have h := congrArg (fun v : Vector n => v j) (ih (fun i => a i.succ))
      change coordinate j (synthesize n (fun i => a i.succ)) = a j.succ at h
      simpa [eq_comm, Fin.succ_ne_zero] using h

theorem synthesize_basis (n : Nat) (i : Fin n) : synthesize n (basis i) = gen i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (motive := fun i => synthesize (n+1) (basis i) = gen i) ?_ ?_ i
    · have ht : (fun j : Fin n => basis (0 : Fin (n+1)) j.succ) = 0 := by
        funext j
        change (if (0 : Fin (n+1)) = j.succ then (1 : Int) else 0) = 0
        simp [eq_comm, Fin.succ_ne_zero]
      change multiple 1 (gen 0) + FreeAbelian.map Fin.succ
        (synthesize n (fun j => basis (0 : Fin (n+1)) j.succ)) = gen 0
      rw [ht, synthesize_zero, multiple_one, (FreeAbelian.map Fin.succ).map_zero, add_zero]
    · intro i
      have ht : (fun j : Fin n => basis i.succ j.succ) = basis i := by
        funext j
        simp [basis]
      change multiple 0 (gen 0) + FreeAbelian.map Fin.succ
        (synthesize n (fun j => basis i.succ j.succ)) = gen i.succ
      rw [ht, ih, multiple_zero, zero_add, map_gen]

def freeFiniteIso (n : Nat) : AddIso (Free (Fin n)) (Vector n) where
  forward := coordinates
  backward := fromVector
  left_inverse q := hom_ext (fromVector.comp coordinates) (AddHom.identity _)
    (synthesize_basis n) q
  right_inverse := coordinates_synthesize n

def carrierIso {A : Type u} {B : Type v} (f : A → B) (g : B → A)
    (left : ∀ a, g (f a) = a) (right : ∀ b, f (g b) = b) :
    AddIso (Free A) (Free B) where
  forward := FreeAbelian.map f
  backward := FreeAbelian.map g
  left_inverse q := hom_ext ((FreeAbelian.map g).comp (FreeAbelian.map f))
    (AddHom.identity _) (fun a => by
      change gen (g (f a)) = gen a
      rw [left]) q
  right_inverse q := hom_ext ((FreeAbelian.map f).comp (FreeAbelian.map g))
    (AddHom.identity _) (fun b => by
      change gen (f (g b)) = gen b
      rw [right]) q

/-- A supplied enumeration of the actual components gives explicit integral
coordinates, independently of the graph's chosen vertex/edge enumeration. -/
def graphH0Iso (G : GraphHomology.Graph.{u}) (c : Nat)
    (number : GraphHomology.Component G → Fin c)
    (representative : Fin c → GraphHomology.Component G)
    (left : ∀ a, representative (number a) = a)
    (right : ∀ i, number (representative i) = i) :
    AddIso (GraphHomology.H0 G) (Vector c) :=
  ((GraphHomology.h0ComponentIso G).comp (carrierIso number representative left right)).comp
    (freeFiniteIso c)

def total : (n : Nat) → Vector n → Int
  | 0, _ => 0
  | n+1, a => a 0 + total n (fun i => a i.succ)

theorem total_zero (n : Nat) : total n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 0 + total n 0 = 0
    rw [ih, Int.zero_add]

theorem total_add (n : Nat) (a b : Vector n) : total n (a+b) = total n a + total n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (a 0 + b 0) + total n (fun i => a i.succ + b i.succ) =
      (a 0 + total n (fun i => a i.succ)) + (b 0 + total n (fun i => b i.succ))
    rw [show total n (fun i => a i.succ + b i.succ) =
      total n (fun i => a i.succ) + total n (fun i => b i.succ) from ih _ _]
    omega

def augmentation (n : Nat) : AddHom (Vector n) Int where
  toFun := total n
  map_zero := total_zero n
  map_add := total_add n

theorem total_basis (n : Nat) (i : Fin n) : total n (basis i) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (motive := fun i => total (n+1) (basis i) = 1) ?_ ?_ i
    · have ht : (fun j : Fin n => basis (0 : Fin (n+1)) j.succ) = (0 : Vector n) := by
        funext j
        change (if (0 : Fin (n+1)) = j.succ then (1 : Int) else 0) = 0
        simp [eq_comm, Fin.succ_ne_zero]
      change 1 + total n (fun j => basis (0 : Fin (n+1)) j.succ) = 1
      rw [ht, total_zero, Int.add_zero]
    · intro i
      have ht : (fun j : Fin n => basis i.succ j.succ) = basis i := by
        funext j
        simp [basis]
      change 0 + total n (fun j => basis i.succ j.succ) = 1
      rw [ht, ih, Int.zero_add]

def graphAugmentation (G : GraphHomology.Graph.{u}) : AddHom (GraphHomology.H0 G) Int :=
  (extend (fun _ : GraphHomology.Component G => (1 : Int))).comp (GraphHomology.toComponents G)

theorem graph_augmentation_coordinates (G : GraphHomology.Graph.{u}) (c : Nat)
    (number : GraphHomology.Component G → Fin c)
    (representative : Fin c → GraphHomology.Component G)
    (left : ∀ a, representative (number a) = a)
    (right : ∀ i, number (representative i) = i) (q : GraphHomology.H0 G) :
    augmentation c ((graphH0Iso G c number representative left right).forward q) =
      graphAugmentation G q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    apply hom_ext ((augmentation c).comp
      ((graphH0Iso G c number representative left right).forward.comp
        (quotientProjection (GraphHomology.boundary G))))
      ((graphAugmentation G).comp (quotientProjection (GraphHomology.boundary G))) _ x
    intro v
    exact total_basis c (number (GraphHomology.component G v))

def Kernel {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom A B) := {a : A // f a = 0}

instance kernelGroup {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom A B) : AddCommGroup (Kernel f) where
  zero := ⟨0, f.map_zero⟩
  add a b := ⟨a.val+b.val, by rw [f.map_add, a.property, b.property, zero_add]⟩
  neg a := ⟨-a.val, by rw [f.map_neg, a.property, neg_zero]⟩
  sub a b := ⟨a.val-b.val, by rw [f.map_sub, a.property, b.property, sub_self]⟩
  add_zero a := Subtype.ext (add_zero a.val)
  add_comm a b := Subtype.ext (add_comm a.val b.val)
  add_assoc a b c := Subtype.ext (add_assoc a.val b.val c.val)
  neg_add_cancel a := Subtype.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := Subtype.ext (sub_eq_add_neg a.val b.val)

def complete (n : Nat) (a : Vector n) : Vector (n+1) := Fin.cases (-total n a) a

theorem complete_total_zero (n : Nat) (a : Vector n) : total (n+1) (complete n a) = 0 := by
  change -total n a + total n (fun i => complete n a i.succ) = 0
  simp only [complete, Fin.cases_succ]
  exact Int.add_left_neg _

def reducedVectorIso (n : Nat) : AddIso (Kernel (augmentation (n+1))) (Vector n) where
  forward := {
    toFun := fun a i => a.val i.succ
    map_zero := rfl
    map_add := fun _ _ => rfl
  }
  backward := {
    toFun := fun a => ⟨complete n a, complete_total_zero n a⟩
    map_zero := by
      apply Subtype.ext
      funext i
      refine Fin.cases (motive := fun i => complete n 0 i = (0 : Vector (n+1)) i) ?_ ?_ i
      · change -total n 0 = 0
        rw [total_zero, Int.neg_zero]
      · intro i
        rfl
    map_add := fun a b => by
      apply Subtype.ext
      funext i
      refine Fin.cases (motive := fun i => complete n (a+b) i =
        (complete n a + complete n b) i) ?_ ?_ i
      · change -total n (a+b) = -total n a + -total n b
        rw [total_add, Int.neg_add]
      · intro i
        rfl
  }
  left_inverse a := by
    apply Subtype.ext
    funext i
    refine Fin.cases (motive := fun i => complete n (fun j => a.val j.succ) i = a.val i) ?_ ?_ i
    · change -total n (fun j => a.val j.succ) = a.val 0
      have h := a.property
      change a.val 0 + total n (fun j => a.val j.succ) = 0 at h
      omega
    · intro i
      rfl
  right_inverse _ := rfl

def kernelIso {A : Type u} {B : Type v} {R : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup R]
    (i : AddIso A B) (f : AddHom A R) (g : AddHom B R)
    (commutes : ∀ a, g (i.forward a) = f a) : AddIso (Kernel f) (Kernel g) where
  forward := {
    toFun := fun a => ⟨i.forward a.val, (commutes a.val).trans a.property⟩
    map_zero := Subtype.ext i.forward.map_zero
    map_add := fun a b => Subtype.ext (i.forward.map_add a.val b.val)
  }
  backward := {
    toFun := fun b => ⟨i.backward b.val, by
      have h := commutes (i.backward b.val)
      rw [i.right_inverse] at h
      exact h.symm.trans b.property⟩
    map_zero := Subtype.ext i.backward.map_zero
    map_add := fun a b => Subtype.ext (i.backward.map_add a.val b.val)
  }
  left_inverse a := Subtype.ext (i.left_inverse a.val)
  right_inverse b := Subtype.ext (i.right_inverse b.val)

abbrev ReducedH0 (G : GraphHomology.Graph.{u}) := Kernel (graphAugmentation G)

/-- For c=n+1 actual connected components, reduced integral H0 is explicitly
isomorphic to n-tuples of integers. The nonempty condition is essential. -/
def graphReducedH0Iso (G : GraphHomology.Graph.{u}) (n : Nat)
    (number : GraphHomology.Component G → Fin (n+1))
    (representative : Fin (n+1) → GraphHomology.Component G)
    (left : ∀ a, representative (number a) = a)
    (right : ∀ i, number (representative i) = i) : AddIso (ReducedH0 G) (Vector n) :=
  (kernelIso (graphH0Iso G (n+1) number representative left right)
    (graphAugmentation G) (augmentation (n+1))
    (graph_augmentation_coordinates G (n+1) number representative left right)).comp
    (reducedVectorIso n)

end PreMssn.FiniteCoordinates

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FreeAbelian.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FreeAbelian.lean`
- sha256: `3ebe59f3e8f0b99dc015094d27e723a6047d10e800954a924272540d8237befa`
- words: 1317

```lean
import Homology

/-! The free abelian group on an arbitrary carrier, constructed as a term
quotient. The generated congruence has exactly the additive abelian-group laws.
Its interpretation in every additive abelian group is proved well-defined;
extension and uniqueness establish the free universal property.
-/
namespace PreMssn.FreeAbelian
open Lean.Grind
open AddCommMonoid AddCommGroup
open Homology
universe u v

inductive Expr (A : Type u) where
  | zero
  | gen (a : A)
  | add (x y : Expr A)
  | neg (x : Expr A)

inductive Rel {A : Type u} : Expr A → Expr A → Prop where
  | refl (x) : Rel x x
  | symm {x y} : Rel x y → Rel y x
  | trans {x y z} : Rel x y → Rel y z → Rel x z
  | add {x x' y y'} : Rel x x' → Rel y y' → Rel (.add x y) (.add x' y')
  | neg {x y} : Rel x y → Rel (.neg x) (.neg y)
  | add_zero (x) : Rel (.add x .zero) x
  | add_comm (x y) : Rel (.add x y) (.add y x)
  | add_assoc (x y z) : Rel (.add (.add x y) z) (.add x (.add y z))
  | neg_add_cancel (x) : Rel (.add (.neg x) x) .zero

def exprSetoid (A : Type u) : Setoid (Expr A) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

def Free (A : Type u) := Quotient (exprSetoid A)
def ofExpr {A : Type u} (x : Expr A) : Free A := Quotient.mk _ x
def gen {A : Type u} (a : A) : Free A := ofExpr (.gen a)

def freeAdd {A : Type u} (x y : Free A) : Free A :=
  Quotient.liftOn₂ x y (fun a b => ofExpr (.add a b))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Rel.add h₁ h₂))
def freeNeg {A : Type u} (x : Free A) : Free A :=
  Quotient.liftOn x (fun a => ofExpr (.neg a))
    (fun _ _ h => Quotient.sound (Rel.neg h))

instance freeGroup (A : Type u) : AddCommGroup (Free A) where
  zero := ofExpr .zero
  add := freeAdd
  neg := freeNeg
  sub x y := freeAdd x (freeNeg y)
  add_zero x := by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Rel.add_zero a)
  add_comm x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => exact Quotient.sound (Rel.add_comm a b)
  add_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => exact Quotient.sound (Rel.add_assoc a b c)
  neg_add_cancel x := by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Rel.neg_add_cancel a)
  sub_eq_add_neg _ _ := rfl

def interpret {A : Type u} {B : Type v} [AddCommGroup B] (f : A → B) : Expr A → B
  | .zero => 0
  | .gen a => f a
  | .add x y => interpret f x + interpret f y
  | .neg x => -interpret f x

theorem interpret_respects {A : Type u} {B : Type v} [AddCommGroup B] (f : A → B)
    {x y : Expr A} (h : Rel x y) : interpret f x = interpret f y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add _ _ ih₁ ih₂ =>
    change interpret f _ + interpret f _ = interpret f _ + interpret f _
    rw [ih₁, ih₂]
  | neg _ ih => exact congrArg (-·) ih
  | add_zero x => exact add_zero (interpret f x)
  | add_comm x y => exact add_comm (interpret f x) (interpret f y)
  | add_assoc x y z => exact add_assoc (interpret f x) (interpret f y) (interpret f z)
  | neg_add_cancel x => exact neg_add_cancel (interpret f x)

def extend {A : Type u} {B : Type v} [AddCommGroup B] (f : A → B) : AddHom (Free A) B where
  toFun q := Quotient.liftOn q (interpret f) (fun _ _ h => interpret_respects f h)
  map_zero := rfl
  map_add x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => rfl

theorem extend_gen {A : Type u} {B : Type v} [AddCommGroup B] (f : A → B) (a : A) :
    extend f (gen a) = f a := rfl

theorem hom_ext {A : Type u} {B : Type v} [AddCommGroup B]
    (f g : AddHom (Free A) B) (same : ∀ a, f (gen a) = g (gen a)) :
    ∀ q, f q = g q := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    induction x with
    | zero => exact f.map_zero.trans g.map_zero.symm
    | gen a => exact same a
    | add x y ih₁ ih₂ =>
      change f (ofExpr x) = g (ofExpr x) at ih₁
      change f (ofExpr y) = g (ofExpr y) at ih₂
      change f (ofExpr x + ofExpr y) = g (ofExpr x + ofExpr y)
      rw [f.map_add, g.map_add, ih₁, ih₂]
    | neg x ih =>
      change f (ofExpr x) = g (ofExpr x) at ih
      change f (-ofExpr x) = g (-ofExpr x)
      rw [f.map_neg, g.map_neg, ih]

theorem extension_unique {A : Type u} {B : Type v} [AddCommGroup B]
    (f : A → B) (h : AddHom (Free A) B) (on_gen : ∀ a, h (gen a) = f a) :
    ∀ q, h q = extend f q := hom_ext h (extend f) on_gen

def map {A : Type u} {B : Type v} (f : A → B) : AddHom (Free A) (Free B) :=
  extend (fun a => gen (f a))

theorem map_gen {A : Type u} {B : Type v} (f : A → B) (a : A) :
    map f (gen a) = gen (f a) := rfl

end PreMssn.FreeAbelian

namespace PreMssn.Homology
open Lean.Grind
open AddCommMonoid AddCommGroup
universe u v w

def AddHom.comp {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : AddHom B C) (f : AddHom A B) : AddHom A C where
  toFun a := g (f a)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add a b := by rw [f.map_add, g.map_add]

def AddHom.identity (A : Type u) [AddCommGroup A] : AddHom A A where
  toFun a := a
  map_zero := rfl
  map_add _ _ := rfl

def AddHom.zero (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] : AddHom A B where
  toFun _ := 0
  map_zero := rfl
  map_add _ _ := (zero_add 0).symm

def quotientDescend {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : AddHom A B) (g : AddHom B C) (kills : ∀ a, g (f a) = 0) :
    AddHom (ImageQuotient f) C where
  toFun q := Quotient.liftOn q g (by
    intro x y h
    obtain ⟨a, ha⟩ := h
    rw [ha, g.map_add, kills, add_zero])
  map_zero := g.map_zero
  map_add x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => exact g.map_add a b

structure AddIso (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] where
  forward : AddHom A B
  backward : AddHom B A
  left_inverse : ∀ a, backward (forward a) = a
  right_inverse : ∀ b, forward (backward b) = b

def AddIso.comp {A : Type u} {B : Type v} {C : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : AddIso A B) (g : AddIso B C) : AddIso A C where
  forward := g.forward.comp f.forward
  backward := f.backward.comp g.backward
  left_inverse a := by
    change f.backward (g.backward (g.forward (f.forward a))) = a
    rw [g.left_inverse, f.left_inverse]
  right_inverse c := by
    change g.forward (f.forward (f.backward (g.backward c))) = c
    rw [f.right_inverse, g.right_inverse]

end PreMssn.Homology

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FreeGroup.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FreeGroup.lean`
- sha256: `0465728e13f1ed29bda3166feaef1203ec8038bff0ed18aa9d3689cb9d922f80`
- words: 1961

```lean
import GraphExtensions

/-! A nonabelian free group constructed from group terms modulo the group
laws. Its universal property is proved. A finite permutation interpretation
detects the two-generator commutator, while abelianization sends it to zero.
The comparison with continuous loops in a topological CW realization is a
separate obligation; it is not assumed by this algebraic construction. -/
namespace PreMssn.FreeGroup
universe u v w

class Group (G : Type u) extends One G, Mul G where
  inverse : G → G
  mul_one : ∀ a : G, a * 1 = a
  one_mul : ∀ a : G, 1 * a = a
  mul_assoc : ∀ a b c : G, (a*b)*c = a*(b*c)
  inverse_mul : ∀ a : G, inverse a * a = 1
  mul_inverse : ∀ a : G, a * inverse a = 1

attribute [instance] Group.toOne Group.toMul

def inv {G : Type u} [Group G] : G → G := Group.inverse

inductive Expr (A : Type u) where
  | one
  | gen (a : A)
  | mul (x y : Expr A)
  | inv (x : Expr A)

inductive Rel {A : Type u} : Expr A → Expr A → Prop where
  | refl (x) : Rel x x
  | symm {x y} : Rel x y → Rel y x
  | trans {x y z} : Rel x y → Rel y z → Rel x z
  | mul {x x' y y'} : Rel x x' → Rel y y' → Rel (.mul x y) (.mul x' y')
  | inv {x y} : Rel x y → Rel (.inv x) (.inv y)
  | mul_one (x) : Rel (.mul x .one) x
  | one_mul (x) : Rel (.mul .one x) x
  | mul_assoc (x y z) : Rel (.mul (.mul x y) z) (.mul x (.mul y z))
  | inverse_mul (x) : Rel (.mul (.inv x) x) .one
  | mul_inverse (x) : Rel (.mul x (.inv x)) .one

def exprSetoid (A : Type u) : Setoid (Expr A) where
  r := Rel
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

def Free (A : Type u) := Quotient (exprSetoid A)
def ofExpr {A : Type u} (x : Expr A) : Free A := Quotient.mk _ x
def gen {A : Type u} (a : A) : Free A := ofExpr (.gen a)

def freeMul {A : Type u} (x y : Free A) : Free A :=
  Quotient.liftOn₂ x y (fun a b => ofExpr (.mul a b))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (Rel.mul h₁ h₂))
def freeInv {A : Type u} (x : Free A) : Free A :=
  Quotient.liftOn x (fun a => ofExpr (.inv a))
    (fun _ _ h => Quotient.sound (Rel.inv h))

instance freeGroup (A : Type u) : Group (Free A) where
  one := ofExpr .one
  mul := freeMul
  inverse := freeInv
  mul_one x := by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Rel.mul_one a)
  one_mul x := by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Rel.one_mul a)
  mul_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => exact Quotient.sound (Rel.mul_assoc a b c)
  inverse_mul x := by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Rel.inverse_mul a)
  mul_inverse x := by
    induction x using Quotient.inductionOn with
    | _ a => exact Quotient.sound (Rel.mul_inverse a)

structure Hom (G : Type u) (H : Type v) [Group G] [Group H] where
  toFun : G → H
  map_one : toFun 1 = 1
  map_mul : ∀ a b, toFun (a*b) = toFun a * toFun b
  map_inv : ∀ a, toFun (inv a) = inv (toFun a)

instance {G : Type u} {H : Type v} [Group G] [Group H] :
    CoeFun (Hom G H) (fun _ => G → H) := ⟨Hom.toFun⟩

def Hom.comp {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]
    (g : Hom H K) (f : Hom G H) : Hom G K where
  toFun a := g (f a)
  map_one := by rw [f.map_one, g.map_one]
  map_mul a b := by rw [f.map_mul, g.map_mul]
  map_inv a := by rw [f.map_inv, g.map_inv]

def interpret {A : Type u} {G : Type v} [Group G] (f : A → G) : Expr A → G
  | .one => 1
  | .gen a => f a
  | .mul x y => interpret f x * interpret f y
  | .inv x => inv (interpret f x)

theorem interpret_respects {A : Type u} {G : Type v} [Group G] (f : A → G)
    {x y : Expr A} (h : Rel x y) : interpret f x = interpret f y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | mul _ _ ih₁ ih₂ =>
    change interpret f _ * interpret f _ = interpret f _ * interpret f _
    rw [ih₁, ih₂]
  | inv _ ih => exact congrArg inv ih
  | mul_one x => exact Group.mul_one (interpret f x)
  | one_mul x => exact Group.one_mul (interpret f x)
  | mul_assoc x y z => exact Group.mul_assoc (interpret f x) (interpret f y) (interpret f z)
  | inverse_mul x => exact Group.inverse_mul (interpret f x)
  | mul_inverse x => exact Group.mul_inverse (interpret f x)

def extend {A : Type u} {G : Type v} [Group G] (f : A → G) : Hom (Free A) G where
  toFun q := Quotient.liftOn q (interpret f) (fun _ _ h => interpret_respects f h)
  map_one := rfl
  map_mul x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => rfl
  map_inv x := by
    induction x using Quotient.inductionOn with
    | _ a => rfl

theorem extend_gen {A : Type u} {G : Type v} [Group G] (f : A → G) (a : A) :
    extend f (gen a) = f a := rfl

theorem hom_ext {A : Type u} {G : Type v} [Group G] (f g : Hom (Free A) G)
    (same : ∀ a, f (gen a) = g (gen a)) : ∀ q, f q = g q := by
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    induction x with
    | one => exact f.map_one.trans g.map_one.symm
    | gen a => exact same a
    | mul x y ih₁ ih₂ =>
      change f (ofExpr x) = g (ofExpr x) at ih₁
      change f (ofExpr y) = g (ofExpr y) at ih₂
      change f (ofExpr x * ofExpr y) = g (ofExpr x * ofExpr y)
      rw [f.map_mul, g.map_mul, ih₁, ih₂]
    | inv x ih =>
      change f (ofExpr x) = g (ofExpr x) at ih
      change f (inv (ofExpr x)) = g (inv (ofExpr x))
      rw [f.map_inv, g.map_inv, ih]

theorem extension_unique {A : Type u} {G : Type v} [Group G] (f : A → G)
    (h : Hom (Free A) G) (on_gen : ∀ a, h (gen a) = f a) :
    ∀ q, h q = extend f q := hom_ext h (extend f) on_gen

def commutator {G : Type u} [Group G] (a b : G) : G := a * b * inv a * inv b

structure Perm (A : Type u) where
  forward : A → A
  backward : A → A
  left_inverse : ∀ a, backward (forward a) = a
  right_inverse : ∀ a, forward (backward a) = a

theorem Perm.ext {A : Type u} {p q : Perm A} (hf : p.forward = q.forward)
    (hb : p.backward = q.backward) : p = q := by
  cases p; cases q; cases hf; cases hb; rfl

instance permutationGroup (A : Type u) : Group (Perm A) where
  one := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩
  mul p q := ⟨fun a => p.forward (q.forward a), fun a => q.backward (p.backward a),
    fun a => by rw [p.left_inverse, q.left_inverse],
    fun a => by rw [q.right_inverse, p.right_inverse]⟩
  inverse p := ⟨p.backward, p.forward, p.right_inverse, p.left_inverse⟩
  mul_one _ := Perm.ext rfl rfl
  one_mul _ := Perm.ext rfl rfl
  mul_assoc _ _ _ := Perm.ext rfl rfl
  inverse_mul p := Perm.ext (funext p.left_inverse) (funext p.left_inverse)
  mul_inverse p := Perm.ext (funext p.right_inverse) (funext p.right_inverse)

def swap01 (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 0 else i
def swap12 (i : Fin 3) : Fin 3 := if i = 1 then 2 else if i = 2 then 1 else i

theorem swap01_squared : ∀ i, swap01 (swap01 i) = i := by decide +kernel
theorem swap12_squared : ∀ i, swap12 (swap12 i) = i := by decide +kernel

def generatorPermutation (b : Bool) : Perm (Fin 3) :=
  if b then ⟨swap12, swap12, swap12_squared, swap12_squared⟩
  else ⟨swap01, swap01, swap01_squared, swap01_squared⟩

theorem two_generator_commutator_nontrivial :
    commutator (gen false) (gen true) ≠ (1 : Free Bool) := by
  have distinguishes : ((extend generatorPermutation)
      (commutator (gen false) (gen true))).forward 0 ≠ (0 : Fin 3) := by decide +kernel
  intro h
  apply distinguishes
  rw [h, (extend generatorPermutation).map_one]
  rfl

instance additiveFreeGroup (A : Type u) : Group (FreeAbelian.Free A) where
  one := 0
  mul a b := a+b
  inverse a := -a
  mul_one := Lean.Grind.AddCommMonoid.add_zero
  one_mul := Lean.Grind.AddCommMonoid.zero_add
  mul_assoc := Lean.Grind.AddCommMonoid.add_assoc
  inverse_mul := Lean.Grind.AddCommGroup.neg_add_cancel
  mul_inverse := Lean.Grind.AddCommGroup.add_neg_cancel

def abelianization {A : Type u} : Hom (Free A) (FreeAbelian.Free A) :=
  extend FreeAbelian.gen

theorem abelianized_commutator {A : Type u} (a b : Free A) :
    abelianization (commutator a b) = 0 := by
  rw [commutator, abelianization.map_mul, abelianization.map_mul, abelianization.map_mul,
    abelianization.map_inv, abelianization.map_inv]
  change (abelianization a + abelianization b) + -abelianization a + -abelianization b = 0
  open Lean.Grind.AddCommMonoid Lean.Grind.AddCommGroup in
    rw [add_assoc (abelianization a) (abelianization b) (-abelianization a),
      add_comm (abelianization b) (-abelianization a),
      ← add_assoc, add_neg_cancel, zero_add, add_neg_cancel]

structure AsMultiplicative (B : Type v) where
  val : B

theorem AsMultiplicative.ext {B : Type v} {a b : AsMultiplicative B} (h : a.val = b.val) :
    a = b := by cases a; cases b; cases h; rfl

instance multiplicativeGroup (B : Type v) [Lean.Grind.AddCommGroup B] :
    Group (AsMultiplicative B) where
  one := ⟨0⟩
  mul a b := ⟨a.val+b.val⟩
  inverse a := ⟨-a.val⟩
  mul_one a := AsMultiplicative.ext (Lean.Grind.AddCommMonoid.add_zero a.val)
  one_mul a := AsMultiplicative.ext (Lean.Grind.AddCommMonoid.zero_add a.val)
  mul_assoc a b c := AsMultiplicative.ext (Lean.Grind.AddCommMonoid.add_assoc a.val b.val c.val)
  inverse_mul a := AsMultiplicative.ext (Lean.Grind.AddCommGroup.neg_add_cancel a.val)
  mul_inverse a := AsMultiplicative.ext (Lean.Grind.AddCommGroup.add_neg_cancel a.val)

def abelianFactor {A : Type u} {B : Type v} [Lean.Grind.AddCommGroup B]
    (h : Hom (Free A) (AsMultiplicative B)) : Homology.AddHom (FreeAbelian.Free A) B :=
  FreeAbelian.extend (fun a => (h (gen a)).val)

def abelianFactorHom {A : Type u} {B : Type v} [Lean.Grind.AddCommGroup B]
    (h : Hom (Free A) (AsMultiplicative B)) : Hom (FreeAbelian.Free A) (AsMultiplicative B) where
  toFun a := ⟨abelianFactor h a⟩
  map_one := AsMultiplicative.ext (abelianFactor h).map_zero
  map_mul a b := AsMultiplicative.ext ((abelianFactor h).map_add a b)
  map_inv a := AsMultiplicative.ext ((abelianFactor h).map_neg a)

/-- Every homomorphism into an abelian target factors through the displayed
map into the free abelian group. This establishes the abelianization contract. -/
theorem abelianization_factors {A : Type u} {B : Type v} [Lean.Grind.AddCommGroup B]
    (h : Hom (Free A) (AsMultiplicative B)) (q : Free A) :
    (abelianFactorHom h) (abelianization q) = h q :=
  hom_ext ((abelianFactorHom h).comp abelianization) h (fun _ => rfl) q

theorem abelianization_factor_unique {A : Type u} {B : Type v} [Lean.Grind.AddCommGroup B]
    (h : Hom (Free A) (AsMultiplicative B)) (f : Homology.AddHom (FreeAbelian.Free A) B)
    (factors : ∀ q, f (abelianization q) = (h q).val) : ∀ a, f a = abelianFactor h a :=
  FreeAbelian.hom_ext f (abelianFactor h) (fun a => factors (gen a))

end PreMssn.FreeGroup

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FreeWord.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FreeWord.lean`
- sha256: `259c3526c7ec5df3d078fa0524ad4b13092318b99b0c97279a59b3469d87a805`
- words: 1446

```lean
import FreeGroup

/-! Reduced signed words classify the group-term quotient in `FreeGroup`.
The proof uses the action of generators on reduced words by cancellation.
This is an algebraic normal-form theorem; no topological comparison is used. -/
namespace PreMssn.FreeWord
open FreeGroup
universe u

theorem inv_mul {G : Type u} [Group G] (a : G) : inv a*a = 1 := Group.inverse_mul a
theorem mul_inv {G : Type u} [Group G] (a : G) : a*inv a = 1 := Group.mul_inverse a

theorem left_cancel {G : Type u} [Group G] (a b c : G) (h : a*b = a*c) : b=c := by
  have k := congrArg (fun x => inv a * x) h
  rw [← Group.mul_assoc, ← Group.mul_assoc, inv_mul,
    Group.one_mul, Group.one_mul] at k
  exact k

theorem inv_inv {G : Type u} [Group G] (a : G) : inv (inv a) = a := by
  apply left_cancel (inv a)
  rw [mul_inv, inv_mul]

theorem solve_left {G : Type u} [Group G] (a b c : G) (h : b = a*c) :
    c = inv a*b := by
  rw [h, ← Group.mul_assoc, inv_mul, Group.one_mul]

abbrev Letter (A : Type u) := A × Bool

def flip {A : Type u} (a : Letter A) : Letter A := (a.1, !a.2)

@[simp] theorem flip_flip {A : Type u} (a : Letter A) : flip (flip a) = a := by
  rcases a with ⟨a, b⟩
  cases b <;> rfl

theorem flip_ne_self {A : Type u} (a : Letter A) : flip a ≠ a := by
  rcases a with ⟨a, b⟩
  cases b <;> simp [flip]

inductive Reduced {A : Type u} : List (Letter A) → Prop where
  | nil : Reduced []
  | cons {a l} : Reduced l → (∀ b t, l = b::t → a ≠ flip b) → Reduced (a::l)

theorem reduced_tail {A : Type u} {a : Letter A} {l} (h : Reduced (a::l)) : Reduced l := by
  cases h with | cons ht _ => exact ht

def push {A : Type u} [DecidableEq A] (a : Letter A) : List (Letter A) → List (Letter A)
  | [] => [a]
  | b::l => if a = flip b then l else a::b::l

theorem push_reduced {A : Type u} [DecidableEq A] (a : Letter A) {l}
    (h : Reduced l) : Reduced (push a l) := by
  cases l with
  | nil => exact Reduced.cons Reduced.nil (by intros; contradiction)
  | cons b l =>
    simp only [push]
    split
    · exact reduced_tail h
    · apply Reduced.cons h
      intro c t he
      cases he
      assumption

theorem push_flip {A : Type u} [DecidableEq A] (a : Letter A) {l}
    (h : Reduced l) : push (flip a) (push a l) = l := by
  cases l with
  | nil => simp [push]
  | cons b l =>
    by_cases hab : a = flip b
    · have ha : flip a = b := by rw [hab, flip_flip]
      simp only [push, if_pos hab]
      cases l with
      | nil => simp [ha]
      | cons c t =>
        have hn : b ≠ flip c := by cases h with | cons _ hn => exact hn c t rfl
        simp [ha, hn]
    · simp [push, hab]

abbrev ReducedWord (A : Type u) := {l : List (Letter A) // Reduced l}

def pushWord {A : Type u} [DecidableEq A] (a : Letter A) (w : ReducedWord A) :
    ReducedWord A := ⟨push a w.val, push_reduced a w.property⟩

def letterPermutation {A : Type u} [DecidableEq A] (a : Letter A) : Perm (ReducedWord A) where
  forward := pushWord a
  backward := pushWord (flip a)
  left_inverse w := Subtype.ext (push_flip a w.property)
  right_inverse w := Subtype.ext (by
    change push a (push (flip a) w.val) = w.val
    have h := push_flip (flip a) w.property
    simpa only [flip_flip] using h)

def generatorAction {A : Type u} [DecidableEq A] (a : A) : Perm (ReducedWord A) :=
  letterPermutation (a, false)

def action {A : Type u} [DecidableEq A] : Hom (Free A) (Perm (ReducedWord A)) :=
  extend generatorAction

def letterValue {A : Type u} (a : Letter A) : Free A :=
  if a.2 then inv (gen a.1) else gen a.1

theorem flip_value {A : Type u} (a : Letter A) : letterValue (flip a) = inv (letterValue a) := by
  rcases a with ⟨a,b⟩
  cases b <;> simp [letterValue, flip, inv_inv]

def value {A : Type u} : List (Letter A) → Free A
  | [] => 1
  | a::l => letterValue a * value l

theorem push_value {A : Type u} [DecidableEq A] (a : Letter A) (l : List (Letter A)) :
    value (push a l) = letterValue a * value l := by
  cases l with
  | nil => rfl
  | cons b l =>
    simp only [push]
    split
    · rename_i h
      rw [h, flip_value, value, ← Group.mul_assoc, inv_mul, Group.one_mul]
    · rfl

theorem letter_action {A : Type u} [DecidableEq A] (a : Letter A) (w : ReducedWord A) :
    (action (letterValue a)).forward w = pushWord a w := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

theorem action_value {A : Type u} [DecidableEq A] (q : Free A) (w : ReducedWord A) :
    value ((action q).forward w).val = q * value w.val := by
  induction q using Quotient.inductionOn with
  | _ e =>
    induction e generalizing w with
    | one => exact (Group.one_mul (value w.val)).symm
    | gen a => exact push_value (a,false) w.val
    | mul e f ihe ihf =>
      change ∀ w : ReducedWord A,
        value ((action (ofExpr e)).forward w).val = ofExpr e * value w.val at ihe
      change ∀ w : ReducedWord A,
        value ((action (ofExpr f)).forward w).val = ofExpr f * value w.val at ihf
      change value ((action (ofExpr e * ofExpr f)).forward w).val =
        (ofExpr e * ofExpr f) * value w.val
      rw [action.map_mul]
      change value ((action (ofExpr e)).forward ((action (ofExpr f)).forward w)).val = _
      rw [ihe, ihf, Group.mul_assoc]
    | inv e ih =>
      change ∀ w : ReducedWord A,
        value ((action (ofExpr e)).forward w).val = ofExpr e * value w.val at ih
      change value ((action (inv (ofExpr e))).forward w).val = inv (ofExpr e) * value w.val
      rw [action.map_inv]
      have h := ih ((action (ofExpr e)).backward w)
      rw [(action (ofExpr e)).right_inverse] at h
      exact solve_left (ofExpr e) (value w.val)
        (value ((action (ofExpr e)).backward w).val) h

def emptyWord (A : Type u) : ReducedWord A := ⟨[], Reduced.nil⟩

def normalForm {A : Type u} [DecidableEq A] (q : Free A) : ReducedWord A :=
  (action q).forward (emptyWord A)

theorem normal_form_value {A : Type u} [DecidableEq A] (q : Free A) :
    value (normalForm q).val = q := by
  have h := action_value q (emptyWord A)
  exact h.trans (Group.mul_one q)

theorem reduced_value_normal_form {A : Type u} [DecidableEq A] (w : ReducedWord A) :
    normalForm (value w.val) = w := by
  rcases w with ⟨l,h⟩
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (action (letterValue a * value l)).forward (emptyWord A) = ⟨a::l,h⟩
    rw [action.map_mul]
    change (action (letterValue a)).forward (normalForm (value l)) = _
    rw [ih (reduced_tail h), letter_action]
    apply Subtype.ext
    cases l with
    | nil => rfl
    | cons b t =>
      have hn : a ≠ flip b := by cases h with | cons _ hn => exact hn b t rfl
      exact if_neg hn

/-- Equality in the actual group-term quotient is exactly equality of the
computable reduced representatives. -/
theorem equality_iff_normal_form {A : Type u} [DecidableEq A] (p q : Free A) :
    p = q ↔ normalForm p = normalForm q := by
  constructor
  · exact congrArg normalForm
  · intro h
    have k := congrArg (fun w : ReducedWord A => value w.val) h
    simpa only [normal_form_value] using k

def reduce {A : Type u} [DecidableEq A] : List (Letter A) → List (Letter A)
  | [] => []
  | a::l => push a (reduce l)

theorem reduce_correct {A : Type u} [DecidableEq A] (l : List (Letter A)) :
    reduce l = (normalForm (value l)).val := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change push a (reduce l) = ((action (letterValue a * value l)).forward (emptyWord A)).val
    rw [action.map_mul]
    change push a (reduce l) = ((action (letterValue a)).forward (normalForm (value l))).val
    rw [letter_action]
    exact congrArg (push a) ih

theorem word_equality_iff_reduction {A : Type u} [DecidableEq A] (l m : List (Letter A)) :
    value l = value m ↔ reduce l = reduce m := by
  rw [equality_iff_normal_form, reduce_correct, reduce_correct]
  exact ⟨congrArg Subtype.val, Subtype.ext⟩

theorem reduce_idempotent {A : Type u} [DecidableEq A] (l : List (Letter A)) :
    reduce (reduce l) = reduce l := by
  rw [reduce_correct l, reduce_correct, normal_form_value]

end PreMssn.FreeWord

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FullCensus.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/FullCensus.lean`
- sha256: `545dd517ea7432fe7468c53c5bf14e2a4d51d7b31f4c16da3c33881a97b0b84f`
- words: 160

```lean
import BellMixture
import BellPair
import ChainHomotopy
import Cochain
import DiscreteCategory
import FiniteCoordinates
import FreeAbelian
import FreeGroup
import FreeWord
import GraphExtensions
import GraphHomology
import GraphRetraction
import Homology
import IntegerAction
import MssnFiniteAlgebra
import MssnObstructionDetector
import MssnQuantumTransfer
import MssnSimplicialGauge
import MssnSmithNormalForm
import MssnSyntax
import Observation
import Paper
import Replay
import SnCarrier
import SnSyntax
import SnTheorems
import TriangleDegree
import TriangleHomology
import UnionComponents
import WedgeHomology
import WordRecovery
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`BellMixture, `BellPair, `ChainHomotopy, `Cochain, `DiscreteCategory, `FiniteCoordinates, `FreeAbelian, `FreeGroup, `FreeWord, `GraphExtensions, `GraphHomology, `GraphRetraction, `Homology, `IntegerAction, `MssnFiniteAlgebra, `MssnObstructionDetector, `MssnQuantumTransfer, `MssnSimplicialGauge, `MssnSmithNormalForm, `MssnSyntax, `Observation, `Paper, `Replay, `SnCarrier, `SnSyntax, `SnTheorems, `TriangleDegree, `TriangleHomology, `UnionComponents, `WedgeHomology, `WordRecovery]
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[idx.toNat]! then
        let axioms ← collectAxioms name
        if axioms.isEmpty then
          logInfo m!"'{name}' does not depend on any axioms"
        else
          let names := String.intercalate ", " (axioms.toList.map toString)
          logInfo m!"'{name}' depends on axioms: [{names}]"

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/GraphExtensions.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/GraphExtensions.lean`
- sha256: `33516d4d8eae607cf6a9c62fe02b8f14374f770275c211cc987ce64731ffe879`
- words: 1803

```lean
import FiniteCoordinates

/-! The effect of a declared added edge on actual connected components.
Cardinality statements use enumerations of the quotient carriers, not a
runtime union-find result assumed equal to the mathematical quotient. -/
namespace PreMssn.GraphExtensions
open GraphHomology
open Lean.Grind
open Homology FreeAbelian
universe u v

def addEdge (G : Graph.{u}) (a b : G.Vertex) : Graph where
  Vertex := G.Vertex
  Edge := Sum G.Edge PUnit
  source := fun e => match e with | .inl e => G.source e | .inr _ => a
  target := fun e => match e with | .inl e => G.target e | .inr _ => b

theorem connected_old (G : Graph.{u}) (a b : G.Vertex) {v w : G.Vertex}
    (h : Connected G v w) : Connected (addEdge G a b) v w := by
  induction h with
  | refl v => exact Connected.refl (G := addEdge G a b) v
  | edge e => exact Connected.edge (G := addEdge G a b) (Sum.inl e)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

def componentMap (G : Graph.{u}) (a b : G.Vertex) : Component G → Component (addEdge G a b) :=
  fun q => Quotient.liftOn q (component (addEdge G a b))
    (fun _ _ h => Quotient.sound (connected_old G a b h))

theorem component_map_surjective (G : Graph.{u}) (a b : G.Vertex)
    (q : Component (addEdge G a b)) : ∃ p, componentMap G a b p = q := by
  induction q using Quotient.inductionOn with
  | _ v => exact ⟨component G v, rfl⟩

theorem connected_added_iff (G : Graph.{u}) (a b : G.Vertex) (hab : Connected G a b)
    (v w : G.Vertex) : Connected (addEdge G a b) v w ↔ Connected G v w := by
  constructor
  · intro h
    induction h using Connected.rec (G := addEdge G a b) with
    | refl v => exact Connected.refl (G := G) v
    | edge e =>
      cases e with
      | inl e => exact Connected.edge (G := G) e
      | inr _ => exact hab
    | symm _ ih => exact .symm ih
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  · exact connected_old G a b

theorem component_map_injective_iff (G : Graph.{u}) (a b : G.Vertex) :
    (∀ p q, componentMap G a b p = componentMap G a b q → p = q) ↔ Connected G a b := by
  constructor
  · intro injective
    have h : componentMap G a b (component G a) = componentMap G a b (component G b) :=
      Quotient.sound (Connected.edge (G := addEdge G a b) (.inr PUnit.unit))
    exact (component_eq_iff G a b).mp (injective _ _ h)
  · intro hab p q h
    induction p, q using Quotient.inductionOn₂ with
    | _ v w =>
      exact Quotient.sound ((connected_added_iff G a b hab v w).mp (Quotient.exact h))

theorem finite_surjection_card_le {n m : Nat} (f : Fin n → Fin m)
    (onto : ∀ j, ∃ i, f i = j) : m ≤ n := by
  classical
  let g : Fin m → Fin n := fun j => Classical.choose (onto j)
  have hg : ∀ j, f (g j) = j := fun j => Classical.choose_spec (onto j)
  apply finite_injection_card_le g
  intro j k h
  rw [← hg j, ← hg k, h]

/-- A collision in a finite surjection forces a strictly smaller target. -/
theorem finite_collision_card_lt {n m : Nat} (f : Fin n → Fin m)
    (onto : ∀ j, ∃ i, f i = j) (a b : Fin n) (distinct : a ≠ b)
    (collision : f a = f b) : m < n := by
  classical
  let g : Fin m → Fin n := fun j => Classical.choose (onto j)
  have hg : ∀ j, f (g j) = j := fun j => Classical.choose_spec (onto j)
  have injective : ∀ j k, g j = g k → j = k := by
    intro j k h
    rw [← hg j, ← hg k, h]
  have missing : ∃ z : Fin n, ∀ j, g j ≠ z := by
    by_cases ha : ∃ j, g j = a
    · obtain ⟨j, hj⟩ := ha
      refine ⟨b, ?_⟩
      intro k hk
      have jk : j = k := by rw [← hg j, ← hg k, hj, hk, collision]
      exact distinct (hj.symm.trans ((congrArg g jk).trans hk))
    · exact ⟨a, fun j h => ha ⟨j, h⟩⟩
  obtain ⟨z, hz⟩ := missing
  have nodup : ((List.finRange m).map g).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange m).imp (fun hne heq => hne (injective _ _ heq))
  have extended : (z :: (List.finRange m).map g).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, nodup⟩
    intro h
    obtain ⟨j, _, hj⟩ := List.mem_map.mp h
    exact hz j hj
  have bound := extended.length_le_of_subset (l₂ := List.finRange n)
    (fun _ _ => List.mem_finRange _)
  have hbound : m + 1 ≤ n := by simpa using bound
  omega

structure Enumeration (A : Type u) (n : Nat) where
  number : A → Fin n
  representative : Fin n → A
  left_inverse : ∀ a, representative (number a) = a
  right_inverse : ∀ i, number (representative i) = i

def Enumeration.map {A : Type u} {B : Type v} {n m : Nat}
    (a : Enumeration A n) (b : Enumeration B m) (f : A → B) : Fin n → Fin m :=
  fun i => b.number (f (a.representative i))

theorem enumeration_map_surjective {A : Type u} {B : Type v} {n m : Nat}
    (a : Enumeration A n) (b : Enumeration B m) (f : A → B)
    (onto : ∀ y, ∃ x, f x = y) : ∀ j, ∃ i, a.map b f i = j := by
  intro j
  obtain ⟨x, hx⟩ := onto (b.representative j)
  refine ⟨a.number x, ?_⟩
  change b.number (f (a.representative (a.number x))) = j
  rw [a.left_inverse, hx, b.right_inverse]

theorem enumeration_injection_card_le {A : Type u} {B : Type v} {n m : Nat}
    (a : Enumeration A n) (b : Enumeration B m) (f : A → B)
    (injective : ∀ x y, f x = f y → x = y) : n ≤ m := by
  apply finite_injection_card_le (a.map b f)
  intro i j h
  have h' := congrArg b.representative h
  change b.representative (b.number (f (a.representative i))) =
    b.representative (b.number (f (a.representative j))) at h'
  rw [b.left_inverse, b.left_inverse] at h'
  have h'' := congrArg a.number (injective _ _ h')
  simpa only [a.right_inverse] using h''

theorem enumeration_surjection_card_le {A : Type u} {B : Type v} {n m : Nat}
    (a : Enumeration A n) (b : Enumeration B m) (f : A → B)
    (onto : ∀ y, ∃ x, f x = y) : m ≤ n :=
  finite_surjection_card_le (a.map b f) (enumeration_map_surjective a b f onto)

theorem enumeration_collision_card_lt {A : Type u} {B : Type v} {n m : Nat}
    (a : Enumeration A n) (b : Enumeration B m) (f : A → B)
    (onto : ∀ y, ∃ x, f x = y) (x y : A) (distinct : x ≠ y) (collision : f x = f y) :
    m < n := by
  apply finite_collision_card_lt (a.map b f) (enumeration_map_surjective a b f onto)
    (a.number x) (a.number y)
  · intro h
    apply distinct
    rw [← a.left_inverse x, ← a.left_inverse y, h]
  · change b.number (f (a.representative (a.number x))) =
      b.number (f (a.representative (a.number y)))
    rw [a.left_inverse, a.left_inverse, collision]

theorem component_count_after_edge (G : Graph.{u}) (a b : G.Vertex) {n m : Nat}
    (old : Enumeration (Component G) n) (new : Enumeration (Component (addEdge G a b)) m) :
    m ≤ n ∧ (m = n ↔ Connected G a b) ∧ (m < n ↔ ¬Connected G a b) := by
  have le := enumeration_surjection_card_le old new (componentMap G a b)
    (component_map_surjective G a b)
  have same (hab : Connected G a b) : m = n := Nat.le_antisymm le
    (enumeration_injection_card_le old new (componentMap G a b)
      ((component_map_injective_iff G a b).mpr hab))
  have drops (hab : ¬Connected G a b) : m < n := by
    apply enumeration_collision_card_lt old new (componentMap G a b)
      (component_map_surjective G a b) (component G a) (component G b)
    · intro h
      exact hab ((component_eq_iff G a b).mp h)
    · exact Quotient.sound (Connected.edge (G := addEdge G a b) (.inr PUnit.unit))
  refine ⟨le, ⟨?_, same⟩, ⟨?_, drops⟩⟩
  · intro h
    classical
    by_cases hab : Connected G a b
    · exact hab
    · have d := drops hab
      omega
  · intro h hab
    have eq := same hab
    omega

theorem connected_eq_of_loops (G : Graph.{u}) (loops : ∀ e, G.source e = G.target e)
    {a b : G.Vertex} (h : Connected G a b) : a = b := by
  induction h with
  | refl _ => rfl
  | edge e => exact loops e
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem component_count_maximum (G : Graph.{u}) {n c : Nat}
    (vertices : Enumeration G.Vertex n) (components : Enumeration (Component G) c) :
    c ≤ n ∧ (c = n ↔ ∀ e, G.source e = G.target e) := by
  have onto : ∀ q : Component G, ∃ v, component G v = q := by
    intro q
    induction q using Quotient.inductionOn with
    | _ v => exact ⟨v, rfl⟩
  have le := enumeration_surjection_card_le vertices components (component G) onto
  refine ⟨le, ?_, ?_⟩
  · intro h e
    classical
    by_cases endpoints : G.source e = G.target e
    · exact endpoints
    · have drop := enumeration_collision_card_lt vertices components (component G) onto
        (G.source e) (G.target e) endpoints (Quotient.sound (Connected.edge e))
      omega
  · intro loops
    apply Nat.le_antisymm le
    apply enumeration_injection_card_le vertices components (component G)
    intro a b h
    exact connected_eq_of_loops G loops ((component_eq_iff G a b).mp h)

def graphH1Complex (G : Graph.{u}) : Complex where
  upper := PUnit
  middle := Free G.Edge
  lower := Free G.Vertex
  boundary := AddHom.zero _ _
  differential := GraphHomology.boundary G
  square_zero _ := (GraphHomology.boundary G).map_zero

def loopCycle (G : Graph.{u}) (e : G.Edge) (loop : G.target e = G.source e) :
    Cycle (graphH1Complex G) := ⟨gen e, loop_boundary_zero G e loop⟩

def loopH1Class (G : Graph.{u}) (e : G.Edge) (loop : G.target e = G.source e) :
    Homology (graphH1Complex G) :=
  quotientProjection (boundaryCycle (graphH1Complex G)) (loopCycle G e loop)

/-- With no two-cells, each actual loop edge gives a nonzero integral H1 class. -/
theorem loop_h1_nonzero (G : Graph.{u}) (e : G.Edge) (loop : G.target e = G.source e) :
    loopH1Class G e loop ≠ 0 := by
  intro h
  obtain ⟨b, hb⟩ := (quotient_class_zero_iff (boundaryCycle (graphH1Complex G)) _).mp h
  have bad := congrArg (fun z : Cycle (graphH1Complex G) =>
    extend (fun _ : G.Edge => (1 : Int)) z.val) hb
  change (0 : Int) = 1 at bad
  contradiction

end PreMssn.GraphExtensions

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/GraphHomology.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/GraphHomology.lean`
- sha256: `ca85b02417bf1ce3d0d61ee15bf04c4842f107f69671bed4a35255219bdf0d52`
- words: 1335

```lean
import FreeAbelian

/-! Integral zeroth graph homology is free on the connected components.
Graphs have separately typed vertices and edges; loops and parallel edges are
allowed. Connectivity ignores edge orientation but the chain boundary retains it.
The construction works for arbitrary carriers, including the empty graph.
-/
namespace PreMssn.GraphHomology
open Lean.Grind
open AddCommMonoid AddCommGroup
open Homology FreeAbelian
universe u

structure Graph where
  Vertex : Type u
  Edge : Type u
  source : Edge → Vertex
  target : Edge → Vertex

inductive Connected (G : Graph.{u}) : G.Vertex → G.Vertex → Prop where
  | refl (v) : Connected G v v
  | edge (e) : Connected G (G.source e) (G.target e)
  | symm {v w} : Connected G v w → Connected G w v
  | trans {v w z} : Connected G v w → Connected G w z → Connected G v z

def componentSetoid (G : Graph.{u}) : Setoid G.Vertex where
  r := Connected G
  iseqv := ⟨Connected.refl, Connected.symm, Connected.trans⟩

def Component (G : Graph.{u}) := Quotient (componentSetoid G)
def component (G : Graph.{u}) (v : G.Vertex) : Component G := Quotient.mk _ v

theorem component_eq_iff (G : Graph.{u}) (v w : G.Vertex) :
    component G v = component G w ↔ Connected G v w :=
  ⟨fun h => Quotient.exact (s := componentSetoid G) h,
   fun h => Quotient.sound (s := componentSetoid G) h⟩

def boundary (G : Graph.{u}) : AddHom (Free G.Edge) (Free G.Vertex) :=
  extend (fun e => gen (G.target e) - gen (G.source e))

theorem boundary_gen (G : Graph.{u}) (e : G.Edge) :
    boundary G (gen e) = gen (G.target e) - gen (G.source e) := rfl

theorem loop_boundary_zero (G : Graph.{u}) (e : G.Edge)
    (loop : G.target e = G.source e) : boundary G (gen e) = 0 := by
  rw [boundary_gen, loop, sub_self]

abbrev H0 (G : Graph.{u}) := ImageQuotient (boundary G)
def vertexClass (G : Graph.{u}) (v : G.Vertex) : H0 G :=
  quotientProjection (boundary G) (gen v)

theorem vertexClass_connected (G : Graph.{u}) {v w : G.Vertex}
    (h : Connected G v w) : vertexClass G v = vertexClass G w := by
  induction h with
  | refl => rfl
  | edge e =>
    have hz : quotientProjection (boundary G) (boundary G (gen e)) = 0 :=
      (quotient_class_zero_iff (boundary G) _).mpr ⟨gen e, rfl⟩
    rw [boundary_gen, (quotientProjection (boundary G)).map_sub] at hz
    exact (sub_eq_zero_iff.mp hz).symm
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def componentClass (G : Graph.{u}) : Component G → H0 G := fun c =>
  Quotient.liftOn c (vertexClass G) (fun _ _ h => vertexClass_connected G h)

def componentProjection (G : Graph.{u}) : AddHom (Free G.Vertex) (Free (Component G)) :=
  FreeAbelian.map (component G)

theorem componentProjection_boundary (G : Graph.{u}) (b : Free G.Edge) :
    componentProjection G (boundary G b) = 0 := by
  apply hom_ext ((componentProjection G).comp (boundary G))
    (AddHom.zero (Free G.Edge) (Free (Component G))) _ b
  intro e
  change componentProjection G (boundary G (gen e)) = 0
  rw [boundary_gen, (componentProjection G).map_sub]
  change gen (component G (G.target e)) - gen (component G (G.source e)) = 0
  rw [(component_eq_iff G _ _).mpr (Connected.edge e), sub_self]

def toComponents (G : Graph.{u}) : AddHom (H0 G) (Free (Component G)) :=
  quotientDescend (boundary G) (componentProjection G) (componentProjection_boundary G)

def fromComponents (G : Graph.{u}) : AddHom (Free (Component G)) (H0 G) :=
  extend (componentClass G)

theorem from_to_vertex (G : Graph.{u}) (v : G.Vertex) :
    fromComponents G (toComponents G (vertexClass G v)) = vertexClass G v := rfl

theorem from_to (G : Graph.{u}) (q : H0 G) :
    fromComponents G (toComponents G q) = q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    exact hom_ext
      ((fromComponents G).comp ((toComponents G).comp (quotientProjection (boundary G))))
      (quotientProjection (boundary G)) (from_to_vertex G) x

theorem to_from (G : Graph.{u}) (q : Free (Component G)) :
    toComponents G (fromComponents G q) = q := by
  apply hom_ext ((toComponents G).comp (fromComponents G)) (AddHom.identity _) _ q
  intro c
  induction c using Quotient.inductionOn with
  | _ v => rfl

/-- The integral boundary quotient is isomorphic to the free abelian group
on the actual orientation-forgetting connected-component quotient. -/
def h0ComponentIso (G : Graph.{u}) : AddIso (H0 G) (Free (Component G)) where
  forward := toComponents G
  backward := fromComponents G
  left_inverse := from_to G
  right_inverse := to_from G

theorem vertex_class_eq_iff_connected (G : Graph.{u}) (v w : G.Vertex) :
    vertexClass G v = vertexClass G w ↔ Connected G v w := by
  constructor
  · intro h
    have hgen : gen (component G v) = gen (component G w) := congrArg (toComponents G) h
    classical
    let distinguish : Component G → Int := fun c => if c = component G v then 1 else 0
    have heq := congrArg (extend distinguish) hgen
    change distinguish (component G v) = distinguish (component G w) at heq
    have hc : component G w = component G v := by
      by_cases hn : component G w = component G v
      · exact hn
      · simp [distinguish, hn] at heq
    exact (component_eq_iff G v w).mp hc.symm
  · exact vertexClass_connected G

instance punitGroup : AddCommGroup PUnit where
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  sub _ _ := PUnit.unit
  add_zero _ := Subsingleton.elim _ _
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  neg_add_cancel _ := rfl
  sub_eq_add_neg _ _ := rfl

/-- The degree-zero chain fragment of the graph, with zero outgoing group. -/
def complex (G : Graph.{u}) : Complex where
  upper := Free G.Edge
  middle := Free G.Vertex
  lower := PUnit
  boundary := boundary G
  differential := AddHom.zero _ _
  square_zero _ := rfl

def asCycle (G : Graph.{u}) : AddHom (Free G.Vertex) (Cycle (complex G)) where
  toFun x := ⟨x, rfl⟩
  map_zero := rfl
  map_add _ _ := rfl

def cycleValue (G : Graph.{u}) : AddHom (Cycle (complex G)) (Free G.Vertex) where
  toFun x := x.val
  map_zero := rfl
  map_add _ _ := rfl

def toH0 (G : Graph.{u}) : AddHom (Homology (complex G)) (H0 G) :=
  quotientDescend (boundaryCycle (complex G))
    ((quotientProjection (boundary G)).comp (cycleValue G)) (by
      intro b
      exact (quotient_class_zero_iff (boundary G) _).mpr ⟨b, rfl⟩)

def fromH0 (G : Graph.{u}) : AddHom (H0 G) (Homology (complex G)) :=
  quotientDescend (boundary G)
    ((quotientProjection (boundaryCycle (complex G))).comp (asCycle G)) (by
      intro b
      exact (quotient_class_zero_iff (boundaryCycle (complex G)) _).mpr ⟨b, rfl⟩)

/-- Identifies the graph presentation quotient with the previously constructed
kernel/image homology group, not merely a group named H0. -/
def homologyH0Iso (G : Graph.{u}) : AddIso (Homology (complex G)) (H0 G) where
  forward := toH0 G
  backward := fromH0 G
  left_inverse q := by
    induction q using Quotient.inductionOn with
    | _ z =>
      apply congrArg (quotientProjection (boundaryCycle (complex G)))
      exact Subtype.ext rfl
  right_inverse q := by
    induction q using Quotient.inductionOn with
    | _ x => rfl

end PreMssn.GraphHomology

namespace PreMssn.GraphHomology.Finite

/-- A finite closure calculation for the bounded runtime replay. Its comparison
with the other runtimes is tested separately from the carrier-general theorem. -/
def adjacent (endpoints : List Int) (a b : Nat) : Bool :=
  (List.range (endpoints.length / 2)).any fun k =>
    let s := endpoints.getD (2*k) 0
    let t := endpoints.getD (2*k+1) 0
    (s == (a : Int) && t == (b : Int)) || (s == (b : Int) && t == (a : Int))

def reach (n : Nat) (endpoints : List Int) (v : Nat) : Nat → List Nat
  | 0 => [v]
  | k+1 =>
    let old := reach n endpoints v k
    (List.range n).filter fun w => old.any fun x => x == w || adjacent endpoints x w

def root (n : Nat) (endpoints : List Int) (v : Nat) : Nat :=
  (reach n endpoints v n).foldl Nat.min v

def componentTotals (n : Nat) (endpoints coefficients : List Int) : List Int :=
  ((List.range n).filter (fun v => root n endpoints v == v)).flatMap fun (v : Nat) =>
    [(v : Int), ((List.range n).map fun w =>
      if root n endpoints w == v then coefficients.getD w 0 else 0).sum]

end PreMssn.GraphHomology.Finite

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/GraphRetraction.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/GraphRetraction.lean`
- sha256: `1aa00b2c56759a7accfe7a14581679cf825016b50b370faaf3d92cf8da79e6bc`
- words: 850

```lean
import UnionComponents

/-! An added graph edge admits a chain retraction fixing every old zero-chain
if and only if its endpoints were already connected. The positive direction
constructs an integral path chain; the negative direction uses actual homology. -/
namespace PreMssn.GraphRetraction
open GraphHomology GraphExtensions Homology FreeAbelian
open Lean.Grind AddCommMonoid AddCommGroup
universe u

theorem path_chain (G : Graph.{u}) {a b : G.Vertex} (h : Connected G a b) :
    ∃ z : Free G.Edge, boundary G z = gen b - gen a := by
  induction h with
  | refl v => exact ⟨0, by rw [(boundary G).map_zero, sub_self]⟩
  | edge e => exact ⟨gen e, boundary_gen G e⟩
  | symm h ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨-z, ?_⟩
    rw [(boundary G).map_neg, hz, neg_sub]
  | @trans a b c h₁ h₂ ih₁ ih₂ =>
    obtain ⟨z,hz⟩ := ih₁
    obtain ⟨w,hw⟩ := ih₂
    refine ⟨z+w, ?_⟩
    rw [(boundary G).map_add, hz, hw]
    simp only [sub_eq_add_neg]
    rw [add_comm (gen b + -gen a) (gen c + -gen b),
      add_assoc (gen c) (-gen b), ← add_assoc (-gen b) (gen b),
      neg_add_cancel, zero_add]

def edgeInclusion (G : Graph.{u}) : AddHom (Free G.Edge) (Free (Sum G.Edge PUnit)) :=
  FreeAbelian.map Sum.inl

theorem inclusion_boundary (G : Graph.{u}) (a b : G.Vertex) (z : Free G.Edge) :
    boundary (addEdge G a b) (edgeInclusion G z) = boundary G z := by
  apply hom_ext ((boundary (addEdge G a b)).comp (edgeInclusion G)) (boundary G) _ z
  intro e
  change boundary (addEdge G a b) (gen (.inl e)) = boundary G (gen e)
  rfl

def inclusion (G : Graph.{u}) (a b : G.Vertex) :
    Morphism (complex G) (complex (addEdge G a b)) where
  upper := edgeInclusion G
  middle := AddHom.identity _
  lower := AddHom.identity _
  boundary_commutes z := (inclusion_boundary G a b z).symm
  differential_commutes _ := rfl

def vertexHomology (G : Graph.{u}) (a : G.Vertex) : Homology (complex G) :=
  quotientProjection (boundaryCycle (complex G)) (asCycle G (gen a))

theorem vertex_homology_eq_iff (G : Graph.{u}) (a b : G.Vertex) :
    vertexHomology G a = vertexHomology G b ↔ Connected G a b := by
  constructor
  · intro h
    exact (vertex_class_eq_iff_connected G a b).mp (congrArg (toH0 G) h)
  · intro h
    exact congrArg (fromH0 G) ((vertex_class_eq_iff_connected G a b).mpr h)

theorem inclusion_vertex (G : Graph.{u}) (a b v : G.Vertex) :
    homologyMap (inclusion G a b) (vertexHomology G v) =
      vertexHomology (addEdge G a b) v := rfl

def edgeRetraction (G : Graph.{u}) (z : Free G.Edge) :
    AddHom (Free (Sum G.Edge PUnit)) (Free G.Edge) :=
  extend (fun e => match e with | .inl e => gen e | .inr _ => z)

theorem retraction_boundary (G : Graph.{u}) (a b : G.Vertex) (z : Free G.Edge)
    (hz : boundary G z = gen b-gen a) (w : Free (Sum G.Edge PUnit)) :
    boundary G (edgeRetraction G z w) = boundary (addEdge G a b) w := by
  apply hom_ext ((boundary G).comp (edgeRetraction G z)) (boundary (addEdge G a b)) _ w
  intro e
  cases e with
  | inl e =>
    change boundary G (gen e) = boundary (addEdge G a b) (gen (.inl e))
    rfl
  | inr _ => exact hz

def retraction (G : Graph.{u}) (a b : G.Vertex) (z : Free G.Edge)
    (hz : boundary G z = gen b-gen a) :
    Morphism (complex (addEdge G a b)) (complex G) where
  upper := edgeRetraction G z
  middle := AddHom.identity _
  lower := AddHom.identity _
  boundary_commutes w := (retraction_boundary G a b z hz w).symm
  differential_commutes _ := rfl

/-- This equivalence gives both a constructive repair when the endpoints were
connected and an obstruction when the edge merges two old components. -/
theorem middle_retraction_iff_connected (G : Graph.{u}) (a b : G.Vertex) :
    (∃ r : Morphism (complex (addEdge G a b)) (complex G),
      ∀ z, r.middle ((inclusion G a b).middle z) = z) ↔ Connected G a b := by
  constructor
  · rintro ⟨r, fixes⟩
    apply (vertex_homology_eq_iff G a b).mp
    apply induced_homology_injective (inclusion G a b) r fixes
    rw [inclusion_vertex, inclusion_vertex]
    exact (vertex_homology_eq_iff (addEdge G a b) a b).mpr
      (Connected.edge (G := addEdge G a b) (.inr PUnit.unit))
  · intro h
    obtain ⟨z,hz⟩ := path_chain G h
    exact ⟨retraction G a b z hz, fun _ => rfl⟩

theorem edge_retraction_fixes_old (G : Graph.{u}) (z w : Free G.Edge) :
    edgeRetraction G z (edgeInclusion G w) = w :=
  hom_ext ((edgeRetraction G z).comp (edgeInclusion G)) (AddHom.identity _)
    (fun _ => rfl) w

/-- The positive construction fixes all three old chain groups, not merely the
middle group needed for the homology obstruction. -/
theorem chain_retraction_iff_connected (G : Graph.{u}) (a b : G.Vertex) :
    (∃ r : Morphism (complex (addEdge G a b)) (complex G),
      (∀ z, r.middle ((inclusion G a b).middle z) = z) ∧
      (∀ e, r.upper ((inclusion G a b).upper e) = e) ∧
      (∀ l, r.lower ((inclusion G a b).lower l) = l)) ↔ Connected G a b := by
  constructor
  · rintro ⟨r,hm,_,_⟩
    exact (middle_retraction_iff_connected G a b).mp ⟨r,hm⟩
  · intro h
    obtain ⟨z,hz⟩ := path_chain G h
    exact ⟨retraction G a b z hz, (fun _ => rfl), edge_retraction_fixes_old G z, (fun _ => rfl)⟩

end PreMssn.GraphRetraction

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Homology.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Homology.lean`
- sha256: `13d8de140051cd505e7c0b204c030f30fa51b1102cbfc6b58563c92adecb758c`
- words: 1733

```lean
import Paper
import Init.Grind.Module.Basic

/-! Homology groups and induced maps for a fixed-degree chain-complex fragment.
All quotient and group laws are proved from the displayed additive-group laws.
No equivalence relation, induced-map injectivity or homology law is postulated.
-/
namespace PreMssn.Homology
open Lean.Grind
open AddCommMonoid AddCommGroup
universe u v

structure AddHom (A : Type u) (B : Type v) [AddCommGroup A] [AddCommGroup B] where
  toFun : A → B
  map_zero : toFun 0 = 0
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b

instance {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B] :
    CoeFun (AddHom A B) (fun _ => A → B) := ⟨AddHom.toFun⟩

theorem AddHom.map_neg {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom A B) (a : A) : f (-a) = -f a := by
  apply (add_left_inj (f a)).mp
  rw [← f.map_add, neg_add_cancel, f.map_zero, neg_add_cancel]

theorem AddHom.map_sub {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]
    (f : AddHom A B) (a b : A) : f (a - b) = f a - f b := by
  rw [sub_eq_add_neg, f.map_add, f.map_neg, sub_eq_add_neg]

/-- The three consecutive degrees needed to define one homology group. -/
structure Complex where
  upper : Type u
  middle : Type u
  lower : Type u
  [upperGroup : AddCommGroup upper]
  [middleGroup : AddCommGroup middle]
  [lowerGroup : AddCommGroup lower]
  boundary : AddHom upper middle
  differential : AddHom middle lower
  square_zero : ∀ b, differential (boundary b) = 0

attribute [instance] Complex.upperGroup Complex.middleGroup Complex.lowerGroup

def Cycle (C : Complex.{u}) := {z : C.middle // C.differential z = 0}

instance cycleGroup (C : Complex.{u}) : AddCommGroup (Cycle C) where
  zero := ⟨0, C.differential.map_zero⟩
  add x y := ⟨x.val + y.val, by
    rw [C.differential.map_add, x.property, y.property, zero_add]⟩
  neg x := ⟨-x.val, by rw [C.differential.map_neg, x.property, neg_zero]⟩
  sub x y := ⟨x.val - y.val, by
    rw [C.differential.map_sub, x.property, y.property, sub_self]⟩
  add_zero x := Subtype.ext (add_zero x.val)
  add_comm x y := Subtype.ext (add_comm x.val y.val)
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)
  sub_eq_add_neg x y := Subtype.ext (sub_eq_add_neg x.val y.val)

def boundaryCycle (C : Complex.{u}) : AddHom C.upper (Cycle C) where
  toFun b := ⟨C.boundary b, C.square_zero b⟩
  map_zero := Subtype.ext C.boundary.map_zero
  map_add a b := Subtype.ext (C.boundary.map_add a b)

section ImageQuotient
variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : AddHom A B)

/-- Equality modulo the image, expressed without a chosen representative. -/
def ImageRel (x y : B) : Prop := ∃ a, x = y + f a

theorem imageRel_refl (x : B) : ImageRel f x x := by
  refine ⟨0, ?_⟩
  rw [f.map_zero, add_zero]

theorem imageRel_symm {x y : B} (h : ImageRel f x y) : ImageRel f y x := by
  obtain ⟨a, ha⟩ := h
  refine ⟨-a, ?_⟩
  rw [f.map_neg, ha, add_assoc, add_neg_cancel, add_zero]

theorem imageRel_trans {x y z : B} (hxy : ImageRel f x y)
    (hyz : ImageRel f y z) : ImageRel f x z := by
  obtain ⟨a, ha⟩ := hxy
  obtain ⟨b, hb⟩ := hyz
  refine ⟨a + b, ?_⟩
  rw [ha, hb, f.map_add, add_assoc, add_comm (f b) (f a)]

def imageSetoid : Setoid B where
  r := ImageRel f
  iseqv := ⟨imageRel_refl f, fun h => imageRel_symm f h,
    fun h₁ h₂ => imageRel_trans f h₁ h₂⟩

def ImageQuotient := Quotient (imageSetoid f)

theorem imageRel_add {x x' y y' : B} (hx : ImageRel f x x')
    (hy : ImageRel f y y') : ImageRel f (x + y) (x' + y') := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b, ?_⟩
  rw [ha, hb, f.map_add, add_assoc, add_left_comm (f a) y', ← add_assoc]

theorem imageRel_neg {x y : B} (h : ImageRel f x y) : ImageRel f (-x) (-y) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨-a, ?_⟩
  rw [ha, neg_add, f.map_neg]

def quotientZero : ImageQuotient f := Quotient.mk _ 0
def quotientAdd (x y : ImageQuotient f) : ImageQuotient f :=
  Quotient.liftOn₂ x y (fun a b => Quotient.mk _ (a + b))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound (imageRel_add f h₁ h₂))
def quotientNeg (x : ImageQuotient f) : ImageQuotient f :=
  Quotient.liftOn x (fun a => Quotient.mk _ (-a))
    (fun _ _ h => Quotient.sound (imageRel_neg f h))
def quotientSub (x y : ImageQuotient f) : ImageQuotient f :=
  quotientAdd f x (quotientNeg f y)

instance quotientGroup : AddCommGroup (ImageQuotient f) where
  zero := quotientZero f
  add := quotientAdd f
  neg := quotientNeg f
  sub := quotientSub f
  add_zero x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (add_zero a)
  add_comm x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ a b => exact congrArg (Quotient.mk _) (add_comm a b)
  add_assoc x y z := by
    induction x, y, z using Quotient.inductionOn₃ with
    | _ a b c => exact congrArg (Quotient.mk _) (add_assoc a b c)
  neg_add_cancel x := by
    induction x using Quotient.inductionOn with
    | _ a => exact congrArg (Quotient.mk _) (neg_add_cancel a)
  sub_eq_add_neg _ _ := rfl

def quotientProjection : AddHom B (ImageQuotient f) where
  toFun := Quotient.mk _
  map_zero := rfl
  map_add _ _ := rfl

theorem quotient_class_eq_iff (x y : B) :
    quotientProjection f x = quotientProjection f y ↔ ImageRel f x y :=
  ⟨fun h => Quotient.exact (s := imageSetoid f) h,
   fun h => Quotient.sound (s := imageSetoid f) h⟩

theorem quotient_class_zero_iff (x : B) :
    quotientProjection f x = 0 ↔ ∃ a, f a = x := by
  rw [show (0 : ImageQuotient f) = quotientProjection f 0 from rfl,
    quotient_class_eq_iff]
  constructor
  · rintro ⟨a, ha⟩
    have ha' : x = f a := by simpa only [zero_add] using ha
    exact ⟨a, ha'.symm⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha, zero_add]⟩
end ImageQuotient

abbrev Homology (C : Complex.{u}) := ImageQuotient (boundaryCycle C)

structure Morphism (C D : Complex.{u}) where
  upper : AddHom C.upper D.upper
  middle : AddHom C.middle D.middle
  lower : AddHom C.lower D.lower
  boundary_commutes : ∀ b, middle (C.boundary b) = D.boundary (upper b)
  differential_commutes : ∀ z, lower (C.differential z) = D.differential (middle z)

def cycleMap {C D : Complex.{u}} (i : Morphism C D) : AddHom (Cycle C) (Cycle D) where
  toFun z := ⟨i.middle z.val, by
    rw [← i.differential_commutes, z.property, i.lower.map_zero]⟩
  map_zero := Subtype.ext i.middle.map_zero
  map_add x y := Subtype.ext (i.middle.map_add x.val y.val)

theorem cycleMap_boundary {C D : Complex.{u}} (i : Morphism C D) (b : C.upper) :
    cycleMap i (boundaryCycle C b) = boundaryCycle D (i.upper b) :=
  Subtype.ext (i.boundary_commutes b)

theorem cycleMap_respects_classes {C D : Complex.{u}} (i : Morphism C D)
    {x y : Cycle C} (h : ImageRel (boundaryCycle C) x y) :
    ImageRel (boundaryCycle D) (cycleMap i x) (cycleMap i y) := by
  obtain ⟨b, hb⟩ := h
  refine ⟨i.upper b, ?_⟩
  rw [hb, (cycleMap i).map_add, cycleMap_boundary]

def homologyMap {C D : Complex.{u}} (i : Morphism C D) :
    AddHom (Homology C) (Homology D) where
  toFun q := Quotient.liftOn q
    (fun z => quotientProjection (boundaryCycle D) (cycleMap i z))
    (fun _ _ h => Quotient.sound (cycleMap_respects_classes i h))
  map_zero := by
    change quotientProjection (boundaryCycle D) (cycleMap i 0) = 0
    rw [(cycleMap i).map_zero]
    rfl
  map_add x y := by
    induction x, y using Quotient.inductionOn₂ with
    | _ a b =>
      change quotientProjection (boundaryCycle D) (cycleMap i (a + b)) =
        quotientProjection (boundaryCycle D) (cycleMap i a + cycleMap i b)
      rw [(cycleMap i).map_add]

theorem induced_homology_retraction {C D : Complex.{u}}
    (i : Morphism C D) (r : Morphism D C)
    (fixes : ∀ z, r.middle (i.middle z) = z) (q : Homology C) :
    homologyMap r (homologyMap i q) = q := by
  induction q using Quotient.inductionOn with
  | _ z =>
    change Quotient.mk (imageSetoid (boundaryCycle C))
      (cycleMap r (cycleMap i z)) = Quotient.mk _ z
    apply congrArg (Quotient.mk _)
    exact Subtype.ext (fixes z.val)

/-- The induced homology homomorphism of a split chain map is injective. -/
theorem induced_homology_injective {C D : Complex.{u}}
    (i : Morphism C D) (r : Morphism D C)
    (fixes : ∀ z, r.middle (i.middle z) = z)
    (x y : Homology C) (h : homologyMap i x = homologyMap i y) : x = y := by
  have back := congrArg (homologyMap r) h
  simpa only [induced_homology_retraction i r fixes] using back

/-- An integral complex with middle homology Z modulo the image of k ↦ m*k. -/
def integerComplex (m : Int) : Complex where
  upper := Int
  middle := Int
  lower := Int
  boundary := {
    toFun := fun k => m * k
    map_zero := Int.mul_zero m
    map_add := fun a b => Int.mul_add m a b
  }
  differential := {
    toFun := fun _ => 0
    map_zero := rfl
    map_add := fun _ _ => rfl
  }
  square_zero _ := rfl

def integerCycle (m n : Int) : Cycle (integerComplex m) := ⟨n, rfl⟩
def integerClass (m n : Int) : Homology (integerComplex m) :=
  quotientProjection (boundaryCycle (integerComplex m)) (integerCycle m n)

theorem integer_class_eq_iff (m n p : Int) :
    integerClass m n = integerClass m p ↔ ∃ k, n = p + m*k := by
  unfold integerClass
  rw [quotient_class_eq_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩

theorem integer_class_zero_iff (m n : Int) :
    integerClass m n = 0 ↔ ∃ k, m*k = n := by
  unfold integerClass
  rw [quotient_class_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, Subtype.ext hk⟩

/-- Lean's Euclidean remainder is nonnegative for either sign of modulus;
at modulus zero it returns the original integer. -/
def integerRepresentative (m n : Int) : Int := n % m

theorem integer_representative_classifies (m n p : Int) :
    integerClass m n = integerClass m p ↔
      integerRepresentative m n = integerRepresentative m p := by
  rw [integer_class_eq_iff]
  unfold integerRepresentative
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

theorem integral_two_torsion_nonzero : integerClass 2 1 ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (integer_class_zero_iff 2 1).mp h
  omega

theorem integral_two_torsion_doubles_to_zero :
    integerClass 2 1 + integerClass 2 1 = 0 := by
  change integerClass 2 2 = 0
  rw [integer_class_zero_iff]
  exact ⟨1, rfl⟩

end PreMssn.Homology

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/IntegerAction.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/IntegerAction.lean`
- sha256: `c1d4bc146081e2e859f384c5c37291425553b8405dfa8cb49bae34abc507bac5`
- words: 757

```lean
import FreeAbelian

/-! Canonical integer multiples in an arbitrary additive abelian group.
This supplies the constructive coefficient operations needed for explicit
finite coordinates of the free abelian group; no scalar-action law is assumed. -/
namespace PreMssn.IntegerAction
open Lean.Grind
open AddCommMonoid AddCommGroup
open Homology
universe u v

def multiple {M : Type u} [AddCommGroup M] (k : Int) (a : M) : M :=
  match k with
  | .ofNat n => nsmulRec n a
  | .negSucc n => -(nsmulRec (n+1) a)

theorem multiple_zero {M : Type u} [AddCommGroup M] (a : M) : multiple 0 a = 0 := rfl
theorem multiple_one {M : Type u} [AddCommGroup M] (a : M) : multiple 1 a = a :=
  zero_add a

theorem multiple_succ {M : Type u} [AddCommGroup M] (k : Int) (a : M) :
    multiple (k+1) a = multiple k a + a := by
  cases k with
  | ofNat n =>
    rw [show Int.ofNat n + 1 = Int.ofNat (n+1) from rfl]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change (0 : M) = -(0 + a) + a
      rw [zero_add, neg_add_cancel]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n from by omega]
      change -(nsmulRec (n+1) a) = -(nsmulRec (n+1) a + a) + a
      rw [neg_add, add_assoc, neg_add_cancel, add_zero]

theorem multiple_pred {M : Type u} [AddCommGroup M] (k : Int) (a : M) :
    multiple (k-1) a = multiple k a - a := by
  apply (add_left_inj a).mp
  rw [← multiple_succ, show k-1+1 = k from by omega, sub_add_cancel]

theorem integer_induction {P : Int → Prop} (zero : P 0)
    (succ : ∀ k, P k → P (k+1)) (pred : ∀ k, P k → P (k-1)) (k : Int) : P k := by
  cases k with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ n ih =>
      have h := succ (Int.ofNat n) ih
      exact (show Int.ofNat n + 1 = Int.ofNat (n+1) from rfl) ▸ h
  | negSucc n =>
    induction n with
    | zero => exact pred 0 zero
    | succ n ih =>
      have h := pred (Int.negSucc n) ih
      simpa only [show Int.negSucc n - 1 = Int.negSucc (n+1) from by omega] using h

theorem multiple_add {M : Type u} [AddCommGroup M] (k j : Int) (a : M) :
    multiple (k+j) a = multiple k a + multiple j a := by
  apply integer_induction (P := fun k => multiple (k+j) a = multiple k a + multiple j a)
  · rw [Int.zero_add, multiple_zero, zero_add]
  · intro k ih
    rw [show k+1+j = (k+j)+1 from by omega, multiple_succ, ih, multiple_succ]
    rw [add_assoc, add_comm (multiple j a) a, ← add_assoc]
  · intro k ih
    rw [show k-1+j = (k+j)-1 from by omega, multiple_pred, ih, multiple_pred]
    simp only [sub_eq_add_neg]
    rw [add_assoc, add_comm (multiple j a) (-a), ← add_assoc]

def fromInteger {M : Type u} [AddCommGroup M] (a : M) : AddHom Int M where
  toFun k := multiple k a
  map_zero := rfl
  map_add k j := multiple_add k j a

theorem hom_nsmul {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (f : AddHom M N) (n : Nat) (a : M) : f (nsmulRec n a) = nsmulRec n (f a) := by
  induction n with
  | zero => exact f.map_zero
  | succ n ih =>
    change f (nsmulRec n a + a) = nsmulRec n (f a) + f a
    rw [f.map_add, ih]

theorem hom_multiple {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    (f : AddHom M N) (k : Int) (a : M) : f (multiple k a) = multiple k (f a) := by
  cases k with
  | ofNat n => exact hom_nsmul f n a
  | negSucc n =>
    change f (-nsmulRec (n+1) a) = -nsmulRec (n+1) (f a)
    rw [f.map_neg, hom_nsmul]

theorem nsmul_integer (n : Nat) (a : Int) : nsmulRec n a = (n : Int) * a := by
  induction n with
  | zero => simp [nsmulRec]
  | succ n ih =>
    change nsmulRec n a + a = ((n+1 : Nat) : Int) * a
    rw [ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]

theorem multiple_integer (k a : Int) : multiple k a = k * a := by
  cases k with
  | ofNat n => exact nsmul_integer n a
  | negSucc n =>
    change -nsmulRec (n+1) a = Int.negSucc n * a
    rw [nsmul_integer, show Int.negSucc n = -((n+1 : Nat) : Int) from rfl, Int.neg_mul]

end PreMssn.IntegerAction

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/lakefile.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/lakefile.lean`
- sha256: `f3602873cd4d3dc2bbe97b986ed94d0797fbb8e6823c62ed583543eac6ab327f`
- words: 51

```lean
import Lake
open Lake DSL
package pre_genesis_to_mssn where
  version := v!"1.0.0"
@[default_target]
lean_lib Paper where
  srcDir := "."
  roots := #[`Paper, `Homology, `FreeAbelian, `FreeGroup, `FreeWord, `WedgeHomology, `IntegerAction, `FiniteCoordinates, `GraphHomology, `GraphExtensions, `UnionComponents, `GraphRetraction, `TriangleHomology, `TriangleDegree, `Cochain, `ChainHomotopy, `Observation, `DiscreteCategory, `BellPair, `BellMixture, `WordRecovery, `Replay, `SnSyntax, `SnCarrier, `SnTheorems, `MssnSyntax, `MssnObstructionDetector,
    `MssnFiniteAlgebra, `MssnSimplicialGauge, `MssnSmithNormalForm, `MssnQuantumTransfer]

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnFiniteAlgebra.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnFiniteAlgebra.lean`
- sha256: `296ea3c70dc345ed9110b60cb24e251da6aef28b3b7ddbc30f0681d60f124d7c`
- words: 722

```lean
/-! Finite integer signed-pair and matrix identities.
AuthorityEffect: None. No physical model or coherence theorem is certified. -/
namespace MssnFiniteAlgebra

-- =========================================================================
-- 2. Finite signed-pair cancellation
-- =========================================================================

/-- Discrete signed path configuration with exact integer action and fermion sign. -/
structure SignedConfig where
  id : Nat
  action : Nat
  sign : Int
  deriving Repr, DecidableEq

/-- Theorem: When two configurations form an exact sign-reversing pair (sign' = -sign),
    their contributions to the path sum cancel identically to zero. -/
theorem involution_pair_sum_cancels (c1 c2 : SignedConfig) (_h_action : c1.action = c2.action) (h_sign : c2.sign = -c1.sign) :
    c1.sign + c2.sign = 0 := by
  omega

/-- An involution pairing between two signed configurations. -/
structure InvolutionPair where
  c1 : SignedConfig
  c2 : SignedConfig
  action_eq : c1.action = c2.action
  sign_rev : c2.sign = -c1.sign

/-- Net sign contribution of any valid involution pair is identically zero. -/
theorem involution_pair_net_sign (pair : InvolutionPair) :
    pair.c1.sign + pair.c2.sign = 0 := by
  rw [pair.sign_rev]
  omega

-- =========================================================================
-- 3. Finite matrix commutators
-- =========================================================================

/-- Exact 2x2 matrix over Int. -/
structure Mat2x2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int
  deriving Repr, DecidableEq

def Mat2x2.zero : Mat2x2 := ⟨0, 0, 0, 0⟩
def Mat2x2.one : Mat2x2 := ⟨1, 0, 0, 1⟩

def Mat2x2.add (A B : Mat2x2) : Mat2x2 :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

def Mat2x2.sub (A B : Mat2x2) : Mat2x2 :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

def Mat2x2.mul (A B : Mat2x2) : Mat2x2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

instance : Add Mat2x2 := ⟨Mat2x2.add⟩
instance : Sub Mat2x2 := ⟨Mat2x2.sub⟩
instance : Mul Mat2x2 := ⟨Mat2x2.mul⟩

/-- Matrix commutator bracket: [A, B] = A * B - B * A. -/
def bracket (A B : Mat2x2) : Mat2x2 :=
  A * B - B * A

/-- Evaluates the Lie algebra Jacobi sum: [A, [B, C]] + [B, [C, A]] + [C, [A, B]]. -/
def jacobiSum (A B C : Mat2x2) : Mat2x2 :=
  bracket A (bracket B C) + bracket B (bracket C A) + bracket C (bracket A B)

/-- Exact matrix trace: Tr(A) = A.a11 + A.a22. -/
def Mat2x2.trace (A : Mat2x2) : Int :=
  A.a11 + A.a22

/-- Theorem: Matrix commutator trace is identically zero: Tr([A, B]) = 0.
    Follows from trace cyclicity: Tr(AB) = Tr(BA). -/
theorem mat2x2_trace_commutator_zero (A B : Mat2x2) :
    (bracket A B).trace = 0 := by
  change (A.a11 * B.a11 + A.a12 * B.a21 - (B.a11 * A.a11 + B.a12 * A.a21)) +
         (A.a21 * B.a12 + A.a22 * B.a22 - (B.a21 * A.a12 + B.a22 * A.a22)) = 0
  rw [Int.mul_comm B.a11 A.a11, Int.mul_comm B.a12 A.a21, Int.mul_comm B.a21 A.a12, Int.mul_comm B.a22 A.a22]
  omega

/-- Theorem: Heisenberg commutation relation [A, B] = c * I is algebraically obstructed for c ≠ 0
    on finite matrices, certified by trace cyclicity: if [A, B] = c * I, then 2 * c = 0. -/
theorem heisenberg_trace_obstruction (A B : Mat2x2) (c : Int)
    (h : bracket A B = ⟨c, 0, 0, c⟩) : 2 * c = 0 := by
  have h_tr : (bracket A B).trace = 0 := mat2x2_trace_commutator_zero A B
  have h_c : (bracket A B).trace = 2 * c := by
    rw [h]
    dsimp [Mat2x2.trace]
    omega
  omega

def matX : Mat2x2 := ⟨0, 1, 1, 0⟩
def matY : Mat2x2 := ⟨0, -1, 1, 0⟩
def matZ : Mat2x2 := ⟨1, 0, 0, -1⟩

theorem discrete_matrices_do_not_commute :
    bracket matX matY ≠ Mat2x2.zero := by
  dsimp [bracket, matX, matY, Mat2x2.mul, Mat2x2.sub, Mat2x2.zero]
  decide

/-- Mechanical confirmation: Pauli generator basis satisfies the Lie algebra Jacobi identity. -/
theorem pauli_basis_jacobi_identity :
    jacobiSum matX matY matZ = Mat2x2.zero := by
  dsimp [jacobiSum, bracket, matX, matY, matZ, Mat2x2.mul, Mat2x2.sub, Mat2x2.add, Mat2x2.zero]
  decide

/-- A swap matrix; this involution is not a Mac Lane pentagon.
    In the integer matrix representation, F = [[0, 1], [1, 0]] satisfies F^2 = I. -/
def anyonInvolutionF : Mat2x2 := ⟨0, 1, 1, 0⟩

theorem anyon_involution_f_squared_is_identity :
    anyonInvolutionF * anyonInvolutionF = Mat2x2.one := by
  dsimp [anyonInvolutionF, Mat2x2.mul, Mat2x2.one]
  decide


end MssnFiniteAlgebra

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnObstructionDetector.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnObstructionDetector.lean`
- sha256: `3073ebc1a8d942c18771db71541b8f957f2342df809e058f959118ee330ff635`
- words: 870

```lean
/-!
# Finite obstruction predicates and a cycle-circulation example

AuthorityEffect: None. GenesisEffect: None.
The four-gate result factors the Boolean predicate defined here. Its observation
columns are supplied lists, not a checked partition or the full Genesis passage
state. The cycle calculation proves non-exactness relative to the displayed d0.
The final candidate predicate consumes a supplied Boolean; it verifies neither
that a proposed edit resolves an obstruction nor that the edit is authorized.
-/

namespace MssnObstruction

/-- State of the primitive passage evaluator tracking witness pairs,
    protected demand pairs, and declared observation equivalence classes. -/
structure PState where
  wit : List (Nat × Nat)
  prot : List (Nat × Nat)
  obs : Option (List (List Nat))
deriving DecidableEq, Repr

/-- Auxiliary check: whether two elements share the same observation column. -/
def zeroP (cols : List (List Nat)) (i j : Nat) : Bool :=
  cols.any (fun c => c.contains i && c.contains j)

/-- Gate 1: The pair (i, j) is retained in the witness store. -/
def retainedP (s : PState) (i j : Nat) : Bool :=
  (s.wit.contains (i, j))

/-- Gate 2: The pair (i, j) carries a protected demand. -/
def protectedP (s : PState) (i j : Nat) : Bool :=
  (s.prot.contains (i, j))

/-- Gate 3: An observation is formally declared (not pre-observational). -/
def declaredP (s : PState) : Bool :=
  match s.obs with
  | none => false
  | some _ => true

/-- Gate 4: The declared observation does not separate the pair (vacuously true if undeclared). -/
def zeroDeclP (s : PState) (i j : Nat) : Bool :=
  match s.obs with
  | none => true
  | some cols => zeroP cols i j

/-- The Active Obstruction Detector (`obstP`):
    Active measurement of unbridged structural demand pressure. -/
def obstP (s : PState) (i j : Nat) : Bool :=
  retainedP s i j && protectedP s i j &&
    (match s.obs with
     | none => false
     | some cols => zeroP cols i j)

/-- **Theorem 1: The Four-Gate Factorization.**
    Active obstruction is identical to the conjunction of all four total gates. -/
theorem obstP_factors (s : PState) (i j : Nat) :
    obstP s i j = (retainedP s i j && protectedP s i j && declaredP s && zeroDeclP s i j) := by
  unfold obstP retainedP protectedP declaredP zeroDeclP
  cases s.obs with
  | none => simp
  | some cols => simp

/-- **Theorem 2: Sufficiency of the Four Gates.** -/
theorem obst_of_gates (s : PState) (i j : Nat)
    (h1 : retainedP s i j = true)
    (h2 : protectedP s i j = true)
    (h3 : declaredP s = true)
    (h4 : zeroDeclP s i j = true) :
    obstP s i j = true := by
  rw [obstP_factors, h1, h2, h3, h4]
  rfl

/-- **Fixture: protected observation collision.**
    Two distinct points (0, 1) retained and protected, collapsed under
    a single observation partition, generate an active obstruction. -/
def chasmState : PState :=
  { wit := [(0, 1)], prot := [(0, 1)], obs := some [[0, 1]] }

theorem chasm_0d_obstruction_certified : obstP chasmState 0 1 = true := by
  decide

/-- 1-Dimensional Circulation Functional on a triangle cycle (a -> b -> c -> a).
    Edge 0: a -> b, Edge 1: b -> c, Edge 2: c -> a. -/
def cycleCirculation (x : Int × Int × Int) : Int :=
  x.1 + x.2.1 + x.2.2

/-- Exact boundary coboundary (d0 g) on vertices (g_a, g_b, g_c):
    (d0 g)(a -> b) = g_b - g_a
    (d0 g)(b -> c) = g_c - g_b
    (d0 g)(c -> a) = g_a - g_c -/
def d0_coboundary (g : Int × Int × Int) : Int × Int × Int :=
  (g.2.1 - g.1, g.2.2 - g.2.1, g.1 - g.2.2)

/-- **Theorem 4: Exact Circulation Vanishing on Coboundaries.**
    For any scalar potential g, the circulation functional along a closed cycle vanishes identically. -/
theorem cycle_circulation_coboundary_vanishes (g : Int × Int × Int) :
    cycleCirculation (d0_coboundary g) = 0 := by
  rcases g with ⟨ga, gb, gc⟩
  unfold cycleCirculation d0_coboundary
  simp
  omega


/-- **Theorem 5: Magnetic/Gauge Flux Obstruction (Levels 12 & 18).**
    Edge configuration x = (1, 0, 0) has non-zero circulation I(x) = 1,
    preventing the existence of any global scalar potential g with d0 g = x. -/
theorem circulation_flux_obstruction :
    cycleCirculation (1, 0, 0) = 1 := by
  rfl

theorem no_scalar_potential_for_unit_flux :
    ∀ g : Int × Int × Int, d0_coboundary g ≠ (1, 0, 0) := by
  intro g h
  have h_circ := cycle_circulation_coboundary_vanishes g
  rw [h] at h_circ
  revert h_circ
  decide

/-- Number of obstructed entries in the supplied list; duplicates count again. -/
def activeDemandPressure (s : PState) (pairs : List (Nat × Nat)) : Nat :=
  (pairs.filter (fun (i, j) => obstP s i j)).length

/-- Necessary candidate condition on supplied metadata. This is not an
    implementation of the Genesis lift laws or an authorization decision. -/
def candidateLiftCondition (w_active : Nat) (resolves_obstruction : Bool) : Bool :=
  (w_active > 0) && resolves_obstruction

theorem zero_pressure_fails_candidate_condition (resolves : Bool) :
    candidateLiftCondition 0 resolves = false := by
  rfl

theorem positive_pressure_and_flag_satisfy_condition :
    candidateLiftCondition 1 true = true := by
  rfl

end MssnObstruction

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnQuantumTransfer.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnQuantumTransfer.lean`
- sha256: `d8cf6aa1271c687d31952eed8205172fe5d203456262b8bc77c8cf23a021f052`
- words: 717

```lean
/-!
# Exact rational representation examples and a feedforward lookup table

AuthorityEffect: None. GenesisEffect: None.
This file calculates two squared norms and checks declared rational constants.
RatVal is an unreduced numerator/positive-denominator representation; structural
Lean equality differs from the cross-multiplication predicate RatVal.eq.
No state-transfer protocol, distillation map, entanglement witness calculation,
anyon matrices, or categorical coherence theorem is implemented here.
-/
namespace MssnQuantumTransfer

/-- Exact Rational number as a pair (num, den) with den > 0. -/
structure RatVal where
  num : Int
  den : Nat
  den_pos : den > 0
  deriving Repr, DecidableEq

def RatVal.eq (a b : RatVal) : Bool :=
  a.num * (b.den : Int) == b.num * (a.den : Int)

def RatVal.mul (a b : RatVal) : RatVal :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.add (a b : RatVal) : RatVal :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def RatVal.one : RatVal := ⟨1, 1, Nat.zero_lt_one⟩
def RatVal.zero : RatVal := ⟨0, 1, Nat.zero_lt_one⟩

/-- Exact Gaussian Rational z = a + bi with a, b in Q. -/
structure GaussianRat where
  re : RatVal
  im : RatVal
  deriving Repr, DecidableEq

/-- Complex conjugation: (a + bi)* = a - bi. -/
def GaussianRat.conj (z : GaussianRat) : GaussianRat :=
  ⟨z.re, ⟨-z.im.num, z.im.den, z.im.den_pos⟩⟩

/-- Exact squared modulus: |z|^2 = a^2 + b^2 in Q. -/
def GaussianRat.normSq (z : GaussianRat) : RatVal :=
  RatVal.add (RatVal.mul z.re z.re) (RatVal.mul z.im z.im)

/-- Level 48 Path A: Exact Pythagorean Superposition State (3/5, 4/5 i). -/
def pythagoreanStateC0 : GaussianRat :=
  ⟨⟨3, 5, by decide⟩, RatVal.zero⟩

def pythagoreanStateC1 : GaussianRat :=
  ⟨RatVal.zero, ⟨4, 5, by decide⟩⟩

/-- Theorem: Pythagorean superposition has exact unit norm in rational arithmetic without square roots.
    (3/5)^2 + (4/5)^2 = 9/25 + 16/25 = 25/25 = 1. -/
theorem pythagorean_superposition_unit_norm :
    RatVal.eq (RatVal.add (pythagoreanStateC0.normSq) (pythagoreanStateC1.normSq)) RatVal.one = true := by
  decide

/-- Level 48 Path B: Unnormalized equal superposition ray (|0> + |1>).
    Amplitudes: c0 = 1, c1 = 1.
    Norm squared: 1^2 + 1^2 = 2 in Q (no 1/sqrt(2) required). -/
def equalSuperpositionNormSq : RatVal :=
  RatVal.add (⟨1, 1, by decide⟩) (⟨1, 1, by decide⟩)

theorem equal_superposition_norm_is_two :
    RatVal.eq equalSuperpositionNormSq ⟨2, 1, by decide⟩ = true := by
  decide

/-- Supplied rational value for the intended Path B expectation:
    <X> = <psi|X|psi> / <psi|psi> = 2 / 2 = 1 in Q. -/
def equalSuperpositionXExpectation : RatVal :=
  ⟨2, 2, by decide⟩

theorem projective_ray_expectation_exact_one :
    RatVal.eq equalSuperpositionXExpectation RatVal.one = true := by
  decide

/-- A declared correction table on two bits; no fidelity claim follows from it. -/
inductive FeedforwardGate where
  | I
  | Z
  | X
  | XZ
  deriving Repr, DecidableEq

def feedforwardSchedule : Bool → Bool → FeedforwardGate
  | false, false => .I
  | true, false => .Z
  | false, true => .X
  | true, true => .XZ

theorem feedforward_table_entries :
    feedforwardSchedule false false = .I ∧
    feedforwardSchedule true false = .Z ∧
    feedforwardSchedule false true = .X ∧
    feedforwardSchedule true true = .XZ := by
  decide

/-- BBPSSW Entanglement Distillation Purification:
    F' = (F^2 + 1/9 (1-F)^2) / (F^2 + 2/3 F(1-F) + 5/9 (1-F)^2).
    Evaluated for initial noisy Bell state F0 = 3/5:
    Numerator = (3/5)^2 + 1/9 (2/5)^2 = 9/25 + 4/225 = 85/225 = 17/45.
    Denominator = (3/5)^2 + 2/3 (3/5)(2/5) + 5/9 (2/5)^2 = 81/225 + 36/225 + 20/225 = 137/225.
    F1 = 85/137. -/
def bbpsswDistillationF0 : RatVal := ⟨3, 5, by decide⟩
def bbpsswDistillationF1 : RatVal := ⟨85, 137, by decide⟩

/-- Arithmetic comparison of the two supplied fixture values:
    F1 = 85/137 > 3/5 = F0 (since 85 * 5 = 425 > 137 * 3 = 411). -/
theorem bbpssw_fixture_ratio_increases :
    (bbpsswDistillationF1.num * (bbpsswDistillationF0.den : Int) >
     bbpsswDistillationF0.num * (bbpsswDistillationF1.den : Int)) := by
  decide

/-- Supplied values of two intended GHZ witness pairings.
    No density matrices or trace operation are defined in this file:
    W_GHZ = 1/2 I_8 - |GHZ><GHZ|.
    Tr(W * rho_GHZ) = -1/2 < 0.
    Tr(W * rho_000) = 0 >= 0. -/
def ghzWitnessTraceGHZ : RatVal := ⟨-1, 2, by decide⟩
def ghzWitnessTraceSeparable : RatVal := ⟨0, 1, by decide⟩

theorem declared_ghz_value_is_negative :
    ghzWitnessTraceGHZ.num < 0 := by
  decide

theorem declared_product_value_is_nonnegative :
    ghzWitnessTraceSeparable.num ≥ 0 := by
  decide

end MssnQuantumTransfer

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnSimplicialGauge.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnSimplicialGauge.lean`
- sha256: `ee90ba8a54cc049ab0ae7a4be1f3d2bdf3c232090c77acded1d0efdccc5de147`
- words: 554

```lean
/-!
# Pure-gauge triangle cancellation and determinant-sign fixtures

AuthorityEffect: None. GenesisEffect: None.
The group-law theorem proves cancellation for links g(x) g(y)^{-1}.
The determinant records below check signs of supplied integers; they do not
compute a Cayley-Menger matrix, establish Euclidean embeddability, or prove
a Regge/Bianchi identity. Curved hinge holonomy need not be the identity.
-/

namespace MssnSimplicialGauge

/-- Generic discrete group structure for link holonomies. -/
structure GroupCarrier (α : Type) where
  one : α
  mul : α → α → α
  inv : α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a
  mul_inv : ∀ a : α, mul a (inv a) = one
  inv_mul : ∀ a : α, mul (inv a) a = one

/-- Link assignment on natural-number vertex labels, with an inverse-link law. -/
structure LinkAssignment (α : Type) (G : GroupCarrier α) where
  U : Nat → Nat → α
  inv_link : ∀ x y : Nat, U y x = G.inv (U x y)

/-- Local face holonomy around oriented triangle (a, b, c):
    R(a, b, c) = U(a, b) * U(b, c) * U(c, a). -/
def faceHolonomy {α : Type} (G : GroupCarrier α) (bundle : LinkAssignment α G) (a b c : Nat) : α :=
  G.mul (G.mul (bundle.U a b) (bundle.U b c)) (bundle.U c a)

/-- Exact cancellation identity for pure gauge links:
    U(x, y) = g_x * g_y^{-1}.
    Any pure gauge face holonomy identically evaluates to the group identity. -/
theorem pure_gauge_triangle_is_identity
    {α : Type} (G : GroupCarrier α) (g : Nat → α) (a b c : Nat) :
    let U (x y : Nat) := G.mul (g x) (G.inv (g y))
    let r := G.mul (G.mul (U a b) (U b c)) (U c a)
    r = G.one := by
  have cancel (x y z : α) :
      G.mul (G.mul x (G.inv y)) (G.mul y z) = G.mul x z := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv y) y z, G.inv_mul, G.one_mul]
  dsimp
  rw [cancel (g a) (g b) (G.inv (g c)), cancel (g a) (g c) (G.inv (g a)), G.mul_inv]

/-- 4-Simplex Cayley-Menger Determinant Record.
    In dimension D=4:
    V_4^2 = (-det(C)) / 9216. -/
structure CayleyMenger4D where
  detC : Int

/-- Necessary determinant-sign test for positive 4-volume: requires (-det(C)) > 0, i.e. det(C) < 0. -/
def CayleyMenger4D.isRealVolume (cm : CayleyMenger4D) : Prop :=
  cm.detC < 0

/-- Supplied determinant fixture for a regular unit 4-simplex: det(C) = -5. -/
def regularUnit4Simplex : CayleyMenger4D :=
  ⟨-5⟩

/-- Sign check on the supplied determinant: regular unit 4-simplex satisfies positive 4-volume reality. -/
theorem regular_4simplex_volume_reality : regularUnit4Simplex.isRealVolume := by
  dsimp [CayleyMenger4D.isRealVolume, regularUnit4Simplex]
  decide

/-- Supplied determinant fixture for the standard orthogonal 4-simplex: -16. -/
def orthogonalEuclidean4Simplex : CayleyMenger4D :=
  ⟨-16⟩

/-- Sign check on the supplied determinant: orthogonal 4-simplex satisfies positive 4-volume reality. -/
theorem orthogonal_4simplex_volume_reality : orthogonalEuclidean4Simplex.isRealVolume := by
  dsimp [CayleyMenger4D.isRealVolume, orthogonalEuclidean4Simplex]
  decide

/-- Degenerate flattened 4-simplex with det(C) = 0. -/
def degenerate4Simplex : CayleyMenger4D :=
  ⟨0⟩

/-- Sign check on the supplied determinant: degenerate 4-simplex fails volume reality (fail-closed). -/
theorem degenerate_4simplex_fails_volume_reality : ¬ degenerate4Simplex.isRealVolume := by
  dsimp [CayleyMenger4D.isRealVolume, degenerate4Simplex]
  decide

end MssnSimplicialGauge

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnSmithNormalForm.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnSmithNormalForm.lean`
- sha256: `e80d14bcb511cc4c17a145b7ae7fdc853b54de03ac3b110e41d2718c2fe086b9`
- words: 531

```lean
/-!
# MSS-N Smith Normal Form & Integral Torsion Extraction (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Checks on supplied Betti-number and invariant-factor fixtures.
No boundary matrices, Smith reduction, unimodular transformations, or
homology quotient appear here. The record names indicate intended examples,
not a proof that these values are computed from the named surfaces.
-/

namespace MssnSmithNormalForm

/-- An invariant factor certificate for a simplicial complex in dimension k. -/
structure InvariantFactorCertificate where
  complex_name : String
  dimension : Nat
  betti_number : Nat
  invariant_factors : List Nat
  deriving Repr, DecidableEq

/-- Check if an invariant factor sequence contains non-trivial integral torsion (d_i > 1). -/
def hasTorsion (cert : InvariantFactorCertificate) : Bool :=
  cert.invariant_factors.any (fun d => d > 1)

/-- Count of cyclic torsion components of order d. -/
def torsionOrderCount (cert : InvariantFactorCertificate) (order : Nat) : Nat :=
  cert.invariant_factors.filter (fun d => d == order) |>.length

/-- Canonical benchmark certificate: Real Projective Plane (RP^2) in dimension k=1.
    Betti number beta_1 = 0, invariant factor d_1 = 2, representing H_1(RP^2; Z) = Z/2Z. -/
def rp2Certificate1D : InvariantFactorCertificate := {
  complex_name := "RealProjectivePlane_RP2"
  dimension := 1
  betti_number := 0
  invariant_factors := [2]
}

/-- Canonical benchmark certificate: Klein Bottle (K^2) in dimension k=1.
    Betti number beta_1 = 1, invariant factor d_1 = 2, representing H_1(K^2; Z) = Z + Z/2Z. -/
def kleinBottleCertificate1D : InvariantFactorCertificate := {
  complex_name := "KleinBottle_K2"
  dimension := 1
  betti_number := 1
  invariant_factors := [2]
}

/-- Canonical benchmark certificate: 2-Torus (T^2) in dimension k=1.
    Betti number beta_1 = 2, all invariant factors d_i = 1, representing H_1(T^2; Z) = Z^2 (torsion-free). -/
def torus2DCertificate1D : InvariantFactorCertificate := {
  complex_name := "Torus_T2"
  dimension := 1
  betti_number := 2
  invariant_factors := [1, 1]
}

/-- Canonical benchmark certificate: 2-Sphere (S^2) in dimension k=1.
    Betti number beta_1 = 0, invariant factors empty, representing H_1(S^2; Z) = 0 (torsion-free). -/
def sphere2DCertificate1D : InvariantFactorCertificate := {
  complex_name := "Sphere_S2"
  dimension := 1
  betti_number := 0
  invariant_factors := []
}

/-- Supplied-fixture check: RP^2 exhibits 2-torsion in the declared record. -/
theorem rp2_has_2_torsion : hasTorsion rp2Certificate1D = true ∧ torsionOrderCount rp2Certificate1D 2 = 1 := by
  decide

/-- Supplied-fixture check: Klein Bottle exhibits 2-torsion in the declared record. -/
theorem klein_bottle_has_2_torsion : hasTorsion kleinBottleCertificate1D = true ∧ torsionOrderCount kleinBottleCertificate1D 2 = 1 := by
  decide

/-- Supplied-fixture check: 2-Torus is torsion-free in the declared record. -/
theorem torus_is_torsion_free : hasTorsion torus2DCertificate1D = false := by
  decide

/-- Supplied-fixture check: 2-Sphere is torsion-free in the declared record. -/
theorem sphere_is_torsion_free : hasTorsion sphere2DCertificate1D = false := by
  decide

/-- Positive invariant-factor divisibility condition:
    d_1 | d_2 | ... | d_r. -/
def checkDivisibilityChain : List Nat → Bool
  | [] => true
  | [x] => x > 0
  | x :: y :: rest => (x > 0) && (y % x == 0) && checkDivisibilityChain (y :: rest)

/-- Mechanical verification of divisibility chain for canonical surfaces. -/
theorem rp2_divisibility_chain_valid : checkDivisibilityChain rp2Certificate1D.invariant_factors = true := by
  decide

theorem torus_divisibility_chain_valid : checkDivisibilityChain torus2DCertificate1D.invariant_factors = true := by
  decide

theorem zero_invariant_factor_is_refused : checkDivisibilityChain [0] = false := by
  decide

theorem nondividing_invariant_factors_are_refused : checkDivisibilityChain [2, 3] = false := by
  decide

end MssnSmithNormalForm

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnSyntax.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/MssnSyntax.lean`
- sha256: `8e049b93b264e4225a61056ef5036a445eddf395ba345958b8bde6da4ae3b047`
- words: 1242

```lean
/-!
# MSS-N Presentation Syntax & Inductive Wire Tokens (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Mathlib-free syntax sketches for 19 of the 22 profiles in `mssn.ebnf`.
These structures are not a grammar recognizer: Char, Nat and String fields
are unrestricted (for example Glyph.digit 12 renders two characters).
No well-formedness, parser correspondence or round-trip theorem is proved here.
The Python codec checks all 22 profiles separately; its tests do not establish
a Lean/Python equivalence. Raw glyphs and both Unicode path profiles are absent.
-/

namespace MssnPresentation

/-- Raw glyph sketch; the intended ASCII and single-digit bounds are not encoded. -/
inductive Glyph where
  | latin (c : Char)
  | digit (d : Nat)
  deriving Repr, DecidableEq

def Glyph.toString : Glyph → String
  | .latin c => String.singleton c
  | .digit d => s!"{d}"

instance : ToString Glyph := ⟨Glyph.toString⟩

/-- Path direction token: forward `>` or backward `<`. -/
inductive Direction where
  | fwd
  | bwd
  deriving Repr, DecidableEq

def Direction.toWire : Direction → String
  | .fwd => ">"
  | .bwd => "<"

instance : ToString Direction := ⟨Direction.toWire⟩

/-- 02: Word over Sigma36. -/
structure Word where
  head : Glyph
  tail : List Glyph
  deriving Repr, DecidableEq

def Word.toWire (w : Word) : String :=
  w.head.toString ++ String.join (w.tail.map Glyph.toString)

instance : ToString Word := ⟨Word.toWire⟩

/-- 03: Glyph path: alternating glyph and direction steps. -/
structure GlyphPath where
  head : Glyph
  steps : List (Direction × Glyph)
  deriving Repr, DecidableEq

def GlyphPath.toWire (p : GlyphPath) : String :=
  p.head.toString ++ String.join (p.steps.map fun (d, g) => d.toWire ++ g.toString)

instance : ToString GlyphPath := ⟨GlyphPath.toWire⟩

/-- 04: Label path: alternating word and direction steps. -/
structure LabelPath where
  head : Word
  steps : List (Direction × Word)
  deriving Repr, DecidableEq

def LabelPath.toWire (p : LabelPath) : String :=
  p.head.toWire ++ String.join (p.steps.map fun (d, w) => d.toWire ++ w.toWire)

instance : ToString LabelPath := ⟨LabelPath.toWire⟩

/-- Suffix vertex: lower latin followed by decimal digits. -/
structure SuffixVertex where
  label : Char
  digits : String
  deriving Repr, DecidableEq

def SuffixVertex.toWire (v : SuffixVertex) : String :=
  String.singleton v.label ++ v.digits

instance : ToString SuffixVertex := ⟨SuffixVertex.toWire⟩

/-- 05: Suffix path. -/
structure SuffixPath where
  head : SuffixVertex
  steps : List (Direction × SuffixVertex)
  deriving Repr, DecidableEq

def SuffixPath.toWire (p : SuffixPath) : String :=
  p.head.toWire ++ String.join (p.steps.map fun (d, v) => d.toWire ++ v.toWire)

instance : ToString SuffixPath := ⟨SuffixPath.toWire⟩

/-- 06: Path list: semicolon-separated glyph paths. -/
structure PathList where
  head : GlyphPath
  tail : List GlyphPath
  deriving Repr, DecidableEq

def PathList.toWire (l : PathList) : String :=
  l.head.toWire ++ String.join (l.tail.map fun p => ";" ++ p.toWire)

/-- 07: Suffix list: semicolon-separated suffix paths. -/
structure SuffixList where
  head : SuffixPath
  tail : List SuffixPath
  deriving Repr, DecidableEq

def SuffixList.toWire (l : SuffixList) : String :=
  l.head.toWire ++ String.join (l.tail.map fun p => ";" ++ p.toWire)

/-- Scalar annotation: optional sign, digits, optional fraction or ratio. -/
structure Scalar where
  sign : Option Char
  whole : String
  fracOrRatio : Option (Char × String)
  deriving Repr, DecidableEq

def Scalar.toWire (s : Scalar) : String :=
  (match s.sign with | some c => String.singleton c | none => "") ++
  s.whole ++
  (match s.fracOrRatio with | some (sep, d) => String.singleton sep ++ d | none => "")

instance : ToString Scalar := ⟨Scalar.toWire⟩

/-- 08: Scalar vertex and path. -/
structure ScalarVertex where
  label : Char
  scalar : Scalar
  deriving Repr, DecidableEq

def ScalarVertex.toWire (v : ScalarVertex) : String :=
  String.singleton v.label ++ ":" ++ v.scalar.toWire

structure ScalarPath where
  head : ScalarVertex
  steps : List (Direction × ScalarVertex)
  deriving Repr, DecidableEq

def ScalarPath.toWire (p : ScalarPath) : String :=
  p.head.toWire ++ String.join (p.steps.map fun (d, v) => d.toWire ++ v.toWire)

/-- 09: Vector vertex and path. -/
structure VectorVertex where
  label : Char
  headCoord : Scalar
  tailCoords : List Scalar
  deriving Repr, DecidableEq

def VectorVertex.toWire (v : VectorVertex) : String :=
  String.singleton v.label ++ "[" ++ v.headCoord.toWire ++
  String.join (v.tailCoords.map fun s => "," ++ s.toWire) ++ "]"

structure VectorPath where
  head : VectorVertex
  steps : List (Direction × VectorVertex)
  deriving Repr, DecidableEq

def VectorPath.toWire (p : VectorPath) : String :=
  p.head.toWire ++ String.join (p.steps.map fun (d, v) => d.toWire ++ v.toWire)

/-- 10: Edge weight path: alternating latin and weighted links. -/
structure WeightedLink where
  dir : Direction
  weight : Scalar
  deriving Repr, DecidableEq

def WeightedLink.toWire (l : WeightedLink) : String :=
  l.dir.toWire ++ l.weight.toWire ++ l.dir.toWire

structure EdgeWeightPath where
  head : Char
  steps : List (WeightedLink × Char)
  deriving Repr, DecidableEq

def EdgeWeightPath.toWire (p : EdgeWeightPath) : String :=
  String.singleton p.head ++ String.join (p.steps.map fun (l, c) => l.toWire ++ String.singleton c)

/-- 11: Labelled path: named relation steps `a-step>b`. -/
structure LabelledPath where
  head : Char
  steps : List (Word × Char)
  deriving Repr, DecidableEq

def LabelledPath.toWire (p : LabelledPath) : String :=
  String.singleton p.head ++ String.join (p.steps.map fun (w, c) => "-" ++ w.toWire ++ ">" ++ String.singleton c)

/-- 12: Binary prefix tree. -/
inductive PrefixTree where
  | leaf (g : Glyph)
  | branch (d : Direction) (left right : PrefixTree)
  deriving Repr, DecidableEq

def PrefixTree.toWire : PrefixTree → String
  | .leaf g => g.toString
  | .branch d l r => d.toWire ++ l.toWire ++ r.toWire

/-- 13: Binary postfix tree: glyph followed by zero or more (child_tree, direction) steps. -/
inductive PostfixTree where
  | node (head : Glyph) (steps : List (PostfixTree × Direction))
  deriving Repr

partial def PostfixTree.toWire : PostfixTree → String
  | .node h steps => h.toString ++ String.join (steps.map fun (t, d) => t.toWire ++ d.toWire)

/-- 14: Sequence: comma-separated glyphs. -/
structure GlyphSequence where
  head : Glyph
  tail : List Glyph
  deriving Repr, DecidableEq

def GlyphSequence.toWire (s : GlyphSequence) : String :=
  s.head.toString ++ String.join (s.tail.map fun g => "," ++ g.toString)

/-- 15: Nested grouping tree. -/
inductive NestedTree where
  | leaf (g : Glyph)
  | group (children : List NestedTree)
  deriving Repr

def NestedTree.toWire : NestedTree → String
  | .leaf g => g.toString
  | .group cs => "(" ++ String.intercalate "," (cs.map NestedTree.toWire) ++ ")"

/-- 16: Head term application: `f(x, g(y))`. -/
inductive HeadTerm where
  | atom (w : Word)
  | app (w : Word) (args : List HeadTerm)
  deriving Repr

def HeadTerm.toWire : HeadTerm → String
  | .atom w => w.toWire
  | .app w args => w.toWire ++ "(" ++ String.intercalate "," (args.map HeadTerm.toWire) ++ ")"

/-- 17: Hypergraph incidence item. -/
structure IncidenceItem where
  srcHead : Glyph
  srcTail : List Glyph
  tgtHead : Glyph
  tgtTail : List Glyph
  deriving Repr, DecidableEq

def IncidenceItem.toWire (it : IncidenceItem) : String :=
  "[" ++ it.srcHead.toString ++ String.join (it.srcTail.map fun g => "," ++ g.toString) ++ "]>" ++
  "[" ++ it.tgtHead.toString ++ String.join (it.tgtTail.map fun g => "," ++ g.toString) ++ "]"

structure IncidenceList where
  head : IncidenceItem
  tail : List IncidenceItem
  deriving Repr, DecidableEq

def IncidenceList.toWire (l : IncidenceList) : String :=
  l.head.toWire ++ String.join (l.tail.map fun it => ";" ++ it.toWire)

/-- 20: Bitstream. -/
structure Bitstream where
  bits : String
  deriving Repr, DecidableEq

def Bitstream.toWire (b : Bitstream) : String := b.bits

/-- 21: Octets. -/
structure Octets where
  hex : String
  deriving Repr, DecidableEq

def Octets.toWire (o : Octets) : String := o.hex

/-- 22: Directed rewrite rule `lhs => rhs`. -/
structure RewriteRule where
  lhs : List Glyph
  rhs : List Glyph
  deriving Repr, DecidableEq

def RewriteRule.toWire (r : RewriteRule) : String :=
  String.join (r.lhs.map Glyph.toString) ++ "=>" ++ String.join (r.rhs.map Glyph.toString)

end MssnPresentation

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Observation.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Observation.lean`
- sha256: `729b3a6f64cde47e4fb3ccb6da95f9574c0700072807fc4e42e153e3e715f28c`
- words: 894

```lean
import Paper

/-! Observation quotients and the pointed relational two-vertex graph. The
codomain of an observation may depend on its index. D2 has one relation edge;
uniqueness concerns vertex maps preserving that relation, not unspecified
choices among parallel edge identities in a multigraph. -/
namespace PreMssn.Observation
universe u v w s

def SameProfile {A : Type u} {I : Type v} {V : I → Type w}
    (observe : ∀ i, A → V i) (a b : A) : Prop := ∀ i, observe i a = observe i b

def profileSetoid {A : Type u} {I : Type v} {V : I → Type w}
    (observe : ∀ i, A → V i) : Setoid A where
  r := SameProfile observe
  iseqv := ⟨fun _ _ => rfl, fun h i => (h i).symm,
    fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

def Observed {A : Type u} {I : Type v} {V : I → Type w}
    (observe : ∀ i, A → V i) := Quotient (profileSetoid observe)

def profileClass {A : Type u} {I : Type v} {V : I → Type w}
    (observe : ∀ i, A → V i) (a : A) : Observed observe := Quotient.mk _ a

theorem profile_class_eq_iff {A : Type u} {I : Type v} {V : I → Type w}
    (observe : ∀ i, A → V i) (a b : A) :
    profileClass observe a = profileClass observe b ↔ SameProfile observe a b :=
  ⟨fun h => Quotient.exact (s := profileSetoid observe) h,
    fun h => Quotient.sound (s := profileSetoid observe) h⟩

theorem empty_profiles_equal {A : Type u} {V : Empty → Type w}
    (observe : ∀ i, A → V i) (a b : A) :
    profileClass observe a = profileClass observe b :=
  (profile_class_eq_iff observe a b).mpr (fun i => Empty.elim i)

/-- A task descends exactly when it is constant on observational classes.
The quotient lift itself needs no selected representative or choice axiom. -/
theorem task_descent_iff {A : Type u} {I : Type v} {V : I → Type w} {S : Type s}
    (observe : ∀ i, A → V i) (task : A → S) :
    (∃ f : Observed observe → S, ∀ a, f (profileClass observe a) = task a) ↔
    (∀ a b, SameProfile observe a b → task a = task b) := by
  constructor
  · rintro ⟨f, hf⟩ a b h
    rw [← hf a, ← hf b, (profile_class_eq_iff observe a b).mpr h]
  · intro h
    exact ⟨Quotient.lift task h, fun _ => rfl⟩

theorem task_descent_unique {A : Type u} {I : Type v} {V : I → Type w} {S : Type s}
    (observe : ∀ i, A → V i) (task : A → S) (f g : Observed observe → S)
    (hf : ∀ a, f (profileClass observe a) = task a)
    (hg : ∀ a, g (profileClass observe a) = task a) : f = g := by
  funext q
  induction q using Quotient.inductionOn with
  | _ a => exact (hf a).trans (hg a).symm

theorem collapsed_quotient_barrier {A : Type u} {I : Type v} {V : I → Type w}
    {S : Type s} (observe : ∀ i, A → V i) (task : A → S) (a b : A)
    (same : SameProfile observe a b) (different : task a ≠ task b) :
    ¬∃ f : Observed observe → S, ∀ x, f (profileClass observe x) = task x := by
  intro hf
  exact different ((task_descent_iff observe task).mp hf a b same)

def D2Edge (a b : Bool) : Prop := a = false ∧ b = true

structure D2Map {A : Type u} (R : A → A → Prop) where
  vertices : Bool → A
  preserves : ∀ x y, D2Edge x y → R (vertices x) (vertices y)

def pointedMap {A : Type u} (R : A → A → Prop) (a b : A) (edge : R a b) :
    D2Map R where
  vertices x := if x then b else a
  preserves x y h := by
    obtain ⟨hx, hy⟩ := h
    rw [hx, hy]
    exact edge

theorem pointed_map_endpoints {A : Type u} (R : A → A → Prop) (a b : A)
    (edge : R a b) :
    (pointedMap R a b edge).vertices false = a ∧
    (pointedMap R a b edge).vertices true = b := ⟨rfl, rfl⟩

theorem pointed_map_unique {A : Type u} (R : A → A → Prop) (a b : A)
    (edge : R a b) (f : D2Map R) (ha : f.vertices false = a)
    (hb : f.vertices true = b) : f = pointedMap R a b edge := by
  have hv : f.vertices = (pointedMap R a b edge).vertices := by
    funext x
    cases x
    · exact ha
    · exact hb
  cases f
  cases hv
  rfl

theorem pointed_map_exists_unique {A : Type u} (R : A → A → Prop) (a b : A)
    (edge : R a b) :
    ∃ f : D2Map R, (f.vertices false = a ∧ f.vertices true = b) ∧
      ∀ g : D2Map R, g.vertices false = a → g.vertices true = b → g = f :=
  ⟨pointedMap R a b edge, pointed_map_endpoints R a b edge,
    fun g ha hb => pointed_map_unique R a b edge g ha hb⟩

end PreMssn.Observation

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean`
- sha256: `b0f6365df8b146d3b8e798b7f2c21dd59ca5f60a37cde258942f6ace9d3ff8e7`
- words: 2225

```lean
/-! Preservation statements for the consolidated manuscript.
No Mathlib, proof oracle, source-level axiom or omitted proof is used.
Classical choice is used for arbitrary report images and the alphabet bijection.
-/
namespace PreMssn

def ReportImage {H V : Type} (report : H → V) :=
  {v : V // ∃ h, report h = v}

theorem history_report_criterion {H V S : Type}
    (report : H → V) (answer : H → S) :
    (∃ factor : ReportImage report → S,
      ∀ h, factor ⟨report h, ⟨h, rfl⟩⟩ = answer h) ↔
    (∀ h h', report h = report h' → answer h = answer h') := by
  constructor
  · rintro ⟨factor, hf⟩ h h' heq
    have hv : (⟨report h, ⟨h, rfl⟩⟩ : ReportImage report) =
        ⟨report h', ⟨h', rfl⟩⟩ := Subtype.ext heq
    rw [← hf h, ← hf h', hv]
  · intro hc
    classical
    refine ⟨fun v => answer (Classical.choose v.property), ?_⟩
    intro h
    exact hc _ _ (Classical.choose_spec (show ∃ h', report h' = report h from ⟨h, rfl⟩))

theorem history_factor_unique {H V S : Type}
    (report : H → V) (answer : H → S)
    (a b : ReportImage report → S)
    (ha : ∀ h, a ⟨report h, ⟨h, rfl⟩⟩ = answer h)
    (hb : ∀ h, b ⟨report h, ⟨h, rfl⟩⟩ = answer h) : a = b := by
  funext v
  obtain ⟨h, hh⟩ := v.property
  have hv : (⟨report h, ⟨h, rfl⟩⟩ : ReportImage report) = v := Subtype.ext hh
  rw [← hv, ha, hb]

theorem collapsed_observation_barrier {A V S : Type}
    (report : A → V) (task : A → S) (x y : A)
    (same : report x = report y) (different : task x ≠ task y) :
    ¬ ∃ factor : V → S, ∀ a, factor (report a) = task a := by
  rintro ⟨factor, hf⟩
  apply different
  rw [← hf x, ← hf y, same]

theorem empty_observations {A : Type} (x y : A) :
    ∀ o : Empty, (Empty.elim o : A → Unit) x = (Empty.elim o : A → Unit) y := by
  intro o
  exact Empty.elim o

theorem irreflexive_endpoints {A : Type} (R : A → A → Prop)
    (hirr : ∀ a, ¬ R a a) {a b : A} (h : R a b) : a ≠ b := by
  intro eq
  exact hirr a (eq ▸ h)

theorem old_image_injective {A B E : Type} (u : A → B) (r : B → Sum A E)
    (old : ∀ a, r (u a) = Sum.inl a) {a b : A} (h : u a = u b) : a = b := by
  have heq : Sum.inl (β := E) a = Sum.inl b := by rw [← old a, h, old b]
  exact Sum.inl.inj heq

def refineReport {A O T : Type} (q : A → O) (t : A → T) (a : A) := (q a, t a)

theorem refine_preserves {A O T : Type} (q : A → O) (t : A → T) (a : A) :
    (refineReport q t a).1 = q a := rfl

theorem refine_separates {A O T : Type} (q : A → O) (t : A → T)
    (a b : A) (different : t a ≠ t b) : refineReport q t a ≠ refineReport q t b := by
  intro eq
  exact different (congrArg Prod.snd eq)

theorem triangle_not_two_colored (a b c : Bool) :
    ¬ (a ≠ b ∧ b ≠ c ∧ c ≠ a) := by
  cases a <;> cases b <;> cases c <;> simp

theorem filter_partition {A : Type} (xs : List A) (p : A → Bool) :
    (xs.filter p).length + (xs.filter (fun a => !(p a))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      cases hp : p a <;> simp [List.filter, hp] at * <;> omega

/-- Finite sets are represented by distinct-element lists. The predicate marks
exactly the discharged subset; births must be disjoint from the residual. -/
theorem demand_accounting {A : Type} (active births : List A) (discharged : A → Bool) :
    ((active.filter (fun a => !(discharged a))) ++ births).length =
      active.length - (active.filter discharged).length + births.length := by
  have hp := filter_partition active discharged
  simp only [List.length_append]
  omega

theorem demand_register_nodup {A : Type} (active births : List A)
    (discharged : A → Bool) (ha : active.Nodup) (hb : births.Nodup)
    (disjoint : ∀ x, x ∈ active → discharged x = false → x ∉ births) :
    ((active.filter (fun a => !(discharged a))) ++ births).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨ha.filter _, hb, ?_⟩
  intro a ha' b hb' eq
  obtain ⟨hm, hd⟩ := List.mem_filter.mp ha'
  have hf : discharged a = false := by cases h : discharged a <;> simp_all
  exact disjoint a hm hf (eq ▸ hb')

/-- Fixed-degree fragment of a chain complex. Subtraction is supplied by the
chain group; the theorem uses only the displayed map laws and retraction. -/
structure ChainFragment where
  upper : Type
  middle : Type
  lower : Type
  zero : lower
  sub : middle → middle → middle
  boundary : upper → middle
  differential : middle → lower
  square_zero : ∀ b, differential (boundary b) = zero

structure ChainMap (C D : ChainFragment) where
  upper : C.upper → D.upper
  middle : C.middle → D.middle
  lower : C.lower → D.lower
  boundary_commutes : ∀ b, middle (C.boundary b) = D.boundary (upper b)
  differential_commutes : ∀ z, lower (C.differential z) = D.differential (middle z)
  zero_preserved : lower C.zero = D.zero
  sub_preserved : ∀ x y, middle (C.sub x y) = D.sub (middle x) (middle y)

def IsCycle (C : ChainFragment) (z : C.middle) := C.differential z = C.zero
def IsBoundary (C : ChainFragment) (z : C.middle) := ∃ b, C.boundary b = z
def Homologous (C : ChainFragment) (x y : C.middle) := IsBoundary C (C.sub x y)

theorem chain_map_cycles {C D : ChainFragment} (i : ChainMap C D)
    (z : C.middle) (hz : IsCycle C z) : IsCycle D (i.middle z) := by
  unfold IsCycle at *
  rw [← i.differential_commutes, hz, i.zero_preserved]

theorem chain_retraction_reflects_boundaries {C D : ChainFragment}
    (i : ChainMap C D) (r : ChainMap D C)
    (fixes : ∀ z, r.middle (i.middle z) = z)
    (z : C.middle) (h : IsBoundary D (i.middle z)) : IsBoundary C z := by
  obtain ⟨b, hb⟩ := h
  refine ⟨r.upper b, ?_⟩
  rw [← r.boundary_commutes, hb, fixes]

theorem chain_retraction_reflects_homology {C D : ChainFragment}
    (i : ChainMap C D) (r : ChainMap D C)
    (fixes : ∀ z, r.middle (i.middle z) = z)
    (x y : C.middle) (h : Homologous D (i.middle x) (i.middle y)) :
    Homologous C x y := by
  unfold Homologous at *
  rw [← i.sub_preserved] at h
  exact chain_retraction_reflects_boundaries i r fixes _ h

theorem chain_retraction_cannot_kill {C D : ChainFragment}
    (i : ChainMap C D) (r : ChainMap D C)
    (fixes : ∀ z, r.middle (i.middle z) = z)
    (z : C.middle) (nonboundary : ¬ IsBoundary C z) :
    ¬ IsBoundary D (i.middle z) := by
  intro h
  exact nonboundary (chain_retraction_reflects_boundaries i r fixes z h)

/-- The two-vertex boundary has coordinates (-1,1), hence is nonzero. -/
theorem bridge_boundary_nonzero : ((-1 : Int), (1 : Int)) ≠ (0, 0) := by decide

def triangleBoundary (x y z : Int) := (z - x, x - y, y - z)

theorem triangle_cycle : triangleBoundary 1 1 1 = (0, 0, 0) := by decide
theorem triangle_face_square_zero (k : Int) : triangleBoundary k k k = (0, 0, 0) := by
  simp [triangleBoundary]
theorem triangle_cycle_nonzero : ((1 : Int), (1 : Int), (1 : Int)) ≠ (0, 0, 0) := by decide

def binaryCode : List Bool → List Bool
  | [] => []
  | false :: xs => false :: binaryCode xs
  | true :: xs => false :: false :: binaryCode xs

theorem code_aa_b_collision : binaryCode [false, false] = binaryCode [true] := rfl
theorem code_ab_ba_collision : binaryCode [false, true] = binaryCode [true, false] := rfl
theorem code_not_injective : ¬ ∀ x y, binaryCode x = binaryCode y → x = y := by
  intro h
  have bad := h [false, false] [true] code_aa_b_collision
  contradiction

def unitAtom {A : Type} (w : List A) :=
  w ≠ [] ∧ ∀ u v, w = u ++ v → u = [] ∨ v = []

theorem word_atom_iff_singleton {A : Type} (w : List A) :
    unitAtom w ↔ ∃ a, w = [a] := by
  constructor
  · rintro ⟨hne, hp⟩
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons a xs =>
        have h := hp [a] xs rfl
        cases h with
        | inl h => contradiction
        | inr h => exact ⟨a, h ▸ rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨by simp, ?_⟩
    intro u v eq
    cases u with
    | nil => exact Or.inl rfl
    | cons b xs =>
        have tail : xs ++ v = [] := (List.cons.inj eq).2.symm
        exact Or.inr (List.append_eq_nil_iff.mp tail).2

structure WordIso (A B : Type) where
  forward : List A → List B
  backward : List B → List A
  forward_empty : forward [] = []
  backward_empty : backward [] = []
  forward_append : ∀ u v, forward (u ++ v) = forward u ++ forward v
  backward_append : ∀ u v, backward (u ++ v) = backward u ++ backward v
  left_inverse : ∀ w, backward (forward w) = w
  right_inverse : ∀ w, forward (backward w) = w

def WordIso.symm {A B : Type} (e : WordIso A B) : WordIso B A :=
  ⟨e.backward, e.forward, e.backward_empty, e.forward_empty, e.backward_append,
    e.forward_append, e.right_inverse, e.left_inverse⟩

theorem word_iso_preserves_atoms {A B : Type} (e : WordIso A B)
    (w : List A) (h : unitAtom w) : unitAtom (e.forward w) := by
  refine ⟨?_, ?_⟩
  · intro eq
    have old := congrArg e.backward eq
    rw [e.left_inverse, e.backward_empty] at old
    exact h.1 old
  · intro u v eq
    have old := congrArg e.backward eq
    rw [e.left_inverse, e.backward_append] at old
    cases h.2 _ _ old with
    | inl hu =>
        left
        have back := congrArg e.forward hu
        rw [e.right_inverse, e.forward_empty] at back
        exact back
    | inr hv =>
        right
        have back := congrArg e.forward hv
        rw [e.right_inverse, e.forward_empty] at back
        exact back

/-- Explicit bijection between alphabet carriers induced by a free-monoid iso.
Equality of finite alphabet cardinalities follows from this carrier bijection. -/
theorem word_iso_alphabet_bijection {A B : Type} (e : WordIso A B) :
    ∃ f : A → B, ∃ g : B → A, (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b) := by
  classical
  have hf : ∀ a, ∃ b, e.forward [a] = [b] := by
    intro a
    obtain ⟨b, hb⟩ := (word_atom_iff_singleton _).mp
      (word_iso_preserves_atoms e [a] ((word_atom_iff_singleton _).mpr ⟨a, rfl⟩))
    exact ⟨b, hb⟩
  have hg : ∀ b, ∃ a, e.backward [b] = [a] := by
    intro b
    exact (word_atom_iff_singleton _).mp
      (word_iso_preserves_atoms e.symm [b] ((word_atom_iff_singleton _).mpr ⟨b, rfl⟩))
  let f := fun a => Classical.choose (hf a)
  let g := fun b => Classical.choose (hg b)
  have hforward : ∀ a, e.forward [a] = [f a] := fun a => Classical.choose_spec (hf a)
  have hbackward : ∀ b, e.backward [b] = [g b] := fun b => Classical.choose_spec (hg b)
  refine ⟨f, g, ?_, ?_⟩
  · intro a
    have eq := congrArg e.backward (hforward a)
    rw [e.left_inverse, hbackward] at eq
    exact (List.cons.inj eq).1.symm
  · intro b
    have eq := congrArg e.forward (hbackward b)
    rw [e.right_inverse, hforward] at eq
    exact (List.cons.inj eq).1.symm

theorem finite_injection_card_le {n m : Nat} (f : Fin n → Fin m)
    (injective : ∀ a b, f a = f b → a = b) : n ≤ m := by
  have nodup : ((List.finRange n).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange n).imp (fun hne heq => hne (injective _ _ heq))
  have bound := nodup.length_le_of_subset (l₂ := List.finRange m)
    (fun _ _ => List.mem_finRange _)
  simpa using bound

theorem finite_word_iso_card_eq {n m : Nat} (e : WordIso (Fin n) (Fin m)) : n = m := by
  obtain ⟨f, g, hf, hg⟩ := word_iso_alphabet_bijection e
  have left := finite_injection_card_le f (fun a b eq => by rw [← hf a, eq, hf b])
  have right := finite_injection_card_le g (fun a b eq => by rw [← hg a, eq, hg b])
  omega

theorem unequal_finite_alphabets_not_iso {n m : Nat} (different : n ≠ m) :
    ¬ Nonempty (WordIso (Fin n) (Fin m)) := by
  rintro ⟨e⟩
  exact different (finite_word_iso_card_eq e)

theorem alphabet_filter_retraction {A : Type} (xs : List A) (p : A → Bool)
    (h : ∀ x, x ∈ xs → p x = true) : xs.filter p = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.filter, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

def chsh (a b c d : Int) := (a + b + c - d, a + b - c + d)
theorem missed_chsh_orientation : chsh 1 1 (-1) 1 = (0, 4) := by decide

theorem deterministic_sign_product (a0 a1 b0 b1 : Bool) :
    Bool.xor (Bool.xor (Bool.xor a0 b0) (Bool.xor a0 b1))
      (Bool.xor (Bool.xor a1 b0) (Bool.xor a1 b1)) = false := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

end PreMssn

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Replay.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Replay.lean`
- sha256: `4cd519766f60ab6d11b016d965187b8d57c676fe9a5216df58d6fc729c686f90`
- words: 1187

```lean
import Paper
import Homology
import GraphHomology
import TriangleHomology
import TriangleDegree
import Cochain
import BellPair
import BellMixture
import WordRecovery
import FreeWord
import UnionComponents
import SnTheorems

namespace PreMssn.Replay

def nums (s : String) : Option (List Int) := do
  let parts := if s.isEmpty then [] else s.splitOn ","
  let values ← parts.mapM String.toInt?
  if values.all (fun x => x.natAbs ≤ 1000000) &&
     (values.zip parts).all (fun (x, s) => toString x == s) then some values else none

def natural (s : String) : Option Nat := do
  let value ← s.toNat?
  if toString value == s then some value else none

def factorOK (reports answers : List Int) : Bool :=
  let pairs := reports.zip answers
  pairs.all (fun x => pairs.all (fun y => x.1 != y.1 || x.2 == y.2))

def intCSV (xs : List Int) := String.intercalate "," (xs.map toString)

def decimalDigit (c : Char) : Option (Fin 10) :=
  if h : c.toNat - 48 < 10 then
    if c.toNat ≥ 48 then some ⟨c.toNat - 48, h⟩ else none
  else none

def bit (c : Char) : Option Bool :=
  if c == '0' then some false else if c == '1' then some true else none

def traceEdges : List Int → Option (List (WordRecovery.EdgeSyntax Int))
  | [] => some []
  | a :: direction :: b :: rest => do
    if direction != 0 && direction != 1 then return ← none
    let tail ← traceEdges rest
    return ⟨a, direction == 1, b⟩ :: tail
  | _ => none

def endpointPairs : List Int → List (Nat × Nat)
  | a::b::rest => (a.toNat,b.toNat)::endpointPairs rest
  | _ => []

def wordRecovery (erase : Bool) (word : String) : Option String := do
  if word.length > 64 || word.toList.any (fun c => c != 'a' && c != 'b' && c != 'c')
  then return ← none
  let old : Char → Prop := fun c => c = 'a' ∨ c = 'b'
  if erase then
    some (String.ofList ((WordRecovery.eraseWord old word.toList).map Subtype.val))
  else match WordRecovery.recoverWord old word.toList with
    | .inl source => some (String.ofList (source.map Subtype.val))
    | .inr _ => some "NON_DESCENT"

def run (line : String) : Option String := do
  match line.splitOn "\t" with
  | ["v1", "factor", rs, ss] =>
    let r ← nums rs
    let s ← nums ss
    if r.length > 8 || r.length != s.length then none
    else some (if factorOK r s then "1" else "0")
  | ["v1", "demand", ns, ws, ds, bs] =>
    let n ← natural ns
    let w ← natural ws
    let d ← natural ds
    let b ← natural bs
    if n > 8 || [w,d,b].any (fun x => x ≥ 2^n) then return ← none
    let active := (List.range n).filter w.testBit
    let removed := (List.range n).filter d.testBit
    let births := (List.range n).filter b.testBit
    let residual := active.filter (fun x => !(d.testBit x))
    if removed.any (fun x => !(w.testBit x)) || births.any (fun x => x ∈ residual)
    then none else some (toString (residual.length + births.length))
  | ["v1", "boundary", ns, es, cs] =>
    let n ← natural ns
    let endpoints ← nums es
    let coefficients ← nums cs
    if n > 8 || endpoints.length != 2*coefficients.length || coefficients.length > 16
    then return ← none
    if endpoints.any (fun x => x < 0 || x ≥ (n : Int)) then return ← none
    let result := (List.range n).map fun (v : Nat) =>
      ((List.range coefficients.length).map fun k =>
        let a := endpoints.getD (2*k) 0
        let b := endpoints.getD (2*k+1) 0
        let c := coefficients.getD k 0
        (if b == (v : Int) then c else 0) - (if a == (v : Int) then c else 0)).sum
    some (intCSV result)
  | ["v1", "components", ns, es, cs] =>
    let n ← natural ns
    let endpoints ← nums es
    let coefficients ← nums cs
    if n > 8 || endpoints.length % 2 != 0 || endpoints.length > 32 || coefficients.length != n
    then return ← none
    if endpoints.any (fun x => x < 0 || x ≥ (n : Int)) then return ← none
    some (intCSV (UnionComponents.componentTotals n (endpointPairs endpoints) coefficients))
  | ["v1", "cyclic", values] =>
    match ← nums values with
    | [m,n] => some (toString (Homology.integerRepresentative m n))
    | _ => none
  | ["v1", "triangle", fs, values] =>
    let filled ← natural fs
    if filled > 1 then return ← none
    match ← nums values with
    | [x,y,z] => return toString (← TriangleHomology.classify (filled == 1) ⟨x,y,z⟩)
    | _ => none
  | ["v1", "cochain", values] =>
    match ← nums values with
    | [p,q,r] => some (toString (Cochain.triangleCoordinate p q r))
    | _ => none
  | ["v1", "triangle_degree", values] =>
    match ← nums values with
    | [m,x,y,z] => return toString (← TriangleDegree.classify m ⟨x,y,z⟩)
    | _ => none
  | ["v1", "bellpair", flag] =>
    let negative ← natural flag
    if negative > 1 then none else some (intCSV (BellPair.numerators (negative == 1)))
  | ["v1", "decimal", word] =>
    if word.length > 16 then return ← none
    let digits ← word.toList.mapM decimalDigit
    some (String.ofList ((WordRecovery.encodeDecimal digits).map (fun b => if b then '1' else '0')))
  | ["v1", "decimal_decode", bits] =>
    if bits.length > 64 then return ← none
    let bits ← bits.toList.mapM bit
    let digits ← WordRecovery.decodeDecimal bits
    some (String.join (digits.map (fun d => toString d.val)))
  | ["v1", "recover", word] => wordRecovery false word
  | ["v1", "erase", word] => wordRecovery true word
  | ["v1", "rename", ms, ws] =>
    let mapping ← nums ms
    let word ← nums ws
    if mapping.length > 8 || word.length > 64 ||
      word.any (fun i => i < 0 || i ≥ (mapping.length : Int)) then return ← none
    some (intCSV (word.map (fun i => mapping.getD i.toNat 0)))
  | ["v1", "trace", values] =>
    let values ← nums values
    if values.length > 48 then return ← none
    let edges ← traceEdges values
    let reversed := WordRecovery.reverseTrace edges
    some (intCSV (reversed.flatMap (fun e => [e.first, if e.arrow then 1 else 0, e.last])))
  | ["v1", "code", word] =>
    if word.length > 64 || word.toList.any (fun c => c != 'a' && c != 'b') then none
    else some (String.join (word.toList.map fun c => if c == 'a' then "0" else "00"))
  | ["v1", "chsh", values] =>
    match ← nums values with
    | [a,b,c,d] => let result := chsh a b c d; some (intCSV [result.1,result.2])
    | _ => none
  | ["v1", "freeword", word] =>
    if word.length > 64 || word.toList.any (fun c => !(['a','b','A','B'].contains c))
    then return ← none
    let signed := word.toList.map (fun c => (c == 'b' || c == 'B', c == 'A' || c == 'B'))
    let reduced := FreeWord.reduce signed
    some (String.ofList (reduced.map (fun (a, inverse) =>
      if a then (if inverse then 'B' else 'b') else (if inverse then 'A' else 'a'))))
  | ["v1", "bellmix", values] =>
    let weights ← nums values
    let distribution ← BellMixture.fromWeights weights
    some (String.intercalate "," ((BellMixture.runtimeCorrelations distribution).map toString))
  | _ => none

end PreMssn.Replay

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let record := (line.dropEndWhile (fun c => c == '\n' || c == '\r')).toString
    output.putStrLn ((PreMssn.Replay.run record).getD "REFUSE")

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/SnCarrier.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/SnCarrier.lean`
- sha256: `357376de145de3b1ce6b0fe48d35903d0886ceaab2eb5f8542ff08c8bdc61f99`
- words: 544

```lean
import SnSyntax

/-!
# S(n) Inductive Carrier Types, Survivor Dynamics & Retraction Maps (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Formalizes:
1. Declared finite example carriers, not cardinalities inferred from 19L57G1.
2. The epistemic distinction between presentation length and carrier cardinality.
3. Decoupling of active obstruction count (s_n) from cumulative history ledger (|H_n|).
4. Section lifts u_N and retraction down-maps r_N obeying the Old-Image Law.
-/

namespace SnCarrier

open SnPresentation

/-- Declared cardinalities for finite examples; not source-derived stage counts. -/
def carrierCard : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 4
  | 5 => 5
  | 6 => 6
  | n => n

/-- An actual finite carrier with the declared cardinality, empty at index zero. -/
abbrev Carrier (n : Nat) := Fin (carrierCard n)

/-- Active obstruction count sequence s_n = (0, 1, 1, 1, 0, 1, 1).
    Notice s_4 = 0 under terminal orbit closure, and s_0 = 0 under ground inertia. -/
def activeObstructions : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 1
  | _ => 1

/-- Cumulative history ledger count |H_n|.
    Unlike s_n, cumulative history is monotonically non-decreasing. -/
def cumulativeHistory : Nat → Nat
  | 0 => 1  -- {receipt_ground_inertia}
  | 1 => 2  -- + {receipt_lone_mark}
  | 2 => 3  -- + {receipt_retained_pair}
  | 3 => 4  -- + {cert_cost_2_floor}
  | 4 => 5  -- + {cert_orbit_closure}
  | 5 => 6  -- + {receipt_continuation_demand}
  | 6 => 7  -- + {cert_section_retraction}
  | n => n + 1

/-- The flat grammar can lift these base constructors without losing their tags.
    Nested lift/retraction/refusal terms are not members of this source type. -/
inductive BasePresentation where
  | ground (g : GroundToken)
  | supplied (s : SuppliedToken)
  | relation (r : RelationToken)
  deriving Repr, DecidableEq

def BasePresentation.toPresentation : BasePresentation → SnPresentation
  | .ground g => .ground g
  | .supplied s => .supplied s
  | .relation r => .relation r

/-- Section on base presentations, with an explicit source type. -/
def sectionLift (stage : Nat) (p : BasePresentation) : SnPresentation :=
  match p with
  | .ground _ =>
    .lift ⟨stage, .glyphs []⟩
  | .supplied s =>
    .lift ⟨stage, .glyphs [s.mark]⟩
  | .relation (.pair p) =>
    .lift ⟨stage, .glyphs [p.first, p.second]⟩
  | .relation (.cut c) =>
    .lift ⟨stage, .arrow c.src c.tgt⟩
  | .relation (.simplex s) =>
    .lift ⟨stage, .pair s.v0 s.v1⟩

/-- Retraction down-map outcome: either an accepted lower-stage presentation, or typed NON_DESCENT. -/
inductive RetractOutcome where
  | accepted (p : SnPresentation)
  | nonDescent
  deriving Repr, DecidableEq

/-- Retraction down-map r_N: evaluates an input presentation down to stage N. -/
def retractionDownMap (stage : Nat) (p : SnPresentation) : RetractOutcome :=
  match p with
  | .lift l =>
    if l.stage == stage then
      match l.body with
      | .glyphs [] => .accepted (.ground ⟨()⟩)
      | .glyphs [m] => .accepted (.supplied ⟨m⟩)
      | .glyphs [f, s] => .accepted (.relation (.pair ⟨f, s⟩))
      | .arrow src tgt => .accepted (.relation (.cut ⟨src, tgt⟩))
      | .pair v0 v1 => .accepted (.relation (.simplex ⟨v0, v1⟩))
      | _ => .nonDescent
    else
      .nonDescent
  | _ =>
    .nonDescent

end SnCarrier

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/SnSyntax.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/SnSyntax.lean`
- sha256: `fe6292be056e3e853a77f2f0553491cad6255a6edbf8cdfca6e98e3d277575e0`
- words: 560

```lean
/-!
# S(n) Presentation Syntax & Inductive Wire Tokens (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Typed syntax corresponding to the flat S(n) presentation grammar `sn.ebnf`.
No wire parser or Python/Lean equivalence theorem is supplied here.
All types are constructive and Mathlib-free.
-/

namespace SnPresentation

/-- Primitive character tokens: lowercase ASCII letter or decimal digit. -/
inductive Glyph where
  | latin (c : Fin 26)
  | digit (d : Fin 10)
  deriving Repr, DecidableEq

/-- Render a Glyph as a string. -/
def Glyph.toString : Glyph → String
  | .latin c => String.singleton (Char.ofNat ('a'.toNat + c.val))
  | .digit d => s!"{d.val}"

instance : ToString Glyph := ⟨Glyph.toString⟩

/-- Stage S(0): The Ground presentation token `<>`.
    Note: presentation token length is 1, while carrier cardinality is 0. -/
structure GroundToken where
  raw : Unit := ()
  deriving Repr, DecidableEq

def GroundToken.toWire (_ : GroundToken) : String := "<>"

/-- Supplied mark syntax `<a>`; construction of syntax is not admission. -/
structure SuppliedToken where
  mark : Glyph
  deriving Repr, DecidableEq

def SuppliedToken.toWire (s : SuppliedToken) : String :=
  s!"<{s.mark}>"

/-- Stage S(2): Retained pair token `<ab>`. -/
structure RetainedPair where
  first : Glyph
  second : Glyph
  deriving Repr, DecidableEq

def RetainedPair.toWire (p : RetainedPair) : String :=
  s!"<{p.first}{p.second}>"

/-- Directed cut syntax `<a->b>`; endpoint inequality is a separate premise. -/
structure DirectedCut where
  src : Glyph
  tgt : Glyph
  deriving Repr, DecidableEq

def DirectedCut.toWire (c : DirectedCut) : String :=
  s!"<{c.src}->{c.tgt}>"

/-- Stage S(3): Abstract 1-simplex cut `[a,b]`. -/
structure SimplexCut where
  v0 : Glyph
  v1 : Glyph
  deriving Repr, DecidableEq

def SimplexCut.toWire (s : SimplexCut) : String :=
  s!"[{s.v0},{s.v1}]"

/-- Relational token alternatives covering S(2) and S(3). -/
inductive RelationToken where
  | pair (p : RetainedPair)
  | cut (c : DirectedCut)
  | simplex (s : SimplexCut)
  deriving Repr, DecidableEq

def RelationToken.toWire : RelationToken → String
  | .pair p => p.toWire
  | .cut c => c.toWire
  | .simplex s => s.toWire

/-- Inner body enclosure for section lifts and retractions. -/
inductive InnerBody where
  | arrow (src : Glyph) (tgt : Glyph)
  | pair (first : Glyph) (second : Glyph)
  | glyphs (gs : List Glyph)
  deriving Repr, DecidableEq

def InnerBody.toWire : InnerBody → String
  | .arrow src tgt => s!"{src}->{tgt}"
  | .pair f s => s!"{f},{s}"
  | .glyphs gs => String.join (gs.map Glyph.toString)

/-- Stage S(6): Section lift `u_N<inner_body>`. -/
structure SectionLift where
  stage : Nat
  body : InnerBody
  deriving Repr, DecidableEq

def SectionLift.toWire (l : SectionLift) : String :=
  s!"u_{l.stage}<{l.body.toWire}>"

/-- Stage S(6): Retraction down-map `r_N<inner_body>`. -/
structure RetractionMap where
  stage : Nat
  body : InnerBody
  deriving Repr, DecidableEq

def RetractionMap.toWire (r : RetractionMap) : String :=
  s!"r_{r.stage}<{r.body.toWire}>"

/-- Stage S(6): Explicit typed refusal token `NON_DESCENT`. -/
structure NonDescent where
  raw : Unit := ()
  deriving Repr, DecidableEq

def NonDescent.toWire (_ : NonDescent) : String := "NON_DESCENT"

/-- Master S(n) presentation grammar inductive type aligning with `sn_presentation` in `sn.ebnf`. -/
inductive SnPresentation where
  | ground (g : GroundToken)
  | supplied (s : SuppliedToken)
  | relation (r : RelationToken)
  | lift (l : SectionLift)
  | retraction (r : RetractionMap)
  | nonDescent (nd : NonDescent)
  deriving Repr, DecidableEq

def SnPresentation.toWire : SnPresentation → String
  | .ground g => g.toWire
  | .supplied s => s.toWire
  | .relation r => r.toWire
  | .lift l => l.toWire
  | .retraction r => r.toWire
  | .nonDescent nd => nd.toWire

instance : ToString SnPresentation := ⟨SnPresentation.toWire⟩

end SnPresentation

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/SnTheorems.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/SnTheorems.lean`
- sha256: `cb87ca60eb6724a37b8d95a8ee468d0171053eb11cd8c603cbf17ab7762ae8cd`
- words: 599

```lean
import SnSyntax
import SnCarrier

/-!
# S(n) Core Theorems & Epistemic Invariants (Lean 4)

AuthorityEffect: None. GenesisEffect: None.
Formalizes under the declared constructive definitions:
1. Ground demarcation: the supplied example carrier at index zero is empty.
2. Dual Ledger Independence: active survivor count s_n differs from cumulative history ledger |H_n|; at S(4), s_4 = 0 while |H_4| = 5.
3. Old-image retraction for the explicitly typed base presentations.
4. Typed Refusal on Novelty: novel terms retract to nonDescent.
5. A refusal token is refused, without claiming this alone proves non-involution.
6. Irreflexive Witness Distinction: a witnessed irreflexive cut forces distinct endpoints.
-/

namespace SnTheorems

open SnPresentation
open SnCarrier

/-- Theorem 1 (Ground Demarcation):
    The presentation token `<>` has string length > 0, while the carrier cardinality is 0. -/
theorem ground_presentation_vs_carrier :
    GroundToken.toWire ⟨()⟩ = "<>" ∧ carrierCard 0 = 0 := by
  exact ⟨rfl, rfl⟩

/-- Theorem 2 (Dual Ledger Independence):
    At Stage S(4), automorphism orbit closure yields s_4 = 0,
    while cumulative history |H_4| = 5 preserves all historical certificates. -/
theorem dual_ledger_independence_at_stage_4 :
    activeObstructions 4 = 0 ∧ cumulativeHistory 4 = 5 := by
  exact ⟨rfl, rfl⟩

/-- Theorem 3 (Old-Image Retraction Law for Ground Token):
    r_0(u_0(<>)) = accepted(<>). -/
theorem old_image_ground :
    retractionDownMap 0 (sectionLift 0 (.ground ⟨()⟩)) = .accepted (.ground ⟨()⟩) := by
  rfl

/-- Theorem 4 (Old-Image Retraction Law for Supplied Mark):
    r_1(u_1(<a>)) = accepted(<a>). -/
theorem old_image_supplied (g : Glyph) :
    retractionDownMap 1 (sectionLift 1 (.supplied ⟨g⟩)) = .accepted (.supplied ⟨g⟩) := by
  rfl

/-- Theorem 5 (Old-Image Retraction Law for Retained Pair):
    r_2(u_2(<ab>)) = accepted(<ab>). -/
theorem old_image_retained_pair (f s : Glyph) :
    retractionDownMap 2 (sectionLift 2 (.relation (.pair ⟨f, s⟩))) =
      .accepted (.relation (.pair ⟨f, s⟩)) := by
  rfl

/-- Theorem 6 (Old-Image Retraction Law for Directed Cut):
    r_3(u_3(<a->b>)) = accepted(<a->b>). -/
theorem old_image_directed_cut (src tgt : Glyph) :
    retractionDownMap 3 (sectionLift 3 (.relation (.cut ⟨src, tgt⟩))) =
      .accepted (.relation (.cut ⟨src, tgt⟩)) := by
  rfl

/-- Theorem 7 (Old-Image Retraction Law for Simplicial Cut):
    r_3(u_3([a,b])) = accepted([a,b]). -/
theorem old_image_simplex_cut (v0 v1 : Glyph) :
    retractionDownMap 3 (sectionLift 3 (.relation (.simplex ⟨v0, v1⟩))) =
      .accepted (.relation (.simplex ⟨v0, v1⟩)) := by
  rfl

/-- Theorem 8 (Descent Refusal on Mismatched Stage):
    A lift with stage N cannot be retracted by down-map r_M when N ≠ M. -/
theorem descent_refusal_on_mismatched_stage (g : Glyph) :
    retractionDownMap 0 (sectionLift 1 (.supplied ⟨g⟩)) = .nonDescent := by
  rfl

/-- A refusal token is not in the image of a base-presentation section. -/
theorem refusal_token_refused :
    retractionDownMap 0 (.nonDescent ⟨()⟩) = .nonDescent := by
  rfl

/-- Theorem 10 (Irreflexive Witness forces Distinct Endpoints):
    If r is irreflexive and r a b holds, then a ≠ b. -/
theorem irrefl_witness_distinct {α : Type} (r : α → α → Prop) (hirr : ∀ x, ¬ r x x)
    {a b : α} (hab : r a b) : a ≠ b := by
  intro heq
  subst heq
  exact hirr a hab

/-- The declared index-zero carrier really has no elements. -/
theorem ground_carrier_empty (x : Carrier 0) : False := Fin.elim0 x

/-- Uniform old-image law on every base constructor, at every stage index. -/
theorem old_image_base (n : Nat) (p : BasePresentation) :
    retractionDownMap n (sectionLift n p) = .accepted p.toPresentation := by
  cases p with
  | ground g => cases g with | mk u => cases u; simp only [sectionLift, retractionDownMap, BasePresentation.toPresentation, beq_self_eq_true, ↓reduceIte]
  | supplied s => cases s; simp only [sectionLift, retractionDownMap, BasePresentation.toPresentation, beq_self_eq_true, ↓reduceIte]
  | relation r => cases r <;> simp only [sectionLift, retractionDownMap, BasePresentation.toPresentation, beq_self_eq_true, ↓reduceIte]

end SnTheorems

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/TriangleDegree.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/TriangleDegree.lean`
- sha256: `3e83e6fd607cab8b60dc0b79e223ace372a9dd0b3c9400cac28cce323c00d6f1`
- words: 571

```lean
import ChainHomotopy

/-! Attaching an algebraic face with boundary m times the triangle cycle gives
H1 = Z/(m Z), including m=0 and negative m. No surface realization is inferred. -/
namespace PreMssn.TriangleDegree
open Homology TriangleHomology
open Lean.Grind AddCommMonoid AddCommGroup

def faceBoundary (m : Int) : AddHom Int Chain where
  toFun k := diagonal (m*k)
  map_zero := by
    change diagonal (m*0) = diagonal 0
    rw [Int.mul_zero]
  map_add a b := by
    change diagonal (m*(a+b)) = diagonal (m*a) + diagonal (m*b)
    rw [Int.mul_add]
    rfl

def complex (m : Int) : Complex where
  upper := Int
  middle := Chain
  lower := Chain
  boundary := faceBoundary m
  differential := differential
  square_zero _ := (kernel_iff _).mpr rfl

def coordinate : AddHom Chain Int where
  toFun a := a.x
  map_zero := rfl
  map_add _ _ := rfl

def diagonalHom : AddHom Int Chain where
  toFun := diagonal
  map_zero := rfl
  map_add _ _ := rfl

def toInteger (m : Int) : Morphism (complex m) (integerComplex m) where
  upper := AddHom.identity _
  middle := coordinate
  lower := AddHom.zero _ _
  boundary_commutes _ := rfl
  differential_commutes _ := rfl

def fromInteger (m : Int) : Morphism (integerComplex m) (complex m) where
  upper := AddHom.identity _
  middle := diagonalHom
  lower := AddHom.zero _ _
  boundary_commutes _ := rfl
  differential_commutes k := ((kernel_iff (diagonal k)).mpr rfl).symm

def h1Iso (m : Int) : AddIso (Homology (complex m)) (Homology (integerComplex m)) where
  forward := homologyMap (toInteger m)
  backward := homologyMap (fromInteger m)
  left_inverse q := by
    induction q using Quotient.inductionOn with
    | _ z =>
      apply congrArg (quotientProjection (boundaryCycle (complex m)))
      apply Subtype.ext
      exact ((kernel_iff z.val).mp z.property).symm
  right_inverse q := by
    induction q using Quotient.inductionOn with
    | _ z =>
      apply congrArg (quotientProjection (boundaryCycle (integerComplex m)))
      exact Subtype.ext rfl

def cycle (m k : Int) : Cycle (complex m) :=
  ⟨diagonal k, (kernel_iff (diagonal k)).mpr rfl⟩

def cycleClass (m k : Int) : Homology (complex m) :=
  quotientProjection (boundaryCycle (complex m)) (cycle m k)

theorem class_eq_iff (m k l : Int) :
    cycleClass m k = cycleClass m l ↔ ∃ t, k=l+m*t := by
  constructor
  · intro h
    have hi : integerClass m k = integerClass m l := congrArg (h1Iso m).forward h
    exact (integer_class_eq_iff m k l).mp hi
  · intro h
    have hi := (integer_class_eq_iff m k l).mpr h
    exact congrArg (h1Iso m).backward hi

theorem degree_two_torsion : cycleClass 2 1 ≠ 0 ∧ cycleClass 2 1 + cycleClass 2 1 = 0 := by
  constructor
  · intro h
    have hi : integerClass 2 1 = 0 := (congrArg (h1Iso 2).forward h).trans (h1Iso 2).forward.map_zero
    exact integral_two_torsion_nonzero hi
  · have hi := integral_two_torsion_doubles_to_zero
    have h := congrArg (h1Iso 2).backward hi
    have hc : (h1Iso 2).backward (integerClass 2 1) = cycleClass 2 1 := rfl
    rw [(h1Iso 2).backward.map_add, (h1Iso 2).backward.map_zero, hc] at h
    exact h

def classify (m : Int) (a : Chain) : Option Int :=
  if a.x == a.y && a.y == a.z then some (integerRepresentative m a.x) else none

theorem classify_refuses_iff (m : Int) (a : Chain) :
    classify m a = none ↔ differential a ≠ 0 := by
  simp [classify, kernel_coordinates_iff]

theorem classify_diagonal (m k : Int) :
    classify m (diagonal k) = some (integerRepresentative m k) := by
  simp [classify, diagonal]

theorem encoded_classification (m k l : Int) :
    classify m (diagonal k) = classify m (diagonal l) ↔ cycleClass m k = cycleClass m l := by
  rw [classify_diagonal, classify_diagonal, Option.some.injEq,
    ← integer_representative_classifies, integer_class_eq_iff, class_eq_iff]

end PreMssn.TriangleDegree

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/TriangleHomology.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/TriangleHomology.lean`
- sha256: `9151218761964ffc6424be4d796d4addb62beb2698a64196bc3b6b99a6af3653`
- words: 1138

```lean
import GraphHomology

/-! Integral homology of the oriented triangle, before and after attaching its
face. The cycles and boundaries belong to actual chain complexes and the H1
objects are the kernel/image quotient groups constructed in Homology.lean. -/
namespace PreMssn.TriangleHomology
open Lean.Grind
open AddCommMonoid AddCommGroup
open Homology

structure Chain where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

theorem Chain.ext {a b : Chain} (hx : a.x = b.x) (hy : a.y = b.y)
    (hz : a.z = b.z) : a = b := by
  cases a; cases b; simp_all

instance chainGroup : AddCommGroup Chain where
  zero := ⟨0, 0, 0⟩
  add a b := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
  neg a := ⟨-a.x, -a.y, -a.z⟩
  sub a b := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
  add_zero _ := Chain.ext (Int.add_zero _) (Int.add_zero _) (Int.add_zero _)
  add_comm _ _ := Chain.ext (Int.add_comm _ _) (Int.add_comm _ _) (Int.add_comm _ _)
  add_assoc _ _ _ := Chain.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
  neg_add_cancel a := Chain.ext (neg_add_cancel a.x) (neg_add_cancel a.y) (neg_add_cancel a.z)
  sub_eq_add_neg _ _ := Chain.ext Int.sub_eq_add_neg Int.sub_eq_add_neg Int.sub_eq_add_neg

def diagonal (k : Int) : Chain := ⟨k, k, k⟩

def differential : AddHom Chain Chain where
  toFun a := ⟨a.z - a.x, a.x - a.y, a.y - a.z⟩
  map_zero := rfl
  map_add a b := by
    apply Chain.ext
    · change (a.z + b.z) - (a.x + b.x) = (a.z - a.x) + (b.z - b.x)
      omega
    · change (a.x + b.x) - (a.y + b.y) = (a.x - a.y) + (b.x - b.y)
      omega
    · change (a.y + b.y) - (a.z + b.z) = (a.y - a.z) + (b.y - b.z)
      omega

def faceBoundary : AddHom Int Chain where
  toFun := diagonal
  map_zero := rfl
  map_add _ _ := rfl

theorem paper_boundary_matches (a : Chain) :
    (differential a).x = (triangleBoundary a.x a.y a.z).1 ∧
    (differential a).y = (triangleBoundary a.x a.y a.z).2.1 ∧
    (differential a).z = (triangleBoundary a.x a.y a.z).2.2 := ⟨rfl, rfl, rfl⟩

theorem kernel_iff (a : Chain) : differential a = 0 ↔ a = diagonal a.x := by
  constructor
  · intro h
    have hy := congrArg Chain.y h
    have hz := congrArg Chain.z h
    change a.x - a.y = 0 at hy
    change a.y - a.z = 0 at hz
    exact Chain.ext rfl (by change a.y = a.x; omega) (by change a.z = a.x; omega)
  · intro h
    rw [h]
    apply Chain.ext <;> exact Int.sub_self _

theorem kernel_coordinates_iff (a : Chain) :
    differential a = 0 ↔ a.x = a.y ∧ a.y = a.z := by
  rw [kernel_iff]
  constructor
  · intro h
    have hx := congrArg Chain.y h
    have hz := congrArg Chain.z h
    change a.y = a.x at hx
    change a.z = a.x at hz
    exact ⟨hx.symm, hx.trans hz.symm⟩
  · rintro ⟨hxy, hyz⟩
    exact Chain.ext rfl hxy.symm (hxy.trans hyz).symm

/-- Every integral cycle is a unique integer multiple of the oriented cycle. -/
theorem kernel_unique_coordinate (a : Chain) :
    differential a = 0 ↔ ∃ k, a = diagonal k ∧ ∀ j, a = diagonal j → j = k := by
  constructor
  · intro h
    refine ⟨a.x, (kernel_iff a).mp h, ?_⟩
    intro j hj
    exact (congrArg Chain.x hj).symm
  · rintro ⟨k, hk, _⟩
    rw [hk]
    apply Chain.ext <;> exact Int.sub_self _

/-- There are no two-cells: the upper chain group is the zero group PUnit. -/
def unfilledComplex : Complex where
  upper := PUnit
  middle := Chain
  lower := Chain
  boundary := AddHom.zero _ _
  differential := differential
  square_zero _ := rfl

/-- One freely generated two-cell has boundary (1,1,1). -/
def filledComplex : Complex where
  upper := Int
  middle := Chain
  lower := Chain
  boundary := faceBoundary
  differential := differential
  square_zero k := by apply Chain.ext <;> exact Int.sub_self k

def unfilledCycle : AddHom Int (Cycle unfilledComplex) where
  toFun k := ⟨diagonal k, by apply Chain.ext <;> exact Int.sub_self k⟩
  map_zero := rfl
  map_add _ _ := rfl

def cycleCoordinate : AddHom (Cycle unfilledComplex) Int where
  toFun a := a.val.x
  map_zero := rfl
  map_add _ _ := rfl

def toInteger : AddHom (Homology unfilledComplex) Int :=
  quotientDescend (boundaryCycle unfilledComplex) cycleCoordinate (fun _ => rfl)

def fromInteger : AddHom Int (Homology unfilledComplex) :=
  (quotientProjection (boundaryCycle unfilledComplex)).comp unfilledCycle

/-- Actual unfilled triangle H1 is the infinite cyclic additive group. -/
def unfilledH1Iso : AddIso (Homology unfilledComplex) Int where
  forward := toInteger
  backward := fromInteger
  left_inverse q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      apply congrArg (quotientProjection (boundaryCycle unfilledComplex))
      exact Subtype.ext ((kernel_iff a.val).mp a.property).symm
  right_inverse _ := rfl

def unfilledClass (k : Int) := fromInteger k

theorem unfilled_class_eq_iff (k j : Int) :
    unfilledClass k = unfilledClass j ↔ k = j := by
  constructor
  · exact fun h => congrArg toInteger h
  · exact congrArg unfilledClass

theorem unfilled_generator_nonzero : unfilledClass 1 ≠ 0 := by
  intro h
  have bad := congrArg toInteger h
  change (1 : Int) = 0 at bad
  exact (by decide : (1 : Int) ≠ 0) bad

/-- Every filled cycle is the boundary of its unique coordinate times the face. -/
theorem filled_cycle_is_boundary (a : Cycle filledComplex) :
    boundaryCycle filledComplex a.val.x = a :=
  Subtype.ext ((kernel_iff a.val).mp a.property).symm

theorem filled_h1_zero (q : Homology filledComplex) : q = 0 := by
  induction q using Quotient.inductionOn with
  | _ a =>
    exact (quotient_class_zero_iff (boundaryCycle filledComplex) a).mpr
      ⟨a.val.x, filled_cycle_is_boundary a⟩

def filledH1Iso : AddIso (Homology filledComplex) PUnit where
  forward := AddHom.zero _ _
  backward := AddHom.zero _ _
  left_inverse q := (filled_h1_zero q).symm
  right_inverse _ := rfl

def attachment : Morphism unfilledComplex filledComplex where
  upper := AddHom.zero _ _
  middle := AddHom.identity _
  lower := AddHom.identity _
  boundary_commutes _ := rfl
  differential_commutes _ := rfl

theorem attachment_kills_h1 (q : Homology unfilledComplex) :
    homologyMap attachment q = 0 := filled_h1_zero _

theorem attachment_has_no_chain_retraction :
    ¬∃ r : Morphism filledComplex unfilledComplex,
      ∀ a, r.middle (attachment.middle a) = a := by
  rintro ⟨r, fixes⟩
  apply unfilled_generator_nonzero
  apply induced_homology_injective attachment r fixes
  rw [attachment_kills_h1, (homologyMap attachment).map_zero]

/-- Exact cycle coordinate for the bounded replay; noncycles are refused. -/
def classify (filled : Bool) (a : Chain) : Option Int :=
  if a.x == a.y && a.y == a.z then some (if filled then 0 else a.x) else none

theorem classify_unfilled (a : Chain) (h : differential a = 0) :
    classify false a = some (toInteger (quotientProjection (boundaryCycle unfilledComplex)
      ⟨a, h⟩)) := by
  change classify false a = some a.x
  have ha := (kernel_iff a).mp h
  rw [ha]
  simp [classify, diagonal]

theorem classify_filled (a : Chain) (h : differential a = 0) :
    classify true a = some 0 := by
  rw [(kernel_iff a).mp h]
  simp [classify, diagonal]

theorem classify_refuses_iff (filled : Bool) (a : Chain) :
    classify filled a = none ↔ differential a ≠ 0 := by
  simp [classify, kernel_coordinates_iff]

end PreMssn.TriangleHomology

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/UnionComponents.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/UnionComponents.lean`
- sha256: `29d795dba9d3a3b58380a486e37e00e266a397a11ef03c5a43a266670b23bcd8`
- words: 2253

```lean
import GraphExtensions

/-! A terminating component-label algorithm and its carrier-general correctness
proof. Edges are processed by merging two label fibers. Duplicate edges and loops
are retained in the graph. Labels are representatives, with no ordering assumed. -/
namespace PreMssn.UnionComponents
open GraphHomology GraphExtensions
universe u

def EdgeCarrier {A : Type u} : List (A × A) → Type u
  | [] => {_a : A // False}
  | _::es => Sum (EdgeCarrier es) PUnit

def source {A : Type u} : (es : List (A × A)) → EdgeCarrier es → A
  | [], e => False.elim e.property
  | (a,_)::_, .inr _ => a
  | _::es, .inl e => source es e

def target {A : Type u} : (es : List (A × A)) → EdgeCarrier es → A
  | [], e => False.elim e.property
  | (_,b)::_, .inr _ => b
  | _::es, .inl e => target es e

abbrev graph {A : Type u} (es : List (A × A)) : Graph where
  Vertex := A
  Edge := EdgeCarrier es
  source := source es
  target := target es

def merge {A : Type u} [DecidableEq A] (a b x : A) : A :=
  if x=a ∨ x=b then a else x

theorem merge_a {A : Type u} [DecidableEq A] (a b : A) : merge a b a=a := by simp [merge]
theorem merge_b {A : Type u} [DecidableEq A] (a b : A) : merge a b b=a := by simp [merge]

theorem merge_eq_iff {A : Type u} [DecidableEq A] (a b x y : A) :
    merge a b x = merge a b y ↔ x=y ∨ ((x=a ∨ x=b) ∧ (y=a ∨ y=b)) := by
  by_cases hx : x=a ∨ x=b <;> by_cases hy : y=a ∨ y=b
  · simp [merge, hx, hy]
  · simp only [merge, if_pos hx, if_neg hy]
    constructor
    · intro h; exact False.elim (hy (Or.inl h.symm))
    · intro h
      rcases h with h | h
      · exact False.elim (hy (h ▸ hx))
      · exact False.elim (hy h.2)
  · simp only [merge, if_neg hx, if_pos hy]
    constructor
    · intro h; exact False.elim (hx (Or.inl h))
    · intro h
      rcases h with h | h
      · exact False.elim (hx (h ▸ hy))
      · exact False.elim (hx h.1)
  · simp [merge, hx, hy]

def labels {A : Type u} [DecidableEq A] : List (A × A) → A → A
  | [] => fun x => x
  | (a,b)::es => fun x => merge (labels es a) (labels es b) (labels es x)

theorem connected_nil_iff {A : Type u} (x y : A) : Connected (graph []) x y ↔ x=y := by
  constructor
  · intro h
    induction h using Connected.rec (G := graph ([] : List (A × A))) with
    | refl => rfl
    | edge e => exact False.elim e.property
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h; cases h; exact Connected.refl (G := graph []) x

theorem old_connected {A : Type u} (es : List (A × A)) (a b : A) {x y : A}
    (h : Connected (graph es) x y) : Connected (graph ((a,b)::es)) x y := by
  induction h using Connected.rec (G := graph es) with
  | refl v => exact Connected.refl (G := graph ((a,b)::es)) v
  | edge e => exact Connected.edge (G := graph ((a,b)::es)) (.inl e)
  | symm _ ih => exact .symm ih
  | trans _ _ ih hj => exact .trans ih hj

/-- Two vertices receive the same computed label exactly when an undirected
path connects them in the graph containing the supplied edge occurrences. -/
theorem labels_eq_iff_connected {A : Type u} [DecidableEq A]
    (es : List (A × A)) (x y : A) : labels es x = labels es y ↔ Connected (graph es) x y := by
  induction es generalizing x y with
  | nil => exact (connected_nil_iff x y).symm
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    constructor
    · intro h
      rcases (merge_eq_iff _ _ _ _).mp h with same | both
      · exact old_connected es a b ((ih x y).mp same)
      · have hx : Connected (graph ((a,b)::es)) x a := by
          rcases both.1 with hxa | hxb
          · exact old_connected es a b ((ih x a).mp hxa)
          · exact .trans (old_connected es a b ((ih x b).mp hxb))
              (.symm (Connected.edge (G := graph ((a,b)::es)) (.inr PUnit.unit)))
        have hy : Connected (graph ((a,b)::es)) y a := by
          rcases both.2 with hya | hyb
          · exact old_connected es a b ((ih y a).mp hya)
          · exact .trans (old_connected es a b ((ih y b).mp hyb))
              (.symm (Connected.edge (G := graph ((a,b)::es)) (.inr PUnit.unit)))
        exact .trans hx (.symm hy)
    · intro h
      induction h using Connected.rec (G := graph ((a,b)::es)) with
      | refl => rfl
      | edge e =>
        cases e with
        | inr _ => exact (merge_a _ _).trans (merge_b _ _).symm
        | inl e =>
          have old := (ih ((graph es).source e) ((graph es).target e)).mpr
            (Connected.edge (G := graph es) e)
          exact congrArg (merge (labels es a) (labels es b)) old
      | symm _ hi => exact hi.symm
      | trans _ _ hi hj => exact hi.trans hj

theorem labels_eq_iff_h0 {A : Type u} [DecidableEq A]
    (es : List (A × A)) (x y : A) :
    labels es x = labels es y ↔ vertexClass (graph es) x = vertexClass (graph es) y := by
  rw [labels_eq_iff_connected, vertex_class_eq_iff_connected]

/-- Every computed label names its own component; no fictitious label is added. -/
theorem label_idempotent {A : Type u} [DecidableEq A] (es : List (A × A)) (x : A) :
    labels es (labels es x) = labels es x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨a,b⟩
    simp only [labels]
    by_cases h : labels es x = labels es a ∨ labels es x = labels es b
    · have hm : merge (labels es a) (labels es b) (labels es x) = labels es a := if_pos h
      rw [hm, ih, merge_a]
    · have hm : merge (labels es a) (labels es b) (labels es x) = labels es x := if_neg h
      rw [hm, ih, hm]

theorem vertex_connected_to_label {A : Type u} [DecidableEq A]
    (es : List (A × A)) (x : A) : Connected (graph es) x (labels es x) :=
  (labels_eq_iff_connected es x (labels es x)).mp (label_idempotent es x).symm

/-- Choose the first vertex in a declared enumeration with the same label.
The fallback makes this total even if the enumeration omits the queried vertex. -/
def canonical {A : Type u} [DecidableEq A] (es : List (A × A)) (vertices : List A) (x : A) : A :=
  (vertices.find? (fun v => decide (labels es v = labels es x))).getD x

theorem canonical_label {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (x : A) :
    labels es (canonical es vertices x) = labels es x := by
  unfold canonical
  cases h : vertices.find? (fun v => decide (labels es v = labels es x)) with
  | none => rfl
  | some v =>
    change labels es v = labels es x
    exact of_decide_eq_true (List.find?_some (p := fun v => decide (labels es v = labels es x)) h)

theorem canonical_mem {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (x : A) (hx : x ∈ vertices) :
    canonical es vertices x ∈ vertices := by
  unfold canonical
  cases h : vertices.find? (fun v => decide (labels es v = labels es x)) with
  | none => exact hx
  | some v => exact List.mem_of_find?_eq_some h

theorem canonical_eq_iff {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (x y : A) (hx : x ∈ vertices) :
    canonical es vertices x = canonical es vertices y ↔ labels es x = labels es y := by
  constructor
  · intro h
    exact (canonical_label es vertices x).symm.trans
      ((congrArg (labels es) h).trans (canonical_label es vertices y))
  · intro same
    have hf : (fun v => decide (labels es v = labels es x)) =
        (fun v => decide (labels es v = labels es y)) := by rw [same]
    unfold canonical
    rw [hf]
    cases h : vertices.find? (fun v => decide (labels es v = labels es y)) with
    | some v => rfl
    | none =>
      have hn := (List.find?_eq_none.mp h) x hx
      simp [same] at hn

theorem canonical_eq_iff_h0 {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (x y : A) (hx : x ∈ vertices) :
    canonical es vertices x = canonical es vertices y ↔
      vertexClass (graph es) x = vertexClass (graph es) y := by
  rw [canonical_eq_iff es vertices x y hx, labels_eq_iff_h0]

def naturalRoot (n : Nat) (es : List (Nat × Nat)) (x : Nat) : Nat :=
  canonical es (List.range n) x

theorem find_minimum (vertices : List Nat) (p : Nat → Bool)
    (ordered : vertices.Pairwise (· ≤ ·)) {a b : Nat}
    (ha : vertices.find? p = some a) (hb : b ∈ vertices) (pb : p b = true) : a ≤ b := by
  induction vertices with
  | nil => contradiction
  | cons v vs ih =>
    have hs := List.pairwise_cons.mp ordered
    by_cases hv : p v = true
    · have he : v=a := by simpa [List.find?_cons, hv] using ha
      subst a
      rcases List.mem_cons.mp hb with h | h
      · exact Nat.le_of_eq h.symm
      · exact hs.1 b h
    · have htail : vs.find? p = some a := by simpa [List.find?_cons, hv] using ha
      have hb' : b ∈ vs := by
        rcases List.mem_cons.mp hb with h | h
        · subst b; exact False.elim (hv pb)
        · exact h
      exact ih hs.2 htail hb'

theorem range_ordered (n : Nat) : (List.range n).Pairwise (· ≤ ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb
    have he : b=n := by simpa using hb
    subst b
    exact Nat.le_of_lt (List.mem_range.mp ha)

theorem natural_root_minimum (n : Nat) (es : List (Nat × Nat))
    (x y : Nat) (hx : x<n) (hy : y<n) (hxy : Connected (graph es) x y) :
    naturalRoot n es x ≤ y := by
  have same := (labels_eq_iff_connected es x y).mpr hxy
  unfold naturalRoot canonical
  cases h : (List.range n).find? (fun v => decide (labels es v = labels es x)) with
  | none =>
    have hn := (List.find?_eq_none.mp h) x (List.mem_range.mpr hx)
    simp at hn
  | some r =>
    exact find_minimum _ _ (range_ordered n) h (List.mem_range.mpr hy)
      (decide_eq_true same.symm)

theorem canonical_idempotent {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (x : A) (hx : x ∈ vertices) :
    canonical es vertices (canonical es vertices x) = canonical es vertices x :=
  (canonical_eq_iff es vertices (canonical es vertices x) x
    (canonical_mem es vertices x hx)).mpr (canonical_label es vertices x)

abbrev Representative {A : Type u} [DecidableEq A] (es : List (A × A)) (vertices : List A) :=
  {x : A // canonical es vertices x = x}

def componentRepresentative {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (complete : ∀ x, x ∈ vertices) :
    Component (graph es) → Representative es vertices := fun q =>
  Quotient.liftOn q
    (fun x => ⟨canonical es vertices x, canonical_idempotent es vertices x (complete x)⟩)
    (fun x y h => Subtype.ext ((canonical_eq_iff es vertices x y (complete x)).mpr
      ((labels_eq_iff_connected es x y).mpr h)))

theorem representative_component_inverse {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (complete : ∀ x, x ∈ vertices)
    (q : Component (graph es)) :
    component (graph es) (componentRepresentative es vertices complete q).val = q := by
  induction q using Quotient.inductionOn with
  | _ x =>
    apply Quotient.sound
    exact (labels_eq_iff_connected es (canonical es vertices x) x).mp
      (canonical_label es vertices x)

theorem component_representative_inverse {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (complete : ∀ x, x ∈ vertices)
    (r : Representative es vertices) :
    componentRepresentative es vertices complete (component (graph es) r.val) = r :=
  Subtype.ext r.property

/-- The computed representatives form an actual basis for integral H0 when the
supplied finite enumeration covers the vertex carrier. -/
def computedH0Iso {A : Type u} [DecidableEq A]
    (es : List (A × A)) (vertices : List A) (complete : ∀ x, x ∈ vertices) :
    Homology.AddIso (H0 (graph es)) (FreeAbelian.Free (Representative es vertices)) :=
  Homology.AddIso.comp
    (h0ComponentIso (graph es))
    (FiniteCoordinates.carrierIso (componentRepresentative es vertices complete)
      (fun r => component (graph es) r.val)
      (representative_component_inverse es vertices complete)
      (component_representative_inverse es vertices complete))

theorem natural_root_eq_iff_connected (n : Nat) (es : List (Nat × Nat))
    (x y : Nat) (hx : x < n) :
    naturalRoot n es x = naturalRoot n es y ↔ Connected (graph es) x y := by
  rw [naturalRoot, naturalRoot, canonical_eq_iff es (List.range n) x y
    (List.mem_range.mpr hx), labels_eq_iff_connected]

def componentTotals (n : Nat) (es : List (Nat × Nat)) (coefficients : List Int) : List Int :=
  ((List.range n).filter (fun v => naturalRoot n es v == v)).flatMap fun (v : Nat) =>
    [(v : Int), ((List.range n).map fun w =>
      if naturalRoot n es w == v then coefficients.getD w 0 else 0).sum]

end PreMssn.UnionComponents

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/WedgeHomology.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/WedgeHomology.lean`
- sha256: `5c55fa93504b9de79f9f656a8497cd630a1fc206b51ec0634837be3077a33a9b`
- words: 355

```lean
import FreeGroup

/-! The cellular graph with one vertex and two loop edges. Its actual integral
H1 is the free abelian group on the edges and has two integer coordinates.
The free-group commutator has zero image in this homology quotient. Continuous
loop/homotopy comparison is not a premise hidden in these definitions. -/
namespace PreMssn.WedgeHomology
open Lean.Grind
open Homology FreeAbelian GraphHomology GraphExtensions FiniteCoordinates

def wedge : Graph where
  Vertex := PUnit
  Edge := Bool
  source _ := PUnit.unit
  target _ := PUnit.unit

theorem boundary_zero (q : Free Bool) : boundary wedge q = 0 := by
  apply hom_ext (boundary wedge) (AddHom.zero _ _) _ q
  intro e
  exact loop_boundary_zero wedge e rfl

def asCycle : AddHom (Free Bool) (Cycle (graphH1Complex wedge)) where
  toFun q := ⟨q, boundary_zero q⟩
  map_zero := rfl
  map_add _ _ := rfl

def cycleValue : AddHom (Cycle (graphH1Complex wedge)) (Free Bool) where
  toFun q := q.val
  map_zero := rfl
  map_add _ _ := rfl

def toFree : AddHom (Homology (graphH1Complex wedge)) (Free Bool) :=
  quotientDescend (boundaryCycle (graphH1Complex wedge)) cycleValue (fun _ => rfl)

def fromFree : AddHom (Free Bool) (Homology (graphH1Complex wedge)) :=
  (quotientProjection (boundaryCycle (graphH1Complex wedge))).comp asCycle

def wedgeH1Iso : AddIso (Homology (graphH1Complex wedge)) (Free Bool) where
  forward := toFree
  backward := fromFree
  left_inverse q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      apply congrArg (quotientProjection (boundaryCycle (graphH1Complex wedge)))
      exact Subtype.ext rfl
  right_inverse _ := rfl

def edgeNumber (b : Bool) : Fin 2 := if b then 1 else 0
def numberedEdge (i : Fin 2) : Bool := i.val != 0

theorem edge_number_left : ∀ b, numberedEdge (edgeNumber b) = b := by decide +kernel
theorem edge_number_right : ∀ i, edgeNumber (numberedEdge i) = i := by decide +kernel

def wedgeH1Coordinates : AddIso (Homology (graphH1Complex wedge)) (Vector 2) :=
  (wedgeH1Iso.comp (carrierIso edgeNumber numberedEdge edge_number_left edge_number_right)).comp
    (freeFiniteIso 2)

def commutatorClass : Homology (graphH1Complex wedge) :=
  fromFree (FreeGroup.abelianization (FreeGroup.commutator (FreeGroup.gen false) (FreeGroup.gen true)))

theorem commutator_class_zero : commutatorClass = 0 := by
  unfold commutatorClass
  rw [FreeGroup.abelianized_commutator, fromFree.map_zero]

theorem commutator_distinction :
    FreeGroup.commutator (FreeGroup.gen false) (FreeGroup.gen true) ≠ (1 : FreeGroup.Free Bool) ∧
      commutatorClass = 0 :=
  ⟨FreeGroup.two_generator_commutator_nontrivial, commutator_class_zero⟩

end PreMssn.WedgeHomology

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/WordRecovery.lean.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/WordRecovery.lean`
- sha256: `115e34f18cf9097ebca3160c3cac5f7d2ed770bbf40db84c5c021380f2dcf37f`
- words: 1739

```lean
import Paper

/-! The separate word and language contracts in sections 11-12. These are
explicit encoders, partial recoveries, total erasures and renamings, rather than
one unspecified inverse operation. -/
namespace PreMssn.WordRecovery
universe u v

def digitCode (d : Fin 10) : List Bool :=
  [d.val.testBit 3, d.val.testBit 2, d.val.testBit 1, d.val.testBit 0]

def digitValue (a b c d : Bool) : Nat :=
  (if a then 8 else 0) + (if b then 4 else 0) + (if c then 2 else 0) + (if d then 1 else 0)

def decodeDigit (a b c d : Bool) : Option (Fin 10) :=
  if h : digitValue a b c d < 10 then some ⟨digitValue a b c d, h⟩ else none

theorem decode_encoded_digit (d : Fin 10) :
    decodeDigit (d.val.testBit 3) (d.val.testBit 2) (d.val.testBit 1) (d.val.testBit 0) = some d := by
  have all : ∀ d : Fin 10,
      decodeDigit (d.val.testBit 3) (d.val.testBit 2) (d.val.testBit 1) (d.val.testBit 0) = some d := by
    decide +kernel
  exact all d

def encodeDecimal (word : List (Fin 10)) : List Bool := word.flatMap digitCode

def decodeDecimal : List Bool → Option (List (Fin 10))
  | [] => some []
  | a :: b :: c :: d :: rest => do
    let digit ← decodeDigit a b c d
    let tail ← decodeDecimal rest
    return digit :: tail
  | _ => none

theorem decimal_roundtrip (word : List (Fin 10)) :
    decodeDecimal (encodeDecimal word) = some word := by
  induction word with
  | nil => rfl
  | cons d word ih =>
    change decodeDecimal (digitCode d ++ encodeDecimal word) = some (d :: word)
    simp only [digitCode, List.cons_append, List.nil_append, decodeDecimal, decode_encoded_digit]
    change (do let tail ← decodeDecimal (encodeDecimal word); return d :: tail) = some (d :: word)
    rw [ih]
    rfl

theorem decimal_encoding_injective (x y : List (Fin 10))
    (h : encodeDecimal x = encodeDecimal y) : x = y := by
  have back := congrArg decodeDecimal h
  rw [decimal_roundtrip, decimal_roundtrip] at back
  exact Option.some.inj back

theorem decimal_encoding_append (x y : List (Fin 10)) :
    encodeDecimal (x++y) = encodeDecimal x ++ encodeDecimal y := List.flatMap_append

theorem decimal_encoding_length (word : List (Fin 10)) :
    (encodeDecimal word).length = 4 * word.length := by
  induction word with
  | nil => rfl
  | cons d word ih =>
    simp only [encodeDecimal, List.flatMap_cons, List.length_append, digitCode,
      List.length_cons, List.length_nil] at *
    omega

theorem decimal_encoding_not_surjective :
    ¬∀ bits : List Bool, ∃ word, encodeDecimal word = bits := by
  intro onto
  obtain ⟨word, h⟩ := onto [false]
  have size := congrArg List.length h
  rw [decimal_encoding_length] at size
  change 4 * word.length = 1 at size
  omega

theorem map_injective {A : Type u} {B : Type v} (f : A → B)
    (injective : ∀ a b, f a = f b → a = b) (x y : List A)
    (h : x.map f = y.map f) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y => contradiction
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      have head := injective a b (List.cons.inj h).1
      have tail := ih y (List.cons.inj h).2
      rw [head, tail]

theorem renaming_inverse_iff_bijective {A : Type u} {B : Type v} (f : A → B) :
    (∃ g : B → A, (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b)) ↔
    ((∀ a a', f a = f a' → a = a') ∧ (∀ b, ∃ a, f a = b)) := by
  constructor
  · rintro ⟨g, left, right⟩
    refine ⟨?_, fun b => ⟨g b, right b⟩⟩
    intro a a' h
    rw [← left a, ← left a', h]
  · rintro ⟨injective, onto⟩
    classical
    let g : B → A := fun b => Classical.choose (onto b)
    have right : ∀ b, f (g b) = b := fun b => Classical.choose_spec (onto b)
    exact ⟨g, fun a => injective _ _ (right (f a)), right⟩

theorem renaming_word_roundtrip {A : Type u} {B : Type v} (f : A → B) (g : B → A)
    (left : ∀ a, g (f a) = a) (word : List A) : (word.map f).map g = word := by
  induction word with
  | nil => rfl
  | cons a word ih => simp only [List.map_cons, left, ih]

def Image {A : Type u} {B : Type v} (f : A → B) := {b : B // ∃ a, f a = b}
def intoImage {A : Type u} {B : Type v} (f : A → B) (a : A) : Image f :=
  ⟨f a, ⟨a, rfl⟩⟩

theorem image_recovery_iff_injective {A : Type u} {B : Type v} (f : A → B) :
    (∃ g : Image f → A, ∀ a, g (intoImage f a) = a) ↔
    (∀ a a', f a = f a' → a = a') := by
  constructor
  · rintro ⟨g, left⟩ a a' h
    have eq : intoImage f a = intoImage f a' := Subtype.ext h
    rw [← left a, ← left a', eq]
  · intro injective
    classical
    refine ⟨fun b => Classical.choose b.property, ?_⟩
    intro a
    apply injective
    exact Classical.choose_spec (intoImage f a).property

def embed {B : Type u} (old : B → Prop) (word : List {b // old b}) : List B :=
  word.map Subtype.val

theorem embed_injective {B : Type u} (old : B → Prop) (x y : List {b // old b})
    (h : embed old x = embed old y) : x = y :=
  map_injective Subtype.val (fun _ _ eq => Subtype.ext eq) x y h

def includeLanguage {B : Type u} (old : B → Prop)
    (language : List {b // old b} → Prop) (word : List B) : Prop :=
  ∃ source, embed old source = word ∧ language source

def restrictLanguage {B : Type u} (old : B → Prop)
    (language : List B → Prop) (word : List {b // old b}) : Prop :=
  language (embed old word)

theorem language_retraction {B : Type u} (old : B → Prop)
    (language : List {b // old b} → Prop) :
    restrictLanguage old (includeLanguage old language) = language := by
  funext word
  apply propext
  constructor
  · rintro ⟨source, same, h⟩
    exact (embed_injective old source word same) ▸ h
  · intro h
    exact ⟨word, rfl, h⟩

def recoverWord {B : Type u} (old : B → Prop) [DecidablePred old] :
    List B → Sum (List {b // old b}) Unit
  | [] => .inl []
  | b :: word =>
    if h : old b then
      match recoverWord old word with
      | .inl tail => .inl (⟨b, h⟩ :: tail)
      | .inr _ => .inr ()
    else .inr ()

theorem recover_old_word {B : Type u} (old : B → Prop) [DecidablePred old]
    (word : List {b // old b}) : recoverWord old (embed old word) = .inl word := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    simp only [embed, List.map_cons, recoverWord, dif_pos b.property] at *
    rw [ih]

theorem recover_word_sound {B : Type u} (old : B → Prop) [DecidablePred old]
    (word : List B) (source : List {b // old b})
    (h : recoverWord old word = .inl source) : embed old source = word := by
  induction word generalizing source with
  | nil =>
    have eq : [] = source := Sum.inl.inj h
    rw [← eq]
    rfl
  | cons b word ih =>
    by_cases hb : old b
    · cases ht : recoverWord old word with
      | inl tail =>
        have eq : (⟨b, hb⟩ :: tail) = source := by simpa [recoverWord, hb, ht] using h
        rw [← eq]
        change b :: embed old tail = b :: word
        rw [ih tail ht]
      | inr refusal => simp [recoverWord, hb, ht] at h
    · simp [recoverWord, hb] at h

theorem recover_word_refuses_iff {B : Type u} (old : B → Prop) [DecidablePred old]
    (word : List B) :
    recoverWord old word = .inr () ↔ ¬∃ source, embed old source = word := by
  constructor
  · intro refused
    rintro ⟨source, same⟩
    have back := recover_old_word old source
    rw [same, refused] at back
    contradiction
  · intro offImage
    cases h : recoverWord old word with
    | inl source => exact False.elim (offImage ⟨source, recover_word_sound old word source h⟩)
    | inr refusal => cases refusal; rfl

def eraseWord {B : Type u} (old : B → Prop) [DecidablePred old]
    (word : List B) : List {b // old b} :=
  word.filterMap (fun b => if h : old b then some ⟨b, h⟩ else none)

theorem erasure_homomorphism {B : Type u} (old : B → Prop) [DecidablePred old]
    (x y : List B) : eraseWord old (x++y) = eraseWord old x ++ eraseWord old y :=
  List.filterMap_append

theorem erasure_recovers_old {B : Type u} (old : B → Prop) [DecidablePred old]
    (word : List {b // old b}) : eraseWord old (embed old word) = word := by
  induction word with
  | nil => rfl
  | cons b word ih =>
    simp only [embed, List.map_cons, eraseWord, List.filterMap_cons, dif_pos b.property] at *
    rw [ih]

theorem erasure_loses_new {B : Type u} (old : B → Prop) [DecidablePred old]
    (b : B) (new : ¬old b) : eraseWord old [b] = [] := by
  simp [eraseWord, new]

structure EdgeSyntax (A : Type u) where
  first : A
  arrow : Bool
  last : A

def decodeEdge {A : Type u} (e : EdgeSyntax A) : A × A :=
  if e.arrow then (e.first, e.last) else (e.last, e.first)

def reverseEdge {A : Type u} (e : EdgeSyntax A) : EdgeSyntax A :=
  ⟨e.last, !e.arrow, e.first⟩

theorem reverse_edge_preserves_direction {A : Type u} (e : EdgeSyntax A) :
    decodeEdge (reverseEdge e) = decodeEdge e := by
  cases e with
  | mk a direction b => cases direction <;> rfl

def reverseTrace {A : Type u} (trace : List (EdgeSyntax A)) := trace.reverse.map reverseEdge

theorem reversed_edge_list {A : Type u} (trace : List (EdgeSyntax A)) :
    (reverseTrace trace).map decodeEdge = (trace.map decodeEdge).reverse := by
  simp only [reverseTrace, List.map_map]
  have h : decodeEdge ∘ reverseEdge = (decodeEdge : EdgeSyntax A → A × A) :=
    funext reverse_edge_preserves_direction
  rw [h, List.map_reverse]

theorem reversal_preserves_edge_multiset {A : Type u} (trace : List (EdgeSyntax A)) :
    ((reverseTrace trace).map decodeEdge).Perm (trace.map decodeEdge) := by
  rw [reversed_edge_list]
  exact List.reverse_perm _

end PreMssn.WordRecovery

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/build_deposit_zip.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/build_deposit_zip.py`
- sha256: `fc21f6119be966f4c3acfce58164e4d5b22360c0603081727cf5c6639a604675`
- words: 375
- also_byte_identical:
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/coda/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/coda_gtla/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/fda/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/foc/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/mur/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/or/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/scripts/build_deposit_zip.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/scripts/build_deposit_zip.py`
  - `atlas/archive/100_cognitive_warfare/020_contextual_prediction_and_self_certification/scripts/build_deposit_zip.py`
  - `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/scripts/build_deposit_zip.py`

```python
#!/usr/bin/env python3
"""Build the publishable archive from the pinned set, and nothing else.

The deposit IS the SHA256SUMS-pinned file list.
"""

from __future__ import annotations

import datetime
import hashlib
import re
import sys
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import read_manifest, safe_path

ROOT = Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "SHA256SUMS"
# The dated archive name determines its fixed member timestamp.


def default_archive_name() -> str:
    today_str = datetime.date.today().isoformat()
    return f"{ROOT.name}_{today_str}.zip"


def sha256_of(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def parse_manifest(manifest_path: Path = MANIFEST, root: Path = ROOT) -> list[tuple[str, str]]:
    return read_manifest(root, manifest_path)


def build_archive(out: Path, entries: list[tuple[str, str]]) -> None:
    """Write the fixed-order, fixed-metadata public archive."""
    seen: set[str] = set()
    for relative, digest in entries:
        path = safe_path(ROOT, relative)
        if relative.casefold() in seen:
            raise ValueError(f"duplicate archive member: {relative}")
        seen.add(relative.casefold())
        if path.suffix.lower() == ".zip" or sha256_of(path) != digest:
            raise ValueError(f"invalid archive input: {relative}")
    match = re.fullmatch(rf"{re.escape(ROOT.name)}_(\d{{4}}-\d{{2}}-\d{{2}})\.zip", out.name)
    if match is None or out.is_symlink():
        raise ValueError("archive output must be a dated regular release ZIP")
    day = datetime.date.fromisoformat(match.group(1))
    zip_date = (day.year, day.month, day.day, 12, 0, 0)
    out.parent.mkdir(parents=True, exist_ok=True)
    prefix = ROOT.name
    members = sorted(entries + [("SHA256SUMS", "")])
    with zipfile.ZipFile(
        out, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        for rel, _ in members:
            info = zipfile.ZipInfo(f"{prefix}/{rel}", date_time=zip_date)
            info.create_system = 3
            info.compress_type = zipfile.ZIP_DEFLATED
            info.external_attr = 0o100644 << 16
            archive.writestr(info, (ROOT / rel).read_bytes(), compresslevel=9)


def main(argv: list[str]) -> int:
    try:
        entries = parse_manifest()
    except ValueError as error:
        print(f"FAIL: {error}", file=sys.stderr)
        return 1

    problems: list[str] = []
    for rel, digest in entries:
        p = ROOT / rel
        if not p.is_file():
            problems.append(f"missing: {rel}")
        elif sha256_of(p) != digest:
            problems.append(f"hash mismatch: {rel}")
    if problems:
        for p in problems:
            print(f"FAIL: {p}", file=sys.stderr)
        print("refusing to build an archive from a tree that does not match its manifest")
        return 1

    if "--out" in argv:
        index = argv.index("--out")
        if index + 1 >= len(argv):
            print("FAIL: --out requires a path", file=sys.stderr)
            return 2
        out = Path(argv[index + 1])
    else:
        out = ROOT / default_archive_name()
    build_archive(out, entries)

    size = out.stat().st_size
    print(f"wrote {out} -- {len(entries) + 1} files, {size / 1024:.0f} KB")
    print("contains exactly the pinned set; no build output, caches or scratch.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/build_pdf.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/build_pdf.py`
- sha256: `9d8a000a7420dfbcb0d1688b86e000ff7f18ccfcf584d7222764e5ece7747d1d`
- words: 522

```python
"""Build the manuscript with Pandoc and three XeLaTeX passes.

The generated TeX is standalone. Missing glyphs and overfull boxes fail the
build even when the TeX engine exits successfully.
"""
from pathlib import Path
import hashlib
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def build():
    source = (ROOT / "paper.md").read_text(encoding="utf-8")
    source = re.sub(r"\A---\n.*?\n---\n", "", source, count=1, flags=re.S)
    header = """<div align="center"># From Pre-Genesis to MSS-N</div>
<div align="center">Jeremy H. Carroll</div>
<div align="center">2026-10-09</div>
<div align="center">Version 1.0.0</div>"""
    if header not in source:
        raise RuntimeError("Manuscript title block does not match the PDF header")
    source = source.replace(header, r"""\begin{center}
{\LARGE\bfseries From Pre-Genesis to MSS-N\par}
Jeremy H. Carroll\par
2026-10-09\par
Version 1.0.0\par
\end{center}""")
    # Relative companion files remain relative to the paper package; the
    # historical source references in the manuscript already use pinned URLs.
    subprocess.run(["pandoc", "--standalone", "--from",
                        "markdown+tex_math_dollars+tex_math_single_backslash+raw_tex+pipe_tables",
                        "--to", "latex", "--pdf-engine", "xelatex", "--no-highlight",
                        "-V", "geometry:margin=25mm", "-V", "fontsize=11pt",
                        "-V", "mainfont=Latin Modern Roman", "-V", "monofont=Latin Modern Mono",
                        "-V", "colorlinks=true", "-o", str(ROOT / "paper.tex")],
                   input=source, text=True, encoding="utf-8", check=True)
    text = (ROOT / "paper.tex").read_text(encoding="utf-8")
    source_sha = hashlib.sha256((ROOT / "paper.md").read_bytes()).hexdigest()
    text = f"% manuscript-sha256: {source_sha}\n" + text
    # xurl permits breaks in long theorem names and commit hashes without
    # shrinking mathematical text or changing manuscript content.
    text = re.sub(r"\\texttt\{([A-Za-z0-9._/\\-]+)\}",
                  lambda m: r"\nolinkurl{" + m[1].replace(r"\_", "_") + "}", text)
    text = text.replace(r"\begin{document}", r"""\usepackage{xurl}
\usepackage{newunicodechar}
\usepackage{needspace}
\usepackage{pdflscape}
\newunicodechar{∎}{\ensuremath{\square}}
\newunicodechar{→}{\ensuremath{\to}}
\newunicodechar{←}{\ensuremath{\leftarrow}}
\newunicodechar{↦}{\ensuremath{\mapsto}}
\newunicodechar{≠}{\ensuremath{\ne}}
\newunicodechar{⊆}{\ensuremath{\subseteq}}
\newunicodechar{∩}{\ensuremath{\cap}}
\newunicodechar{∪}{\ensuremath{\cup}}
\newunicodechar{∅}{\ensuremath{\varnothing}}
\newunicodechar{∈}{\ensuremath{\in}}
\newunicodechar{∉}{\ensuremath{\notin}}
\newunicodechar{⊔}{\ensuremath{\sqcup}}
\newunicodechar{−}{\ensuremath{-}}
\newunicodechar{ε}{\ensuremath{\varepsilon}}
\newunicodechar{α}{\ensuremath{\alpha}}
\newunicodechar{β}{\ensuremath{\beta}}
\newunicodechar{γ}{\ensuremath{\gamma}}
\newunicodechar{²}{\ensuremath{{}^2}}
\newunicodechar{³}{\ensuremath{{}^3}}
\newunicodechar{φ}{\ensuremath{\varphi}}
\newunicodechar{Σ}{\ensuremath{\Sigma}}
\newunicodechar{Γ}{\ensuremath{\Gamma}}
\setlength{\emergencystretch}{3em}
\begin{document}""")
    # Reserve enough room for this inventory; avoid a fixed break that can
    # strand the previous paragraph on an otherwise empty page.
    text = text.replace(r"\subsection{Mechanism inventory}",
                        r"\Needspace{480pt}" + "\n" + r"\subsection{Mechanism inventory}")
    # Keep each short entrance/profile comparison with its introducing heading.
    for heading, reserve in [
        (r"\\subsection\{\d+\. The finite-stage\s+crosswalk\}", 430),
        (r"\\subsection\{\d+\. Profiles, parsers and evidence\s+scope\}", 260),
    ]:
        text = re.sub(heading, lambda m: rf"\Needspace{{{reserve}pt}}" + "\n" + m[0], text)
    # The three-row frozen-status summary should fit on one page.
    text = re.sub(r"\\begin\{longtable\}.*?\\end\{longtable\}",
                  lambda match: (r"\Needspace{100pt}" + "\n"
                                 if "Axis & Final source status" in match[0] else "") + match[0],
                  text, flags=re.S)
    text = text.replace(r"\subsection{Appendix A.",
                        "\\clearpage\n\\begin{landscape}\n" + r"\subsection{Appendix A.")
    def inventory_widths(match):
        block = match[0]
        if "Canonical input" in block and "Start symbol" in block:
            widths = iter(("0.05", "0.20", "0.20", "0.55"))
            block = re.sub(r"\\real\{[0-9.]+\}",
                           lambda _: r"\real{" + next(widths) + "}", block, count=4)
        return block
    text = re.sub(r"\\begin\{longtable\}.*?\\end\{longtable\}",
                  inventory_widths, text, flags=re.S)
    # Keep the four-profile comparison together, including each multiline row.
    # Starred row breaks tell longtable not to split this short comparison.
    text = re.sub(r"\\begin\{longtable\}.*?\\end\{longtable\}",
                  lambda m: m[0].replace(" \\\\", " \\\\*")
                  if "Selected profile" in m[0] else m[0], text, flags=re.S)
    text = text.replace(r"\end{document}", "\\end{landscape}\n" + r"\end{document}")
    (ROOT / "paper.tex").write_text(text, encoding="utf-8", newline="\n")
    with tempfile.TemporaryDirectory(prefix="genesis-pdf-") as directory:
        output = Path(directory)
        for _ in range(3):
            run = subprocess.run(["xelatex", "-interaction=nonstopmode", "-halt-on-error",
                                  "-no-shell-escape", f"-output-directory={output}", "paper.tex"],
                                 cwd=ROOT, capture_output=True, text=True,
                                 encoding="utf-8", errors="replace")
            if run.returncode:
                raise RuntimeError(run.stdout[-6000:] + run.stderr[-2000:])
        log = (output / "paper.log").read_text(encoding="utf-8", errors="replace")
        issues = [line for line in log.splitlines() if "Missing character:" in line or "Overfull" in line]
        if issues:
            raise RuntimeError("\n".join(issues))
        shutil.copyfile(output / "paper.pdf", ROOT / "paper.pdf")
    print("PDF built in three passes; no missing glyphs or overfull boxes")


if __name__ == "__main__":
    build()

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/execute_notebook.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/execute_notebook.py`
- sha256: `96b17b5e2e34f18ad760a24f2b0a23d72b28b34146292c7bc28daf5c5ac2b90c`
- words: 180

```python
"""Replay the exact example cells; only --write updates the notebook."""
from pathlib import Path
import argparse
import json
import os
import sys
import tempfile

import nbformat
from nbclient import NotebookClient

ROOT = Path(__file__).resolve().parents[1]
PATH = ROOT / "jupyter_notebooks/000_pre_genesis_to_mssn_walkthrough.ipynb"

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    stored = nbformat.read(PATH, as_version=4)
    notebook = nbformat.read(PATH, as_version=4)
    with tempfile.TemporaryDirectory(prefix="pre-mssn-kernel-") as kernel:
        directory = Path(kernel) / "kernels/pre-mssn-python"
        directory.mkdir(parents=True)
        (directory / "kernel.json").write_text(json.dumps(dict(
            argv=[sys.executable, "-m", "ipykernel_launcher", "-f", "{connection_file}"],
            display_name="Pre-MSSN Python", language="python")), encoding="utf-8")
        previous = os.environ.get("JUPYTER_PATH")
        os.environ["JUPYTER_PATH"] = kernel + (os.pathsep + previous if previous else "")
        try:
            NotebookClient(notebook, timeout=300, kernel_name="pre-mssn-python",
                           resources={"metadata": {"path": str(ROOT)}}).execute()
        finally:
            if previous is None:
                os.environ.pop("JUPYTER_PATH", None)
            else:
                os.environ["JUPYTER_PATH"] = previous
    if args.write:
        nbformat.write(notebook, PATH)
        count = sum(c.cell_type == "code" for c in notebook.cells)
        print(f"Executed and stored {count} code cells without errors")
    else:
        before = [(c.execution_count, c.outputs) for c in stored.cells if c.cell_type == "code"]
        after = [(c.execution_count, c.outputs) for c in notebook.cells if c.cell_type == "code"]
        if before != after:
            raise ValueError("Fresh notebook execution differs from stored outputs")
        print(f"Fresh execution matches all {len(after)} stored code cells; payload unchanged")

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/regen_sha256sums.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/scripts/regen_sha256sums.py`
- sha256: `2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f`
- words: 294
- also_byte_identical:
  - `atlas/archive/030_genesis/scripts/regen_sha256sums.py`
  - `atlas/archive/070_pea/120_operator_lifts_trace_metrics_and_representation_limits/scripts/regen_sha256sums.py`
  - `atlas/archive/070_pea/160_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/scripts/regen_sha256sums.py`
  - `atlas/archive/070_pea/170_finite_authority_and_non_terminal_computation/scripts/regen_sha256sums.py`
  - `atlas/archive/070_pea/180_the_anomalon_boundary/scripts/regen_sha256sums.py`
  - `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/scripts/regen_sha256sums.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/wd2_standalone/scripts/regen_sha256sums.py`
  - `atlas/archive/100_cognitive_warfare/010_relational_reasoning_and_rsi_impossibility/scripts/regen_sha256sums.py`
  - `atlas/archive/100_cognitive_warfare/020_contextual_prediction_and_self_certification/scripts/regen_sha256sums.py`
  - `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/scripts/regen_sha256sums.py`

```python
#!/usr/bin/env python3
"""Deterministically (re)generate or verify deposit checksum manifests.

A hash match certifies byte identity, not a mathematical claim.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from deposit_paths import walk_files

MANIFEST_NAME = "MANIFEST.sha256"
SUMS_NAME = "SHA256SUMS"

EXCLUDED_DIRS = {
    ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
    ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
    "dist", "build", "htmlcov", "dev_rips", "rt", "target",
    "b", "scratch",
    "_support", "evidence", "reconstruction_v1",
}
EXCLUDED_SUFFIXES = {".pyc", ".pyo", ".tmp", ".zip", ".log"}
EXCLUDED_NAMES = {
    ".coverage",
    ".env",
    MANIFEST_NAME,
    SUMS_NAME,
    "DEPOSIT_CHECKLIST.md",
    ".gitkeep",
}


def package_root() -> Path:
    return Path(__file__).resolve().parent.parent


def iter_files(root: Path) -> list[Path]:
    return walk_files(root, EXCLUDED_DIRS, EXCLUDED_NAMES, EXCLUDED_SUFFIXES)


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

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/tools/rebuild_release.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/tools/rebuild_release.py`
- sha256: `28eeba5048be2e35bceb42169253dfce42d35b4e0d1a5738ce361d7c932bc186`
- words: 1261

```python
#!/usr/bin/env python3
"""Refresh and verify a paper package's pinned deterministic release archive.

The existing MANIFEST.sha256 defines the release file set. This tool updates
hashes for that set, writes SHA256SUMS, and rebuilds the package's single ZIP.
An explicit ``--include`` extends that set with a package-relative file. A hash
match certifies byte identity only; it does not promote any claim.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import io
import json
import re
import stat
import tempfile
import zipfile
from pathlib import Path, PurePosixPath

LINE = re.compile(r"^([0-9a-f]{64})  (.+)$")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _is_reparse(path: Path) -> bool:
    try:
        attributes = path.lstat()
    except FileNotFoundError:
        return False
    return path.is_symlink() or bool(
        getattr(attributes, "st_file_attributes", 0) & 0x400
    )


def _regular_control(path: Path) -> None:
    attributes = path.lstat()
    if not stat.S_ISREG(attributes.st_mode) or _is_reparse(path):
        raise ValueError(f"non-regular release control: {path.name}")


def safe_file(package: Path, relative: str) -> Path:
    pure = PurePosixPath(relative)
    if pure.is_absolute() or not pure.parts or any(part in {"", ".", ".."} for part in pure.parts):
        raise ValueError(f"unsafe manifest path: {relative}")
    path = package.joinpath(*pure.parts)
    try:
        path.resolve(strict=False).relative_to(package.resolve())
    except ValueError as error:
        raise ValueError(f"escaping manifest path: {relative}") from error
    cursor = package
    for part in pure.parts:
        cursor /= part
        if _is_reparse(cursor):
            raise ValueError(f"reparse point in manifest path: {relative}")
    if path.suffix.lower() == ".zip":
        raise ValueError(f"unsupported manifest path: {relative}")
    return path


def read_manifest(path: Path, package: Path) -> list[tuple[str, str]]:
    _regular_control(path)
    entries: list[tuple[str, str]] = []
    seen: set[str] = set()
    for lineno, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not raw or raw.startswith("#"):
            continue
        match = LINE.fullmatch(raw)
        if match is None:
            raise ValueError(f"malformed {path.name} line {lineno}")
        digest, relative = match.groups()
        folded = relative.casefold()
        if folded in seen:
            raise ValueError(f"duplicate {path.name} path: {relative}")
        seen.add(folded)
        safe_file(package, relative)
        entries.append((relative, digest))
    if not entries:
        raise ValueError(f"empty manifest: {path}")
    return entries


def render(entries: list[tuple[str, str]]) -> bytes:
    return ("\n".join(f"{digest}  {relative}" for relative, digest in entries) + "\n").encode()


def current_entries(
    package: Path, includes: tuple[str, ...] = ()
) -> list[tuple[str, str]]:
    paths: list[str] = []
    sys_path = package / "code" / "deposit_paths.py"
    if sys_path.is_file():
        import importlib.util
        spec = importlib.util.spec_from_file_location("deposit_paths", sys_path)
        if spec and spec.loader:
            dp = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(dp)
            excluded_dirs = {
                ".git", ".venv", "venv", "__pycache__", ".pytest_cache",
                ".mypy_cache", ".ruff_cache", ".ipynb_checkpoints", ".lake",
                "dist", "build", "htmlcov", "dev_rips", "rt", "target", "b", "scratch",
                "_support", "evidence", "reconstruction_v1",
            }
            excluded_names = {"SHA256SUMS", "MANIFEST.sha256", ".coverage", ".env", "DEPOSIT_CHECKLIST.md", ".gitkeep"}
            excluded_suffixes = {".zip", ".pyc", ".pyo", ".tmp", ".log"}
            paths = [p.relative_to(package).as_posix() for p in dp.walk_files(package, excluded_dirs, excluded_names, excluded_suffixes)]
    elif (package / "MANIFEST.sha256").is_file():
        paths = [relative for relative, _ in read_manifest(package / "MANIFEST.sha256", package)]

    folded = {relative.casefold(): relative for relative in paths}
    for relative in includes:
        safe_file(package, relative)
        prior = folded.get(relative.casefold())
        if prior is not None and prior != relative:
            raise ValueError(f"case-folded include collision: {relative} and {prior}")
        if prior is None:
            paths.append(relative)
            folded[relative.casefold()] = relative
    paths.sort()
    refreshed: list[tuple[str, str]] = []
    for relative in paths:
        path = safe_file(package, relative)
        if not path.is_file():
            raise ValueError(f"missing release file: {relative}")
        refreshed.append((relative, sha256_file(path)))
    return refreshed


def archive_path(package: Path) -> Path:
    archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(archives) == 1 and not archives[0].is_symlink():
        return archives[0]
    if archives:
        raise ValueError(f"expected one regular release ZIP, found {[p.name for p in archives]}")
    return dated_archive_path(package)


def release_date(package: Path) -> datetime.date:
    """Read the declared release date; rebuilding never advances the calendar."""
    metadata_path = package / "zenodo_metadata.json"
    _regular_control(metadata_path)
    metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
    raw = metadata.get("publication_date")
    if not isinstance(raw, str):
        raise ValueError("metadata publication_date must be an ISO date")
    day = datetime.date.fromisoformat(raw)
    if day.isoformat() != raw or not 1980 <= day.year <= 2107:
        raise ValueError("metadata publication_date must be a canonical ZIP-compatible ISO date")
    return day


def dated_archive_path(package: Path) -> Path:
    return package / f"{package.name}_{release_date(package).isoformat()}.zip"


def zip_date_from_name(package: Path, archive: Path) -> tuple[int, int, int, int, int, int]:
    match = re.fullmatch(rf"{re.escape(package.name)}_(\d{{4}}-\d{{2}}-\d{{2}})\.zip", archive.name)
    if match is None:
        raise ValueError(f"noncanonical release ZIP name: {archive.name}")
    day = datetime.date.fromisoformat(match.group(1))
    return (day.year, day.month, day.day, 12, 0, 0)


def refresh(package: Path, includes: tuple[str, ...] = ()) -> None:
    old_archives = sorted(p for p in package.glob("*.zip") if not p.name.startswith("."))
    if len(old_archives) > 1 or any(p.is_symlink() for p in old_archives):
        raise ValueError("expected at most one regular release ZIP before refresh")
    for old in old_archives:
        zip_date_from_name(package, old)
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    for control in (manifest, sums):
        if control.exists() or _is_reparse(control):
            _regular_control(control)
    target_archive = dated_archive_path(package)
    for old in old_archives:
        _regular_control(old)
    entries = current_entries(package, includes)
    manifest.write_bytes(render(entries))
    sums_entries = entries + [(manifest.name, sha256_file(manifest))]
    sums_entries.sort(key=lambda item: item[0])
    sums.write_bytes(render(sums_entries))
    archive_entries = list(sums_entries)
    archive_entries.append((sums.name, sha256_file(sums)))
    archive_entries.sort(key=lambda item: item[0])
    build_archive(package, target_archive, archive_entries)
    for old in old_archives:
        if old != target_archive:
            old.unlink()


def build_archive(
    package: Path, archive_path_: Path, entries: list[tuple[str, str]]
) -> None:
    with tempfile.NamedTemporaryFile(
        prefix=f".{archive_path_.stem}-", suffix=".zip", dir=package, delete=False
    ) as handle:
        temporary = Path(handle.name)
    try:
        with zipfile.ZipFile(
            temporary, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
        ) as archive:
            _write_archive_entries(archive, package, entries, zip_date_from_name(package, archive_path_))
        temporary.replace(archive_path_)
    finally:
        temporary.unlink(missing_ok=True)


def _write_archive_entries(
    archive: zipfile.ZipFile,
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> None:
    for relative, expected in sorted(entries):
        path = safe_file(package, relative)
        data = path.read_bytes()
        if sha256_bytes(data) != expected:
            raise ValueError(f"hash changed while building archive: {relative}")
        info = zipfile.ZipInfo(f"{package.name}/{relative}", date_time=zip_date)
        info.create_system = 3
        info.compress_type = zipfile.ZIP_DEFLATED
        info.external_attr = 0o100644 << 16
        archive.writestr(info, data, compresslevel=9)


def _canonical_archive_bytes(
    package: Path,
    entries: list[tuple[str, str]],
    zip_date: tuple[int, int, int, int, int, int],
) -> bytes:
    output = io.BytesIO()
    with zipfile.ZipFile(
        output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9
    ) as archive:
        _write_archive_entries(archive, package, entries, zip_date)
    return output.getvalue()


def validate(package: Path) -> list[str]:
    errors: list[str] = []
    manifest = package / "MANIFEST.sha256"
    sums = package / "SHA256SUMS"
    try:
        manifest_entries = read_manifest(manifest, package)
        sums_entries = read_manifest(sums, package)
    except (OSError, UnicodeError, ValueError) as error:
        return [str(error)]

    for path, entries in ((manifest, manifest_entries), (sums, sums_entries)):
        if path.read_bytes() != render(sorted(entries)):
            errors.append(f"noncanonical manifest ordering or encoding: {path.name}")
    expected_sums = {relative: digest for relative, digest in manifest_entries}
    expected_sums[manifest.name] = sha256_file(manifest)
    if dict(sums_entries) != dict(sorted(expected_sums.items())):
        errors.append("SHA256SUMS does not equal MANIFEST.sha256 plus its digest")
    for relative, digest in sums_entries:
        path = safe_file(package, relative)
        if not path.is_file():
            errors.append(f"missing release file: {relative}")
        elif sha256_file(path) != digest:
            errors.append(f"local hash mismatch: {relative}")

    try:
        archive_path_ = archive_path(package)
        if not archive_path_.is_file():
            errors.append(f"missing release archive: {archive_path_}")
            return errors
        _regular_control(archive_path_)
        expected_zip_date = zip_date_from_name(package, archive_path_)
        release_day = datetime.date(*expected_zip_date[:3]).isoformat()
        if release_date(package).isoformat() != release_day:
            errors.append("metadata publication_date differs from release ZIP date")
        cff_path = package / "CITATION.cff"
        if cff_path.is_file():
            match = re.search(r"(?m)^date-released:\s*(\d{4}-\d{2}-\d{2})\s*$", cff_path.read_text(encoding="utf-8"))
            if match is not None and match.group(1) != release_day:
                errors.append("CITATION.cff date-released differs from release ZIP date")
        with zipfile.ZipFile(archive_path_) as archive:
            infos = archive.infolist()
            names = [info.filename for info in infos]
            archive_entries = list(sums_entries)
            archive_entries.append(("SHA256SUMS", sha256_file(sums)))
            archive_entries.sort(key=lambda item: item[0])
            expected_names = [
                f"{package.name}/{relative}" for relative, _ in sorted(archive_entries)
            ]
            if names != expected_names:
                errors.append("ZIP membership or ordering differs from SHA256SUMS")
            if len({name.casefold() for name in names}) != len(names):
                errors.append("ZIP contains duplicate case-folded members")
            for info, (relative, digest) in zip(infos, sorted(archive_entries)):
                pure = PurePosixPath(info.filename)
                if pure.is_absolute() or ".." in pure.parts:
                    errors.append(f"unsafe ZIP member: {info.filename}")
                if info.date_time != expected_zip_date:
                    errors.append(f"noncanonical ZIP timestamp: {info.filename}")
                if sha256_bytes(archive.read(info)) != digest:
                    errors.append(f"ZIP member hash mismatch: {relative}")
        if archive_path_.read_bytes() != _canonical_archive_bytes(
            package, archive_entries, expected_zip_date
        ):
            errors.append("ZIP envelope differs from canonical deterministic build")
    except (OSError, ValueError, zipfile.BadZipFile) as error:
        errors.append(str(error))
    return errors


def main() -> int:
    parser = argparse.ArgumentParser(description="Deterministic release rebuild tool.")
    parser.add_argument("package_path", nargs="?", default=".", help="Paper directory path")
    parser.add_argument("--check", action="store_true")
    parser.add_argument(
        "--include",
        action="append",
        default=[],
        help="package-relative file to add deliberately to each release set",
    )
    args = parser.parse_args()
    package = Path(args.package_path).resolve()
    if not package.is_dir():
        print(f"FAIL: invalid directory: {package}")
        return 1

    try:
        if not args.check:
            refresh(package, tuple(args.include))
        errors = validate(package)
    except (OSError, UnicodeError, ValueError) as error:
        errors = [str(error)]

    if errors:
        for error in errors:
            print(f"FAIL {package.name}: {error}")
        return 1
    print(f"OK {package.name}: manifests and deterministic ZIP agree")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/tools/replay_full_axiom_census.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/tools/replay_full_axiom_census.py`
- sha256: `7e0ea7f1b82e33be938b194c1924497bc3300a0d13b431ecb3c1100c56c59867`
- words: 625

```python
#!/usr/bin/env python3
"""Replay axioms of all declarations in all deposited package-local Lean modules.

Lean enumerates the imported environment and selects declarations by their
defining module, including generated and private declarations. Imported Lean
library declarations are outside this package census. Default replay leaves
the deposited payload unchanged; --write explicitly regenerates the reports.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import re
import subprocess
from pathlib import Path

WHITELIST = {"propext", "Quot.sound", "Classical.choice"}
DEPENDENCY = re.compile(r"^'(.+)' depends on axioms: \[(.*)\]$")
NO_DEPENDENCY = re.compile(r"^'(.+)' does not depend on any axioms$")


def replay(root: Path, write: bool = False) -> int:
    lean = root / "lean4"
    modules = sorted(
        p.relative_to(lean).with_suffix("").as_posix().replace("/", ".")
        for p in lean.rglob("*.lean")
        if not any(part.startswith(".") for part in p.relative_to(lean).parts)
        and p.name not in {"lakefile.lean", "Census.lean", "FullCensus.lean"}
    )
    if not modules or any(not re.fullmatch(r"[A-Za-z0-9_.]+", m) for m in modules):
        raise ValueError("Missing or unsupported package-local module names")
    def source_hashes() -> dict[str, str]:
        return {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in lean.glob("*.lean")
                if p.name not in {"Census.lean", "FullCensus.lean"}}
    before = source_hashes()
    built = subprocess.run(["lake", "build"], cwd=lean, text=True,
                           capture_output=True, timeout=300)
    if built.returncode:
        raise ValueError(built.stdout + built.stderr)
    source = "\n".join(f"import {m}" for m in modules) + "\nimport Lean\n"
    source += "open Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n"
    source += "  let modules : Array Name := #[" + ", ".join(f"`{m}" for m in modules) + "]\n"
    source += '''  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.moduleNames[idx.toNat]! then
        let axioms ← collectAxioms name
        if axioms.isEmpty then
          logInfo m!"'{name}' does not depend on any axioms"
        else
          let names := String.intercalate ", " (axioms.toList.map toString)
          logInfo m!"'{name}' depends on axioms: [{names}]"
'''
    census_path = lean / "FullCensus.lean"
    if write:
        census_path.write_text(source, encoding="utf-8")
    elif not census_path.is_file() or census_path.read_text(encoding="utf-8") != source:
        raise ValueError("FullCensus.lean is missing or stale; regenerate explicitly with --write")
    result = subprocess.run(["lake", "env", "lean", "FullCensus.lean"], cwd=lean,
                            text=True, capture_output=True, timeout=300)
    if result.returncode:
        raise ValueError(result.stdout + result.stderr)
    if source_hashes() != before:
        raise ValueError("Lean sources changed during the compiled census")
    rows = {}
    for line in result.stdout.splitlines():
        match = DEPENDENCY.fullmatch(line)
        empty = NO_DEPENDENCY.fullmatch(line)
        if match:
            name, axioms = match.groups()
            values = {v.strip() for v in axioms.split(",")}
        elif empty:
            name, values = empty.group(1), set()
        else:
            continue
        if name in rows:
            raise ValueError(f"Duplicate declaration: {name}")
        if not values <= WHITELIST:
            raise ValueError(f"Unapproved axioms for {name}: {sorted(values - WHITELIST)}")
        rows[name] = values
    if not rows:
        raise ValueError("Empty Lean declaration census")
    output = ["Full package-local Lean axiom census",
              f"Verification date: {datetime.date.today().isoformat()}",
              "Scope: all environment declarations defined in the listed package-local modules, including private and generated declarations.",
              "Modules: " + ", ".join(modules),
              f"Declarations listed: {len(rows)}",
              "Approved axioms: propext, Quot.sound, Classical.choice",
              "Execution: lake env lean FullCensus.lean exited 0.", ""]
    for name, values in sorted(rows.items()):
        output.append(f"'{name}' depends on axioms: [{', '.join(sorted(values))}]" if values
                      else f"'{name}' does not depend on any axioms")
    report = "\n".join(output) + "\n"
    for name in ("full_axiom_report.txt", "axiom_report.txt"):
        path = lean / name
        if write:
            path.write_text(report, encoding="utf-8")
        else:
            saved = {}
            for line in path.read_text(encoding="utf-8").splitlines():
                dependency = DEPENDENCY.fullmatch(line)
                empty = NO_DEPENDENCY.fullmatch(line)
                if dependency:
                    key = dependency[1]
                    values = {v.strip() for v in dependency[2].split(",")}
                elif empty:
                    key, values = empty[1], set()
                else:
                    continue
                if key in saved:
                    raise ValueError(f"Duplicate saved declaration in {name}: {key}")
                saved[key] = values
            if saved != rows:
                raise ValueError(f"Compiled declaration population differs from {name}")
            header = path.read_text(encoding="utf-8").splitlines()
            if f"Declarations listed: {len(rows)}" not in header or "Modules: " + ", ".join(modules) not in header:
                raise ValueError(f"Saved scope/count header differs from compiled population in {name}")
    print(f"PASS: {len(rows)} package-local declarations; {len(modules)} modules; approved axioms only")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Explicitly regenerate census source and reports")
    parser.add_argument("package", nargs="?", type=Path, default=Path.cwd())
    args = parser.parse_args()
    try:
        return replay(args.package.resolve(), write=args.write)
    except (OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}")
        return 1


if __name__ == "__main__":
    raise SystemExit(main())

```

## `atlas/archive/010_pregenesis_to_minimal_symbol_systems/tools/replay_lean_axiom_census.py.md`

- original: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/tools/replay_lean_axiom_census.py`
- sha256: `c73bf94a0b15a3c7017578f4983a9044f3896609325bda2a7e7ddfba6c44f00d`
- words: 653
- also_byte_identical:
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/coda/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/coda_gtla/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/fda/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/foc/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/mur/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/or/tools/replay_lean_axiom_census.py`
  - `atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/tools/replay_lean_axiom_census.py`
  - `atlas/archive/100_lggr/050_lggr_v_local_green_global_red/tools/replay_lean_axiom_census.py`

```python
#!/usr/bin/env python3
"""Generate and replay named Lean declarations in research paper axiom reports.

The reports are the pinned expected result. The generated ``Census.lean``
imports the package's declared Lake roots and issues one ``#print axioms``
command for every reported declaration. Replay compares declaration names
and normalized axiom sets; it does not infer broader source coverage.
"""

from __future__ import annotations

import argparse
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

DEPENDENCY_LINE = re.compile(r"^'(.+)' depends on axioms: \[(.*)\]$")
NO_DEPENDENCY_LINE = re.compile(r"^'(.+)' does not depend on any axioms$")
HEADER_NUMBER = re.compile(
    r"^(Declarations listed|Declarations with no axioms|"
    r"Declarations with axiom dependencies): (\d+)$"
)
LAKE_ROOTS = re.compile(r"roots\s*:=\s*#\[(.*?)\]", re.DOTALL)
AXIOM_WHITELIST = frozenset({"Quot.sound", "propext", "Classical.choice", "choice"})


@dataclass(frozen=True)
class Declaration:
    name: str
    axioms: frozenset[str]


def _declarations(text: str, source: Path | str) -> list[Declaration]:
    declarations: list[Declaration] = []
    for line in text.splitlines():
        no_dependency = NO_DEPENDENCY_LINE.fullmatch(line)
        dependency = DEPENDENCY_LINE.fullmatch(line)
        if no_dependency is not None:
            declarations.append(Declaration(no_dependency.group(1), frozenset()))
        elif dependency is not None:
            axioms = frozenset(
                axiom.strip() for axiom in dependency.group(2).split(",") if axiom.strip()
            )
            if not axioms:
                raise ValueError(f"empty axiom list in {source}: {line}")
            declarations.append(Declaration(dependency.group(1), axioms))
    names = [declaration.name for declaration in declarations]
    if len(names) != len(set(names)):
        raise ValueError(f"duplicate declaration in {source}")
    return declarations


def parse_report(paper_dir: Path) -> list[Declaration]:
    report = paper_dir / "lean4" / "axiom_report.txt"
    if not report.is_file():
        raise FileNotFoundError(f"axiom_report.txt not found at {report}")
    text = report.read_text(encoding="utf-8")
    declarations = _declarations(text, report)
    header_matches = [
        match
        for line in text.splitlines()
        if (match := HEADER_NUMBER.fullmatch(line)) is not None
    ]
    headers = {match.group(1): int(match.group(2)) for match in header_matches}
    required = {
        "Declarations listed",
        "Declarations with no axioms",
        "Declarations with axiom dependencies",
    }
    if len(header_matches) == len(required) and headers.keys() == required:
        without_axioms = sum(not declaration.axioms for declaration in declarations)
        with_axioms = len(declarations) - without_axioms
        actual_counts = (len(declarations), without_axioms, with_axioms)
        reported_counts = (
            headers["Declarations listed"],
            headers["Declarations with no axioms"],
            headers["Declarations with axiom dependencies"],
        )
        if actual_counts != reported_counts:
            raise ValueError(
                f"report counts disagree in {report}: {reported_counts} != {actual_counts}"
            )
    return declarations


def import_roots(paper_dir: Path) -> list[str]:
    lean_root = paper_dir / "lean4"
    lakefile = lean_root / "lakefile.lean"
    if not lakefile.is_file():
        return ["Core"]
    text = lakefile.read_text(encoding="utf-8")
    match = LAKE_ROOTS.search(text)
    if match is not None:
        roots = re.findall(r"`([A-Za-z0-9_.]+)", match.group(1))
        if roots:
            return roots
    lean_files = sorted(f.stem for f in lean_root.glob("*.lean") if f.name not in ("Census.lean", "lakefile.lean"))
    return lean_files or ["Core"]


def render_census(paper_dir: Path) -> str:
    declarations = parse_report(paper_dir)
    lines = [
        "/-",
        "Deterministic census generated by replay_lean_axiom_census.py.",
        "Replays declarations named in lean4/axiom_report.txt.",
        "Standalone build: lake build",
        "Standalone replay: lake env lean Census.lean",
        "-/",
    ]
    for root in import_roots(paper_dir):
        lines.append(f"import {root}")
    lines.append("")
    for dec in declarations:
        lines.append(f"#print axioms {dec.name}")
    return "\n".join(lines) + "\n"


def census_path(paper_dir: Path) -> Path:
    return paper_dir / "lean4" / "Census.lean"


def write_census(paper_dir: Path) -> None:
    path = census_path(paper_dir)
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", encoding="utf-8", newline="\n") as handle:
        handle.write(render_census(paper_dir))


def check_census(paper_dir: Path) -> None:
    path = census_path(paper_dir)
    if not path.is_file():
        raise FileNotFoundError(f"Census.lean missing at {path}")
    actual = path.read_text(encoding="utf-8")
    expected = render_census(paper_dir)
    if actual != expected:
        raise ValueError(f"stale generated census: {path}")


def replay_census(paper_dir: Path, timeout_seconds: int = 120) -> None:
    check_census(paper_dir)
    lean_root = paper_dir / "lean4"
    build = subprocess.run(
        ["lake", "build"],
        cwd=lean_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout_seconds,
    )
    if build.returncode != 0:
        raise ValueError(f"Lake build failed with exit {build.returncode}:\n{build.stdout}\n{build.stderr}")
    completed = subprocess.run(
        ["lake", "env", "lean", "Census.lean"],
        cwd=lean_root,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=timeout_seconds,
    )
    if completed.returncode != 0:
        raise ValueError(f"Lean replay failed with exit {completed.returncode}:\n{completed.stdout}\n{completed.stderr}")
    expected = parse_report(paper_dir)
    actual = _declarations(completed.stdout, f"Lean replay for {paper_dir.name}")
    if actual != expected:
        raise ValueError(f"Lean replay declaration mismatch for {paper_dir.name}")


def main() -> int:
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--write", action="store_true", help="regenerate Census.lean")
    mode.add_argument("--replay", action="store_true", help="run Lean and compare output")
    mode.add_argument("--check", action="store_true", help="check generated files (default)")
    parser.add_argument("--timeout-seconds", type=int, default=120)
    parser.add_argument("package_path", nargs="?", default=".", help="Paper directory path")
    args = parser.parse_args()

    paper_dir = Path(args.package_path).resolve()
    try:
        if args.write:
            write_census(paper_dir)
            print(f"OK {paper_dir.name}: generated Census.lean")
        elif args.replay:
            replay_census(paper_dir, args.timeout_seconds)
            print(f"OK {paper_dir.name}: replayed census successfully")
        else:
            check_census(paper_dir)
            print(f"OK {paper_dir.name}: Census.lean is up to date")
    except Exception as error:
        print(f"FAIL {paper_dir.name}: {error}")
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

```
