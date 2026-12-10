"""Resolve the evidence named by the standalone manuscript and ledger."""

from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import unquote, urlsplit


ROOT = Path(__file__).resolve().parents[1]
LEDGER = "paper_claim_ledger.md"
NULL_AUDIT = "algebraic_quantization_of_gravity_from_the_null_cone/8_proofs.lean"
HECTOR = "ideas/hectors_bucket_001_comparison_of_comparisons.md"
MANIFEST = "evidence/standalone_sources.json"


@dataclass
class Edition:
    program: bytes
    fingerprints: dict[str, str]
    lean_names: dict[str, set[str]]
    python_tests: list[str]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def local_path(path: Path) -> Path:
    resolved = path.resolve()
    require(resolved.is_relative_to(ROOT), f"Path leaves the paper folder: {path}")
    require(resolved.exists(), f"Missing local source: {path}")
    return resolved


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def unique_match(pattern: str, text: str) -> str:
    hits = re.findall(pattern, text, re.MULTILINE)
    require(len(hits) == 1, f"Expected one ledger entry matching {pattern!r}, got {len(hits)}")
    return hits[0]


def verify_sources(ledger: str, program: bytes) -> dict[str, str]:
    fingerprints = {}
    for label, path in (("standalone companion \x60paper.md\x60", "paper.md"),
                        ("standalone source manifest", MANIFEST)):
        expected = unique_match(r"^- SHA-256 of the " + re.escape(label) + r": \x60([a-f0-9]{64})\x60\.", ledger)
        fingerprints[path] = sha256(local_path(ROOT / path).read_bytes())
        require(fingerprints[path] == expected, f"Edition digest mismatch: {path}")
    expected_program = unique_match(r"program below, including its final newline: \x60([a-f0-9]{64})\x60", ledger)
    fingerprints["embedded_python"] = sha256(program)
    require(fingerprints["embedded_python"] == expected_program, "Embedded Python digest mismatch")

    originals = re.findall(r"^\| \*\*(S\d\d)\*\* \| \[[^\]]+\]\(([^)]+)\)", ledger, re.M)
    hashes = re.findall(r"^\| (S\d\d) \| \x60([a-f0-9]{64})\x60", ledger, re.M)
    source_ids = [f"S{i:02d}" for i in range(1, 19)]
    require([key for key, _ in originals] == [key for key, _ in hashes] == source_ids,
            "Original source inventory must contain S01–S18 exactly once, in order")
    for (key, path), (_, digest) in zip(originals, hashes, strict=True):
        require(sha256(local_path(ROOT / path).read_bytes()) == digest, f"{key} source mismatch: {path}")

    manifest = json.loads((ROOT / MANIFEST).read_bytes())
    paths = set()
    for entry in manifest["imports"] + manifest["supplementary_sources"] + manifest["replay_inputs"]:
        name = entry["path"]
        require(name not in paths, f"Duplicate manifest input: {name}")
        paths.add(name)
        require(sha256(local_path(ROOT / name).read_bytes()) == entry["sha256"],
                f"Source fingerprint mismatch: {name}")
    fingerprints[LEDGER] = sha256((ROOT / LEDGER).read_bytes())
    return fingerprints


def anchors(path: Path) -> set[str]:
    text = path.read_text(encoding="utf-8")
    explicit = re.findall(r'<a id="([^"]+)">', text)
    headings = re.findall(r"^#{1,6} (.+)$", text, re.M)
    return set(explicit) | {re.sub(r"[^\w -]", "", h.lower()).replace(" ", "-") for h in headings}


def inspect_links(lean_names: dict[str, set[str]], tests: set[str]) -> None:
    for doc in ("paper.md", LEDGER, "README.md", HECTOR):
        file = ROOT / doc
        text = re.sub(r"^\x60{3}[^\n]*\n.*?^\x60{3}[ \t]*$", "", file.read_text(encoding="utf-8"),
                      flags=re.M | re.S)
        for label, href in re.findall(r"\[([^\]\n]*)\]\(([^()\s]+)\)", text):
            url = urlsplit(href)
            if url.scheme in {"https", "http"}:
                continue
            require(not url.scheme and not url.netloc, f"Unexpected link in {doc}: {href}")
            target = local_path(file.parent / unquote(url.path)) if url.path else file
            anchor = unquote(url.fragment)
            if not anchor:
                continue
            if target.suffix == ".md":
                require(anchor in anchors(target), f"Missing anchor in {doc}: {href}")
            elif target.suffix in {".lean", ".py"}:
                line_ref = re.fullmatch(r"L([1-9][0-9]*)", anchor)
                require(line_ref is not None, f"Expected a line link: {href}")
                lines = target.read_text(encoding="utf-8").splitlines()
                index = int(anchor[1:]) - 1
                name = label.strip("\x60")
                require(index < len(lines) and re.match(r"(?:theorem|def) " + re.escape(name) + r"\b", lines[index]) is not None,
                        f"Source link must land on the named declaration: {label} in {href}")
                rel = target.relative_to(ROOT).as_posix()
                if target.suffix == ".lean":
                    namespace = next(line.split()[1] for line in lines if line.startswith("namespace "))
                    lean_names.setdefault(rel, set()).add(f"{namespace}.{name}")
                elif name.startswith("test_"):
                    tests.add(f"{rel}::{name}")
            elif target.suffix == ".pdf":
                require(re.fullmatch(r"page=[1-9][0-9]*", anchor) is not None, f"Invalid PDF locator: {href}")


def read_edition() -> Edition:
    ledger_bytes = (ROOT / LEDGER).read_bytes()
    blocks = re.findall(rb"^\x60{3}python\n(.*?)^\x60{3}$", ledger_bytes, re.M | re.S)
    require(len(blocks) == 1, "Expected the single original Python replay in the ledger")
    ledger = ledger_bytes.decode("utf-8")
    fingerprints = verify_sources(ledger, blocks[0])

    claim_ids = [f"P{i:02d}" for i in range(1, 30)]
    paper = (ROOT / "paper.md").read_text(encoding="utf-8")
    marked = re.findall(r'<a id="(p\d\d)"></a>\s*\n(?:\*\*|### )[^\n]*?\[(P\d\d)\]', paper)
    require(marked == [(key.lower(), key) for key in claim_ids], "Manuscript anchors must identify P01–P29")
    require(re.findall(r"^\| \*\*(P\d\d)\*\* \|", ledger, re.M) == claim_ids, "Missing active claim")
    aligned = re.findall(r"^\| \[(P\d\d)\]\(paper\.md#(p\d\d)\) [^|\n]+ \| ([^|\n]+) \| ([^|\n]+) \|$", ledger, re.M)
    require([(key, fragment) for key, fragment, _, _ in aligned] == [(key, key.lower()) for key in claim_ids],
            "Every manuscript claim needs a statement-level alignment row")
    require(re.findall(r"^\| \*\*(O\d\d)\*\* \|", ledger, re.M) == [f"O{i:02d}" for i in range(1, 9)],
            "Missing construction obligation")

    lean_names: dict[str, set[str]] = {}
    tests: set[str] = set()
    inspect_links(lean_names, tests)
    # The reviewed evidence selection is independently fixed in the source manifest.
    # A removed citation or test must not silently shrink a green verification.
    selection = json.loads((ROOT / MANIFEST).read_bytes())["selection"]
    actual = {name for names in lean_names.values() for name in names}
    require(actual == set(selection["lean_declarations"]), "The cited and required Lean declarations differ")
    require(tests == set(selection["python_tests"]), "The cited and required Python tests differ")
    return Edition(blocks[0], fingerprints, lean_names, sorted(tests))
