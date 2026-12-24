"""Black-box acceptance and package integrity tests for Theory of Finite Quantum Mechanics."""

from __future__ import annotations

import json
import os
import re
import subprocess
import sys
import tomllib
from collections import deque
from fractions import Fraction
from pathlib import Path

import deposit_paths
from python import (
    finite_qm_expressibility_and_measurement_control,
    four_wall_reconstruction_and_operad_control,
    observer_qm_witness,
)

PACKAGE_ROOT = deposit_paths.PACKAGE_ROOT


def _find_repo_root() -> Path:
    for candidate in (PACKAGE_ROOT, *PACKAGE_ROOT.parents):
        if (candidate / "apps" / "codex_papers").is_dir() and (candidate / "fm" / "lean").is_dir():
            return candidate
    raise AssertionError(f"Could not locate Omega Codex repository root above {PACKAGE_ROOT}")


REPO_ROOT = _find_repo_root()

BANNED_HYPE_WORDS = (
    "proves",
    "guarantees",
    "mathematically verifies",
    "fundamentally",
    "true intelligence",
    "impossible",
    "universal",
    "flawless",
    "perfectly",
    "clearly",
    "obviously",
    "simply",
    "merely",
    "weaponized",
)

HOST_PATH_RE = re.compile(r"(?:[A-Za-z]:[/\\]Users[/\\]|[A-Za-z]:[/\\]\.ana[/\\])", re.IGNORECASE)
MARKDOWN_LINK_RE = re.compile(r"(?<!!)\[[^\]]+\]\(([^)]+)\)")
BACKTICK_RE = re.compile(r"`([^`\n]+)`")

REPO_PATH_PREFIXES = ("atlas/", "code/", "dag/", "fm/", "experiments/", "apps/")
PKG_PATH_PREFIXES = ("docs/", "lean4/", "scripts/", "tools/")
PATH_EXT_RE = re.compile(r"\.(?:md|py|rs|lean|json|yaml|yml|toml|tsv|txt|tex|sha256)$")


def _extract_part1_ledger_section(ledger_text: str) -> str:
    match = re.search(r"(?ms)^## Part 1 .*?\n(.*?)(?=^## Part 2 |\Z)", ledger_text)
    assert match is not None, "paper_claim_ledger.md missing Part 1 / Part 2 boundary"
    return match.group(1)


def _strip_changelog_pre_deletion_source_col(changelog_text: str) -> str:
    """Drop column 1 of R3 pre-deletion `qm/` provenance tables while retaining all live paths."""
    cleaned_lines: list[str] = []
    in_r3_table = False
    for line in changelog_text.splitlines():
        if line.startswith("| Source Path (under pre-deletion `qm/`)"):
            in_r3_table = True
            cleaned_lines.append(line)
            continue
        if in_r3_table:
            if not line.startswith("|"):
                in_r3_table = False
                cleaned_lines.append(line)
            else:
                parts = line.split("|")
                if len(parts) > 2:
                    parts[1] = " <pre-deletion-qm> "
                cleaned_lines.append("|".join(parts))
        else:
            cleaned_lines.append(line)
    return "\n".join(cleaned_lines)


def _extract_backtick_paths(text: str) -> list[str]:
    found: list[str] = []
    for match in BACKTICK_RE.finditer(text):
        raw = match.group(1).strip()
        if " (relocated from " in raw:
            raw = raw.split(" (relocated from ", 1)[0].strip()
        if any(ch in raw for ch in (" ", "*", "{", "}", "<", ">", "::", "(", ")")):
            continue
        clean = raw.split("#", 1)[0].split(":", 1)[0]
        if clean.startswith(REPO_PATH_PREFIXES + PKG_PATH_PREFIXES) and (
            clean.endswith("/") or PATH_EXT_RE.search(clean)
        ):
            found.append(clean)
    return found


def _locate_repo_or_package_path(rel_path: str) -> Path | None:
    for base in (PACKAGE_ROOT, REPO_ROOT):
        candidate = base / rel_path
        if candidate.exists():
            return candidate
    return None


def _resolve_repo_or_package_path(rel_path: str) -> bool:
    return _locate_repo_or_package_path(rel_path) is not None


def _parse_claim_code_map(claim_map_text: str) -> list[tuple[str, str, str]]:
    blocks = re.split(r"(?m)^\s*-\s*id:\s*", claim_map_text)[1:]
    entries: list[tuple[str, str, str]] = []
    for block in blocks:
        id_match = re.match(r'"(TFQM-\d{2})"\s*$', block.splitlines()[0].strip())
        kind_match = re.search(r'(?m)^\s*kind:\s*"([^"]+)"\s*$', block)
        target_match = re.search(r'(?m)^\s*target:\s*"([^"]+)"\s*$', block)
        assert id_match is not None and kind_match is not None and target_match is not None, (
            f"Malformed claim_code_map entry:\n{block}"
        )
        entries.append((id_match.group(1), kind_match.group(1), target_match.group(1)))
    return entries


def test_tfqm_claim_bijection() -> None:
    paper_text = (PACKAGE_ROOT / "paper.md").read_text(encoding="utf-8")
    ledger_text = (PACKAGE_ROOT / "paper_claim_ledger.md").read_text(encoding="utf-8")
    claim_map_text = (PACKAGE_ROOT / "docs" / "claim_code_map.yaml").read_text(encoding="utf-8")

    paper_ids = {f"TFQM-{num}" for num in re.findall(r"\[TFQM-(\d{2})\]", paper_text)}
    part1_text = _extract_part1_ledger_section(ledger_text)
    ledger_rows = re.findall(r"^\| `(TFQM-\d{2})`", part1_text, re.MULTILINE)
    claim_map_ids = re.findall(r'^\s*-\s*id:\s*"(TFQM-\d{2})"\s*$', claim_map_text, re.MULTILINE)

    expected = {f"TFQM-{i:02d}" for i in range(1, 81)}
    assert paper_ids == expected
    assert len(ledger_rows) == 80
    assert set(ledger_rows) == expected
    assert len(claim_map_ids) == 80
    assert set(claim_map_ids) == expected

    targets = re.findall(r'^\s*target:\s*"([^"]+)"\s*$', claim_map_text, re.MULTILINE)
    assert len(targets) == 80
    broken_targets = [
        target for target in targets if not _resolve_repo_or_package_path(target.split(":", 1)[0])
    ]
    assert broken_targets == []


def test_claim_code_map_symbols_exist() -> None:
    claim_map_text = (PACKAGE_ROOT / "docs" / "claim_code_map.yaml").read_text(encoding="utf-8")
    ledger_part1 = _extract_part1_ledger_section(
        (PACKAGE_ROOT / "paper_claim_ledger.md").read_text(encoding="utf-8")
    )

    entries = _parse_claim_code_map(claim_map_text)
    assert len(entries) == 80

    ledger_rows: dict[str, tuple[str, str]] = {}
    for line in ledger_part1.splitlines():
        row_match = re.match(r"^\|\s*`(TFQM-\d{2})`\s*\|", line)
        if row_match is not None:
            parts = line.split("|", 4)
            assert len(parts) >= 5, f"Malformed ledger row for {row_match.group(1)}: {line}"
            ledger_rows[row_match.group(1)] = (parts[3].strip(), line)

    assert len(ledger_rows) == 80

    by_id = {claim_id: (kind, target) for claim_id, kind, target in entries}
    assert by_id["TFQM-08"] == (
        "LEAN4_PROOF",
        "fm/lean/Math/QuantumInfo/TraceNormCptpMonotone.lean:traceNorm_of_cptp_monotone",
    )

    symbol_decl_checks = 0
    missing_symbols: list[str] = []
    kind_mismatches: list[str] = []

    for claim_id, kind, target in entries:
        rel_path, sep, symbol = target.partition(":")
        resolved = _locate_repo_or_package_path(rel_path)
        assert resolved is not None and resolved.is_file(), f"{claim_id}: missing target file {rel_path}"

        if sep:
            assert resolved.suffix in {".lean", ".rs", ".py"}, (
                f"{claim_id}: unexpected :symbol target suffix for {target}"
            )
            assert symbol, f"{claim_id}: empty symbol after ':' in {target}"
            symbol_decl_checks += 1
            file_text = resolved.read_text(encoding="utf-8")
            decl_pattern = (
                r"\b(?:def|theorem|lemma|structure|inductive|axiom|fn|class)\s+"
                + re.escape(symbol)
                + r"\b"
            )
            if re.search(decl_pattern, file_text) is None:
                missing_symbols.append(f"{claim_id}: {target}")

        tag, full_row = ledger_rows[claim_id]
        basename = Path(rel_path).name
        if kind == "LEAN4_PROOF":
            if resolved.suffix != ".lean" or basename not in full_row or (
                "Derived [Lean 4]" not in tag and "Refuted" not in tag
            ):
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        elif kind == "CODE_DEMO_RUST":
            if resolved.suffix != ".rs" or basename not in full_row or "Witnessed" not in tag:
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        elif kind == "CODE_DEMO_PYTHON":
            if resolved.suffix != ".py" or basename not in full_row or "Witnessed" not in tag:
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        elif kind == "DAG_CENSUS":
            if resolved.suffix != ".lean" or basename not in full_row or "Witnessed" not in tag:
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        elif kind == "WORKED_EXAMPLE":
            if resolved.suffix != ".rs" or basename not in full_row or "Witnessed" not in tag:
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        elif kind == "VERIFICATION_MAP":
            if resolved.suffix != ".py" or "code/python/" not in full_row or "Witnessed" not in tag:
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        elif kind == "SOURCE_INTEGRATION":
            if resolved.suffix != ".md" or basename not in full_row or "Witnessed" not in tag:
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        elif kind == "PROSE_DERIVATION":
            if resolved.suffix != ".md" or "Derived [prose]" not in tag:
                kind_mismatches.append(f"{claim_id}: {kind} vs tag={tag!r}, target={target}")
        else:
            kind_mismatches.append(f"{claim_id}: unknown kind={kind!r}")

    assert symbol_decl_checks >= 20
    assert missing_symbols == []
    assert kind_mismatches == []


def test_markdown_links_and_backtick_paths_resolve() -> None:
    link_docs = [
        PACKAGE_ROOT / "paper.md",
        PACKAGE_ROOT / "paper_claim_ledger.md",
        PACKAGE_ROOT / "paper_change_log.md",
        PACKAGE_ROOT / "docs" / "references.md",
        PACKAGE_ROOT / "docs" / "fsp_references.md",
        PACKAGE_ROOT / "docs" / "finite_quantum_mechanics.md",
        PACKAGE_ROOT / "docs" / "observer_qm_l1_l2_regimes.md",
        *sorted((PACKAGE_ROOT / "docs" / "sources").glob("*.md")),
    ]
    broken_links: list[str] = []
    checked_links = 0
    for doc_path in link_docs:
        text = doc_path.read_text(encoding="utf-8")
        for match in MARKDOWN_LINK_RE.finditer(text):
            target = match.group(1).strip()
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            target_path = target.split("#", 1)[0]
            if not target_path:
                continue
            checked_links += 1
            resolved = (doc_path.parent / target_path).resolve()
            if not resolved.exists():
                broken_links.append(f"{doc_path.relative_to(PACKAGE_ROOT).as_posix()}: {target}")

    assert checked_links >= 350
    assert broken_links == []

    # Verify the line 403 stray [U](v) link repair in docs/finite_quantum_mechanics.md stays intact.
    fqm_lines = (PACKAGE_ROOT / "docs" / "finite_quantum_mechanics.md").read_text(encoding="utf-8").splitlines()
    assert "[U](v)" not in fqm_lines[402]

    fq_mono_path = PACKAGE_ROOT / "docs" / "sources" / "finite_qm_monograph_fq.md"
    fq_mono_text = fq_mono_path.read_text(encoding="utf-8")
    fq_negative_notice = (
        "The handoff named "
        "`atlas/archive/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/code/python/quadratic_readout_control.py`; "
        "that path is not the file read here."
    )
    assert fq_negative_notice in fq_mono_text

    source_doc_entries: list[tuple[Path, str]] = []
    for src_md in sorted((PACKAGE_ROOT / "docs" / "sources").glob("*.md")):
        src_text = fq_mono_text.replace(fq_negative_notice, "") if src_md == fq_mono_path else src_md.read_text(encoding="utf-8")
        source_doc_entries.append((src_md, src_text))

    backtick_docs: list[tuple[Path, str]] = [
        (PACKAGE_ROOT / "paper.md", (PACKAGE_ROOT / "paper.md").read_text(encoding="utf-8")),
        (PACKAGE_ROOT / "paper_claim_ledger.md", (PACKAGE_ROOT / "paper_claim_ledger.md").read_text(encoding="utf-8")),
        (
            PACKAGE_ROOT / "paper_change_log.md",
            _strip_changelog_pre_deletion_source_col(
                (PACKAGE_ROOT / "paper_change_log.md").read_text(encoding="utf-8")
            ),
        ),
        (PACKAGE_ROOT / "docs" / "references.md", (PACKAGE_ROOT / "docs" / "references.md").read_text(encoding="utf-8")),
        (
            PACKAGE_ROOT / "docs" / "fsp_references.md",
            (PACKAGE_ROOT / "docs" / "fsp_references.md").read_text(encoding="utf-8"),
        ),
        *source_doc_entries,
    ]
    broken_backticks: list[str] = []
    checked_backticks = 0
    for doc_path, text in backtick_docs:
        for rel_path in _extract_backtick_paths(text):
            checked_backticks += 1
            if not _resolve_repo_or_package_path(rel_path):
                broken_backticks.append(f"{doc_path.relative_to(PACKAGE_ROOT).as_posix()}: {rel_path}")

    assert checked_backticks >= 500
    assert broken_backticks == []

    dag = json.loads((PACKAGE_ROOT / "docs" / "sources" / "fq_derivation_dag.json").read_text(encoding="utf-8"))
    broken_dag_paths = [
        f"{node['id']}: {src['path']}"
        for node in dag["nodes"]
        if (src := node.get("source", {})).get("path")
        and not src["path"].startswith("pre-deletion qm archive:")
        and not _resolve_repo_or_package_path(src["path"])
    ]
    assert broken_dag_paths == []


def test_no_absolute_host_paths() -> None:
    scan_roots = [
        PACKAGE_ROOT / "paper.md",
        PACKAGE_ROOT / "paper_claim_ledger.md",
        PACKAGE_ROOT / "paper_change_log.md",
        PACKAGE_ROOT / "README.md",
        PACKAGE_ROOT / "zenodo_metadata.json",
        PACKAGE_ROOT / "docs",
        PACKAGE_ROOT / "lean4",
        PACKAGE_ROOT / "code",
        PACKAGE_ROOT / "scripts",
        PACKAGE_ROOT / "tools",
    ]
    text_suffixes = {".md", ".txt", ".json", ".yaml", ".yml", ".toml", ".py", ".rs", ".lean", ".tex"}
    ignored_dirs = {".lake", "target", "__pycache__", ".pytest_cache"}

    hits: list[str] = []
    for root in scan_roots:
        candidates = [root] if root.is_file() else sorted(root.rglob("*"))
        for path in candidates:
            if not path.is_file():
                continue
            if any(part in ignored_dirs for part in path.parts):
                continue
            if path.suffix.lower() not in text_suffixes:
                continue
            rel_posix = path.relative_to(PACKAGE_ROOT).as_posix()
            # Upstream PR #1088 unpacked historical AuthIncompleteness & category_homology archives on main
            if rel_posix.startswith(("code/python/rust/", "lean4/AuthIncompleteness")):
                continue
            content = path.read_text(encoding="utf-8", errors="replace")
            if HOST_PATH_RE.search(content):
                hits.append(rel_posix)

    assert hits == []


def test_claim_hygiene_no_banned_hype_words() -> None:
    target_docs = (
        "paper.md",
        "paper_claim_ledger.md",
        "docs/descriptions.md",
        "docs/observer_qm_l1_l2_regimes.md",
        "README.md",
    )
    violations: list[str] = []
    for rel in target_docs:
        text = (PACKAGE_ROOT / rel).read_text(encoding="utf-8")
        for word in BANNED_HYPE_WORDS:
            matches = re.findall(r"\b" + re.escape(word) + r"\b", text, re.IGNORECASE)
            if matches:
                violations.append(f"{rel}: {word!r} x{len(matches)}")
    assert violations == []


def test_license_and_edition_parity() -> None:
    license_text = (PACKAGE_ROOT / "LICENSE").read_text(encoding="utf-8")
    code_license_text = (PACKAGE_ROOT / "LICENSE-CODE").read_text(encoding="utf-8")
    pyproject = tomllib.loads((PACKAGE_ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    zenodo_meta = json.loads((PACKAGE_ROOT / "zenodo_metadata.json").read_text(encoding="utf-8"))
    descriptions = (PACKAGE_ROOT / "docs" / "descriptions.md").read_text(encoding="utf-8")
    readme = (PACKAGE_ROOT / "README.md").read_text(encoding="utf-8")

    assert "Attribution 4.0 International" in license_text
    assert "PolyForm Noncommercial License 1.0.0" in code_license_text
    assert pyproject["project"]["version"] == "1.2.0"
    assert pyproject["project"]["license"]["text"] == "PolyForm-Noncommercial-1.0.0"

    assert zenodo_meta["version"] == "1.2.0"
    assert zenodo_meta["license"] == "cc-by-4.0"
    rights_ids = {entry["id"] for entry in zenodo_meta["rights"]}
    assert rights_ids == {"cc-by-4.0", "polyform-noncommercial-1.0.0"}

    assert "1.2.0" in descriptions
    assert "Creative Commons Attribution 4.0" in descriptions
    assert "PolyForm-Noncommercial-1.0.0" in descriptions

    assert "1.2.0" in readme
    assert "Creative Commons Attribution 4.0" in readme
    assert "PolyForm-Noncommercial-1.0.0" in readme


def test_fq_derivation_dag_and_lean_claim_join_alignment() -> None:
    dag = json.loads((PACKAGE_ROOT / "docs" / "sources" / "fq_derivation_dag.json").read_text(encoding="utf-8"))
    assert dag["schema_version"] == "fq-monograph-1"
    nodes = dag["nodes"]
    edges = dag["edges"]
    assert len(nodes) == 32
    assert len(edges) == 42

    node_ids = [node["id"] for node in nodes]
    assert len(set(node_ids)) == 32
    node_set = set(node_ids)
    assert {"FQ-INERT", "FQ-FIREWALL", "FQ-RIVAL"}.issubset(node_set)

    indegree = {nid: 0 for nid in node_ids}
    adjacency: dict[str, list[str]] = {nid: [] for nid in node_ids}
    for edge in edges:
        src, dst = edge["from"], edge["to"]
        assert src in node_set and dst in node_set
        adjacency[src].append(dst)
        indegree[dst] += 1

    queue = deque(nid for nid, deg in indegree.items() if deg == 0)
    visited = 0
    while queue:
        cur = queue.popleft()
        visited += 1
        for nxt in adjacency[cur]:
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                queue.append(nxt)
    assert visited == 32, "fq_derivation_dag.json contains a cycle"

    claim_join = json.loads((PACKAGE_ROOT / "lean4" / "finite_qm_core" / "claim_join.json").read_text(encoding="utf-8"))
    claims = claim_join["claims"]
    assert len(claims) == 32
    assert {c["id"] for c in claims} == node_set
    dag_types = {node["id"]: node["type"] for node in nodes}

    witnesses_lean = (PACKAGE_ROOT / "lean4" / "finite_qm_core" / "FiniteQM" / "Witnesses.lean").read_text(encoding="utf-8")
    fences_lean = (PACKAGE_ROOT / "lean4" / "finite_qm_core" / "FiniteQM" / "Fences.lean").read_text(encoding="utf-8")
    combined_lean = witnesses_lean + "\n" + fences_lean

    assert not re.search(r"\b(?:sorry|admit)\b", combined_lean)
    for claim in claims:
        assert claim["type"] == dag_types[claim["id"]]
        decl = claim["lean"]
        assert re.search(rf"\b(?:theorem|def|structure|inductive)\s+{re.escape(decl)}\b", combined_lean), (
            f"Missing Lean declaration {decl} for {claim['id']}"
        )
        marker = claim["marker"]
        if marker is not None:
            assert f'"{marker}"' in combined_lean, f"Missing marker {marker!r} for {claim['id']}"


def test_manifest_and_checksum_coverage() -> None:
    manifest_path = PACKAGE_ROOT / "MANIFEST.sha256"
    sums_path = PACKAGE_ROOT / "SHA256SUMS"
    assert manifest_path.is_file()
    assert sums_path.is_file()

    manifest_entries = deposit_paths.read_manifest(PACKAGE_ROOT, manifest_path)
    sums_entries = deposit_paths.read_manifest(PACKAGE_ROOT, sums_path)

    excluded_suffixes = set(deposit_paths.EXCLUDED_SUFFIXES)
    if not (PACKAGE_ROOT / "docs" / "render_receipt.json").is_file():
        excluded_suffixes.add(".pdf")

    expected_manifest_files = deposit_paths.walk_files(
        PACKAGE_ROOT,
        deposit_paths.EXCLUDED_DIRS,
        set(deposit_paths.EXCLUDED_NAMES) | {"MANIFEST.sha256"},
        excluded_suffixes,
    )
    expected_manifest_rel = {p.relative_to(PACKAGE_ROOT).as_posix() for p in expected_manifest_files}
    recorded_manifest_rel = {rel for rel, _ in manifest_entries}

    assert recorded_manifest_rel == expected_manifest_rel
    assert "code/tests/test_finite_qm_package.py" in recorded_manifest_rel

    for rel, expected_digest in manifest_entries:
        assert len(rel) <= deposit_paths.MAX_RELATIVE_PATH_LENGTH
        parts = set(rel.split("/"))
        assert not parts.intersection({".lake", "target", "__pycache__", ".pytest_cache"})
        assert deposit_paths.sha256_of(PACKAGE_ROOT / rel) == expected_digest

    expected_sums = dict(manifest_entries)
    expected_sums["MANIFEST.sha256"] = deposit_paths.sha256_of(manifest_path)
    assert dict(sums_entries) == dict(sorted(expected_sums.items()))

    for rel, expected_digest in sums_entries:
        assert len(rel) <= deposit_paths.MAX_RELATIVE_PATH_LENGTH
        parts = set(rel.split("/"))
        assert not parts.intersection({".lake", "target", "__pycache__", ".pytest_cache"})
        assert deposit_paths.sha256_of(PACKAGE_ROOT / rel) == expected_digest


def test_paper_spine_check_smoke() -> None:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    result = subprocess.run(
        [
            sys.executable,
            "-B",
            str(PACKAGE_ROOT / "scripts" / "paper_spine.py"),
            "check",
            "--paper-path",
            str(PACKAGE_ROOT),
        ],
        cwd=str(PACKAGE_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        env=env,
        timeout=120,
        check=False,
    )
    assert result.returncode == 0, f"paper_spine.py check failed:\n{result.stdout}\n{result.stderr}"
    payload = json.loads(result.stdout.strip())
    assert payload["status"] == "PASS"
    assert payload["operation"] == "check"


def test_standalone_python_controls_smoke() -> None:
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    for rel in (
        "code/python/finite_qm_expressibility_and_measurement_control.py",
        "code/python/four_wall_reconstruction_and_operad_control.py",
        "code/python/observer_qm_witness.py",
    ):
        cli_res = subprocess.run(
            [sys.executable, "-B", str(PACKAGE_ROOT / rel)],
            cwd=str(PACKAGE_ROOT),
            capture_output=True,
            text=True,
            encoding="utf-8",
            env=env,
            timeout=120,
            check=False,
        )
        assert cli_res.returncode == 0, f"{rel} failed:\n{cli_res.stdout}\n{cli_res.stderr}"

    exp_report = finite_qm_expressibility_and_measurement_control.evaluate_finite_qm_expressibility_and_measurement_control()
    assert exp_report.class_i_exact_finite_identity_count == 11
    assert exp_report.weyl_heisenberg_commutator_trace_zero_all_dims is True
    assert exp_report.wf_chsh_value == Fraction(14, 5)
    assert exp_report.qutrit_stabilizer_state_count == 12
    assert exp_report.magic_state_wigner_negativity == Fraction(4, 9)

    fw_report = four_wall_reconstruction_and_operad_control.evaluate_four_wall_reconstruction_and_operad_control()
    assert fw_report.all_four_walls_and_five_stages_verified is True
    assert len(fw_report.operad_stages) == 5
    assert fw_report.wall1_audit.cholesky_sos_verified is True
    assert fw_report.wall2_audit.sos_psd_in_all_galois_embeddings is True
    assert fw_report.wall3_audit.choi_separates_positive_witness_from_cptp is True
    assert fw_report.wall4_audit.interval_width_below_1e_12 is True

    oqm_receipt = observer_qm_witness.evaluate_observer_qm_witness()
    assert oqm_receipt["checks_run"] == 19
    assert oqm_receipt["checks_passed"] == 19
    assert oqm_receipt["failures"] == []
    by_id = {c["id"]: c["values"] for c in oqm_receipt["checks"]}
    assert by_id["W05"]["d0_h_ab"] == [1, 1, -1, -1]
    assert by_id["W09"]["scaled_16_W_sum"] == 16
    assert by_id["W09"]["scaled_16_N_neg"] == 8
    assert by_id["W11"]["ratio"] == "698/167"
    assert by_id["W15"]["gap"] == "3/2"
