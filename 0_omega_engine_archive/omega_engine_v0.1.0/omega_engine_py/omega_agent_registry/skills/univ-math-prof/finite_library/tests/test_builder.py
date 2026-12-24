from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from finite_library.builder import LibraryBuilder, _sha256_file, build_library  # noqa: E402


def _entry(
    root: Path,
    layer: str,
    enc_id: str,
    status: str = "PROVED-PROSE",
    body: str | None = None,
) -> None:
    path = (
        root
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "entries"
        / layer
        / f"{enc_id.lower()}-sample.md"
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        body
        or f"""---
id: {enc_id}
kind: theorem
name: "Sample {enc_id}"
status: {status}
conditional_on: []
layer: {layer}
tower_level: null
primitive: null
aliases: ["paper:001:{enc_id}"]
sources:
  - "published/paper.md '## Sample {enc_id}'"
uses: []
lean_status: NOT-STARTED
lean_refs: []
extracted: 2026-06-13
migration: VERIFIED
---

# {enc_id} - Sample

## Statement

Statement for {enc_id}.

## Proof

Proof for {enc_id}.

## Provenance

Extracted from the source paper.
""",
        encoding="utf-8",
    )


def _source(root: Path) -> None:
    path = root / "omega_engine" / "research" / "published" / "paper.md"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("## Sample\n\nSource text.\n", encoding="utf-8")


def _read_ndjson(path: Path) -> list[dict]:
    return [
        json.loads(line)
        for line in path.read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]


def test_build_library_outputs_graph(tmp_path: Path) -> None:
    _source(tmp_path)
    _entry(tmp_path, "gtla", "ENC-0001")
    summary = build_library(tmp_path)
    lib = tmp_path / "omega_engine" / "research" / "encyclopedia" / "library"
    assert summary["entries"] == 1
    assert (lib / "objects.ndjson").is_file()
    assert (lib / "morphisms.ndjson").is_file()
    assert (lib / "obstructions.ndjson").is_file()
    assert (lib / "reports" / "finite_library_report.md").is_file()
    objects = _read_ndjson(lib / "objects.ndjson")
    assert any(
        o["type"] == "CatalogCard" and o["enc_id"] == "ENC-0001" for o in objects
    )


def test_missing_proof_becomes_obstruction(tmp_path: Path) -> None:
    _entry(
        tmp_path,
        "gtla",
        "ENC-0002",
        body="""---
id: ENC-0002
kind: theorem
name: "No Proof"
status: PROVED-PROSE
conditional_on: []
layer: gtla
tower_level: null
primitive: null
aliases: []
sources: []
uses: []
lean_status: NOT-STARTED
lean_refs: []
extracted: 2026-06-13
migration: VERIFIED
---

# ENC-0002 - No Proof

## Statement

Claim.

## Provenance

Source.
""",
    )
    build_library(tmp_path)
    obs = _read_ndjson(
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "obstructions.ndjson"
    )
    assert any(o["type"] == "MissingMorphism" for o in obs)


def test_manifest_undispositioned_blocks_archive(tmp_path: Path) -> None:
    _source(tmp_path)
    manifest = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "manifests"
        / "extraction_paper.md"
    )
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text(
        """# Extraction manifest

Source: `published/paper.md`.

| key | line | section | kind | label | name | status tag | disposition |
|---|---|---|---|---|---|---|---|
| `Theorem::T::Name::1` | 1 | S | Theorem | T | Name | PROVED | — |

Rows: 1 | undispositioned: 1
""",
        encoding="utf-8",
    )
    build_library(tmp_path)
    report = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "reports"
        / "finite_library_report.md"
    )
    assert "- undispositioned_claims: 1" in report.read_text(encoding="utf-8")
    cert = json.loads(
        (
            tmp_path
            / "omega_engine"
            / "research"
            / "encyclopedia"
            / "library"
            / "certificates"
            / "published-paper.md.json"
        ).read_text(encoding="utf-8")
    )
    assert cert["safe_to_archive"] is False
    assert cert["undispositioned_claims"] == 1
    assert "undispositioned_claims" in cert["archive_blockers"]
    obs = _read_ndjson(
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "obstructions.ndjson"
    )
    archive_obs = [
        o
        for o in obs
        if o["type"] == "ArchiveBlocked" and o["subject"] == "published/paper.md"
    ]
    assert archive_obs
    assert "undispositioned_claims" in archive_obs[0]["archive_blockers"]


def test_empty_manifest_blocks_archive_with_reason(tmp_path: Path) -> None:
    _source(tmp_path)
    manifest = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "manifests"
        / "extraction_paper.md"
    )
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text(
        """# Extraction manifest

Source: `published/paper.md`.

| key | line | section | kind | label | name | status tag | disposition |
|---|---|---|---|---|---|---|---|

Rows: 0 | undispositioned: 0
""",
        encoding="utf-8",
    )
    build_library(tmp_path)
    report = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "reports"
        / "finite_library_report.md"
    )
    assert "- empty_manifest: 1" in report.read_text(encoding="utf-8")
    cert = json.loads(
        (
            tmp_path
            / "omega_engine"
            / "research"
            / "encyclopedia"
            / "library"
            / "certificates"
            / "published-paper.md.json"
        ).read_text(encoding="utf-8")
    )
    assert cert["safe_to_archive"] is False
    assert cert["archive_blockers"] == ["empty_manifest"]


def test_source_reference_with_spaces_maps_to_manifest_source(tmp_path: Path) -> None:
    full_source = (
        "published/003_SO(k)-Invariant Gauge Classification and the L1(E; L2) Obstruction Geometry/"
        "003_SO(k)-Invariant Gauge Classification and the L1(E; L2) Obstruction Geometry.md"
    )
    path = tmp_path / "omega_engine" / "research" / full_source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("## Theorem 3.1\n\nSource text.\n", encoding="utf-8")

    manifest = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "manifests"
        / "extraction_paper_003.md"
    )
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text(
        f"""# Extraction manifest

Source: `omega_engine/research/{full_source}`.

| key | line | section | kind | label | name | status tag | disposition |
|---|---|---|---|---|---|---|---|
| `Theorem::3.1::SO(k)::1` | 1 | S | Theorem | 3.1 | SO(k) | PROVED | ENC-0235 |

Rows: 1 | undispositioned: 0
""",
        encoding="utf-8",
    )
    _entry(
        tmp_path,
        "gtfoc",
        "ENC-0235",
        body="""---
id: ENC-0235
kind: theorem
name: "SO(k)"
status: PROVED-PROSE
conditional_on: []
layer: gtfoc
tower_level: null
primitive: null
aliases: []
sources:
  - "003_SO(k)-Invariant Gauge Classification and the L1(E; L2) Obstruction Geometry.md §3.2 'Theorem 3.1'"
uses: []
lean_status: NOT-STARTED
lean_refs: []
extracted: 2026-06-13
migration: VERIFIED
---

# ENC-0235 - SO(k)

## Statement

Claim.

## Proof

Proof.

## Provenance

Source.
""",
    )
    build_library(tmp_path)
    certs = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "certificates"
    )
    rows = [
        json.loads(path.read_text(encoding="utf-8")) for path in certs.glob("*.json")
    ]
    matching = [row for row in rows if row["source"] == full_source]
    assert len(matching) == 1
    assert matching[0]["entry_refs"] == ["ENC-0235"]
    assert not any(row["source"] == "003_SO(k)-Invariant" for row in rows)


def test_ambiguous_satellite_basename_does_not_capture_loose_refs(
    tmp_path: Path,
) -> None:
    source = "published/995_GTMUR/theorem_ledger.md"
    path = tmp_path / "omega_engine" / "research" / source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("## GTMUR-D01\n\nSource text.\n", encoding="utf-8")

    manifest = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "manifests"
        / "extraction_gtmur_theorem_ledger.md"
    )
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text(
        """# Extraction manifest

Source: `omega_engine/research/published/995_GTMUR/theorem_ledger.md`.

| key | line | section | kind | label | name | status tag | disposition |
|---|---|---|---|---|---|---|---|
| `Definition::GTMUR-D01::Regime Record Definition::1` | 1 | S | Definition | GTMUR-D01 | Regime Record Definition | DEFINED | ENC-0991 |

Rows: 1 | undispositioned: 0
""",
        encoding="utf-8",
    )

    _entry(
        tmp_path,
        "gtmur",
        "ENC-0991",
        body="""---
id: ENC-0991
kind: definition
name: "Exact Ledger Source"
status: DEFINED
conditional_on: []
layer: gtmur
tower_level: null
primitive: null
aliases: []
sources:
  - "published/995_GTMUR/theorem_ledger.md '## GTMUR-D01'"
uses: []
lean_status: NOT-STARTED
lean_refs: []
extracted: 2026-06-13
migration: VERIFIED
---

# ENC-0991 - Exact Ledger Source

## Statement

Claim.

## Provenance

Source.
""",
    )
    _entry(
        tmp_path,
        "gtmur",
        "ENC-0992",
        body="""---
id: ENC-0992
kind: definition
name: "Loose Ledger Source"
status: DEFINED
conditional_on: []
layer: gtmur
tower_level: null
primitive: null
aliases: []
sources:
  - "theorem_ledger.md 'loose legacy pointer'"
uses: []
lean_status: NOT-STARTED
lean_refs: []
extracted: 2026-06-13
migration: VERIFIED
---

# ENC-0992 - Loose Ledger Source

## Statement

Claim.

## Provenance

Source.
""",
    )
    build_library(tmp_path)
    certs = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "certificates"
    )
    rows = [
        json.loads(path.read_text(encoding="utf-8")) for path in certs.glob("*.json")
    ]
    exact = [row for row in rows if row["source"] == source]
    loose = [row for row in rows if row["source"] == "theorem_ledger.md"]
    assert len(exact) == 1
    assert exact[0]["entry_refs"] == ["ENC-0991"]
    assert len(loose) == 1
    assert loose[0]["entry_refs"] == ["ENC-0992"]


def test_root_level_ambiguous_basename_still_gets_exact_alias(tmp_path: Path) -> None:
    source = "theorem_ledger.md"
    path = tmp_path / "omega_engine" / "research" / source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("## Root Theorem\n\nSource text.\n", encoding="utf-8")

    manifest = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "manifests"
        / "extraction_root_ledger.md"
    )
    manifest.parent.mkdir(parents=True, exist_ok=True)
    manifest.write_text(
        """# Extraction manifest

Source: `theorem_ledger.md`.

| key | line | section | kind | label | name | status tag | disposition |
|---|---|---|---|---|---|---|---|
| `Theorem::T01::Root Theorem::1` | 1 | S | Theorem | T01 | Root Theorem | PROVED | ENC-0993 |

Rows: 1 | undispositioned: 0
""",
        encoding="utf-8",
    )

    _entry(
        tmp_path,
        "gtmur",
        "ENC-0993",
        body="""---
id: ENC-0993
kind: theorem
name: "Root Ledger Exact Source"
status: PROVED-PROSE
conditional_on: []
layer: gtmur
tower_level: null
primitive: null
aliases: []
sources:
  - "theorem_ledger.md '## Root Theorem'"
uses: []
lean_status: NOT-STARTED
lean_refs: []
extracted: 2026-06-13
migration: VERIFIED
---

# ENC-0993 - Root Ledger Exact Source

## Statement

Claim.

## Proof

Proof.

## Provenance

Source.
""",
    )

    builder = LibraryBuilder(tmp_path)
    builder.build()
    assert builder.source_aliases[source] == source

    cert = json.loads(
        (
            tmp_path
            / "omega_engine"
            / "research"
            / "encyclopedia"
            / "library"
            / "certificates"
            / "theorem_ledger.md.json"
        ).read_text(encoding="utf-8")
    )
    assert cert["entry_refs"] == ["ENC-0993"]
    assert cert["manifest"] != "ABSENT"


def test_lean_module_source_ref_resolves_to_lean_file(tmp_path: Path) -> None:
    lean_source = "omega_engine/lean4/Paper025/L025_16_MinimalLocalGreenGlobalRed.lean"
    path = tmp_path / lean_source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "namespace Paper025\n\ntheorem sample : True := by trivial\n", encoding="utf-8"
    )

    _entry(
        tmp_path,
        "epk",
        "ENC-0994",
        body="""---
id: ENC-0994
kind: theorem
name: "Lean Module Source"
status: MECHANIZED
conditional_on: []
layer: epk
tower_level: null
primitive: null
aliases: []
sources:
  - "Paper025.L025_16_MinimalLocalGreenGlobalRed"
uses: []
lean_status: MECHANIZED
lean_refs:
  - "Paper025.sample"
extracted: 2026-06-13
migration: VERIFIED
---

# ENC-0994 - Lean Module Source

## Statement

Claim.

## Provenance

Source.
""",
    )

    build_library(tmp_path)
    cert = json.loads(
        (
            tmp_path
            / "omega_engine"
            / "research"
            / "encyclopedia"
            / "library"
            / "certificates"
            / "omega_engine-lean4-paper025-l025_16_minimallocalgreenglobalred.lean.json"
        ).read_text(encoding="utf-8")
    )
    assert cert["source"] == lean_source
    assert cert["source_exists"] is True
    assert cert["entry_refs"] == ["ENC-0994"]
    assert "missing_source" not in cert["archive_blockers"]

    objects = _read_ndjson(
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "objects.ndjson"
    )
    assert any(
        obj.get("type") == "SourceSpan" and obj.get("sourceFile") == lean_source
        for obj in objects
    )


def test_lean_theorem_source_ref_resolves_to_module_file(tmp_path: Path) -> None:
    lean_source = "omega_engine/lean4/OmegaCore/PrimitiveDifference.lean"
    path = tmp_path / lean_source
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        "namespace OmegaCore\n\ntheorem sample : True := by trivial\n", encoding="utf-8"
    )

    _entry(
        tmp_path,
        "epk",
        "ENC-0995",
        body="""---
id: ENC-0995
kind: theorem
name: "Lean Theorem Source"
status: MECHANIZED
conditional_on: []
layer: epk
tower_level: null
primitive: null
aliases: []
sources:
  - "OmegaCore.PrimitiveDifference.deltaFactorMod_exists_iff_deltaCongruentMod"
uses: []
lean_status: MECHANIZED
lean_refs:
  - "OmegaCore.PrimitiveDifference.deltaFactorMod_exists_iff_deltaCongruentMod"
extracted: 2026-06-13
migration: VERIFIED
---

# ENC-0995 - Lean Theorem Source

## Statement

Claim.

## Provenance

Source.
""",
    )

    build_library(tmp_path)
    cert = json.loads(
        (
            tmp_path
            / "omega_engine"
            / "research"
            / "encyclopedia"
            / "library"
            / "certificates"
            / "omega_engine-lean4-omegacore-primitivedifference.lean.json"
        ).read_text(encoding="utf-8")
    )
    assert cert["source"] == lean_source
    assert cert["source_exists"] is True
    assert cert["entry_refs"] == ["ENC-0995"]
    assert "missing_source" not in cert["archive_blockers"]


def test_sha256_file_is_line_ending_independent(tmp_path: Path) -> None:
    lf = tmp_path / "lf.md"
    crlf = tmp_path / "crlf.md"
    lf.write_bytes(b"# Title\n\nBody line one.\nBody line two.\n")
    crlf.write_bytes(b"# Title\r\n\r\nBody line one.\r\nBody line two.\r\n")

    assert _sha256_file(lf) == _sha256_file(crlf)


def test_sha256_file_still_separates_real_content_changes(tmp_path: Path) -> None:
    a = tmp_path / "a.md"
    b = tmp_path / "b.md"
    a.write_bytes(b"# Title\n\nBody.\n")
    b.write_bytes(b"# Title\n\nDifferent body.\n")

    assert _sha256_file(a) != _sha256_file(b)


def test_source_certificate_hash_stable_across_checkout_line_endings(
    tmp_path: Path,
) -> None:
    _entry(tmp_path, "gtla", "ENC-0001")
    source = tmp_path / "omega_engine" / "research" / "published" / "paper.md"
    source.parent.mkdir(parents=True, exist_ok=True)
    cert_path = (
        tmp_path
        / "omega_engine"
        / "research"
        / "encyclopedia"
        / "library"
        / "certificates"
        / "published-paper.md.json"
    )

    source.write_bytes(b"## Sample\n\nSource text.\n")
    build_library(tmp_path)
    lf_hash = json.loads(cert_path.read_text(encoding="utf-8"))["source_sha256"]

    source.write_bytes(b"## Sample\r\n\r\nSource text.\r\n")
    build_library(tmp_path)
    crlf_hash = json.loads(cert_path.read_text(encoding="utf-8"))["source_sha256"]

    assert lf_hash != "ABSENT"
    assert lf_hash == crlf_hash


def test_generated_view_hash_stable_across_checkout_line_endings(
    tmp_path: Path,
) -> None:
    _entry(tmp_path, "gtla", "ENC-0001")
    _source(tmp_path)
    registry = tmp_path / "omega_engine" / "research" / "encyclopedia" / "registry.md"
    registry.parent.mkdir(parents=True, exist_ok=True)
    lib = tmp_path / "omega_engine" / "research" / "encyclopedia" / "library"

    def _view_hash() -> str:
        rows = _read_ndjson(lib / "objects.ndjson")
        view = next(r for r in rows if r["type"] == "GeneratedView")
        return view["sha256"]

    registry.write_bytes(b"# Registry\n\n- ENC-0001\n")
    build_library(tmp_path)
    lf_hash = _view_hash()

    registry.write_bytes(b"# Registry\r\n\r\n- ENC-0001\r\n")
    build_library(tmp_path)

    assert lf_hash == _view_hash()
