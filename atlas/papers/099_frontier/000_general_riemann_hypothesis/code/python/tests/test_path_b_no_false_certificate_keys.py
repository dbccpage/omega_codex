"""Path-B kill test: forbid machine keys that mint false certificates.

AuthorityEffect: None.

OMC PR #1975 re-review: JSON/Python/YAML under the playpen must not expose
sampled-M4 results as unconditional certificates. Allowed only if Path A
enclosures exist (none currently).

Also refuse theorem-graph nodes that keep Path-B sampled-M4 evidence under
live `CERT_*` IDs or `kind: certificate`.

OMC PR #1980: extend honesty scan to the **live Markdown spine** (not historical
cycle records) for overclaim patterns such as lambda_min(G_exact) from M4 alone.
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

# Machine-consumable tokens that imply unconditional certification
FORBIDDEN_PATTERNS = [
    r"\bcertified_at_\d",
    r"\bcertified_positive\b",
    r"\bCERTIFIED_POSITIVE\b",
    r"\bORIGIN_[A-Z0-9_]*_CERT_OK\b",
    r"\binterval_cert_assembly\b",
    r'"type"\s*:\s*"interval_cert"',
    r"'type'\s*:\s*'interval_cert'",
    r"\bEXP-C0\d+-.*-CERT\b",
    r"\bcert_1e5\b",
    r"\bcert_5e5\b",
    r"\bcert_2e6\b",
    r"cert at 5e5",
]

# Live theorem-graph IDs that must not mint Path-B certificate authority
PATH_B_LIVE_CERT_ID = re.compile(
    r"(?m)^\s*-\s*id:\s*(CERT_G\d+_(?:SIMPSON|ORIGIN)|CERT_G5_APRIORI|"
    r"CERT_G16_ATTEMPT|CERT_G16_TIGHT_WEYL)\s*$"
)

# Files that may discuss forbidden tokens as negative examples / history
ALLOWLIST_SUFFIXES = (
    "test_path_b_no_false_certificate_keys.py",
    "test_m4_sampled_is_not_supremum.py",
    "test_omega_research_integrity.py",
    "m4_sampled_not_supremum.md",
    "m4_terminology_sweep_pr1975.md",
    "RH_NIGHT_CHARTER.md",  # full operator charter; may mention old language historically
    "CYCLE_040_20260807.md",  # may quote retired wording in addenda
)

SCAN_SUFFIXES = {".py", ".json", ".yaml", ".yml"}

# Canonical live Markdown spine (historical cycles/ not scanned)
LIVE_MD_SPINE = (
    "rh_claim_ledger.md",
    "rh_integration_brief.md",
    "rh_master_equation.md",
    "rh_bridge_obligations.md",
    "rh_night_state.md",
    "rh_next_packet.md",
    "rh_counterexample_ledger.md",
    "proof/bridge_b1_skeleton.md",
    "proof/a_n_controlling_definition.md",
    "proof/sl02_origin_density.md",
    "proof/a3_analytic_wn_skeleton.md",
    "proof/m4_terminology_sweep_pr1975.md",
)

# Patterns forbidden on the live Markdown spine (OMC #1980 honesty)
LIVE_MD_FORBIDDEN = [
    # M4 alone must not conclude a bound on G_exact
    re.compile(
        r"IF\s+M4_declared\s*>=.*\n\s*THEN\s+lambda_min\(G_exact\)",
        re.IGNORECASE | re.MULTILINE,
    ),
    re.compile(r"lambda_min\(G_exact\)\s*>=\s*reported lower margin", re.IGNORECASE),
    # Pre-C040 agent-pivot authority
    re.compile(
        r"three blocked primary cycles with recorded pivot",
        re.IGNORECASE,
    ),
    # Certificate ladder marketing on live bridge surfaces
    re.compile(r"\bThe certified ladder\b"),
    re.compile(r"\bEXPERIMENTAL certificates\b"),
    re.compile(r"\bSimpson cert\b"),
    re.compile(r"\bGram certificates\b"),
    # SL-02b claim status must not be PROOF_VOID after C040c
    re.compile(r"SL-02b-origin\s+\*\*PROOF_VOID\*\*", re.IGNORECASE),
    re.compile(r"SL-02b-origin \*\*PROOF_VOID\*\*", re.IGNORECASE),
]

# Node IDs that are Path-B sampled-M4 / conditional numerical replay
PATH_B_REPLAY_NODE_IDS = frozenset(
    {
        "SIMP01_M4",
        "ORIGIN_MODE_BASIS",
        "REPLAY_G5_APRIORI_CONDITIONAL",
        "REPLAY_G16_ATTEMPT",
        "REPLAY_G16_TIGHT_WEYL",
        "REPLAY_G16_SIMPSON_SAMPLED_M4",
        "REPLAY_G32_SIMPSON_SAMPLED_M4",
        "REPLAY_G64_SIMPSON_SAMPLED_M4",
        "REPLAY_G16_ORIGIN_SAMPLED_M4",
        "REPLAY_G32_ORIGIN_SAMPLED_M4",
        "REPLAY_G64_ORIGIN_SAMPLED_M4",
    }
)


def iter_targets():
    for p in ROOT.rglob("*"):
        if not p.is_file():
            continue
        if p.suffix not in SCAN_SUFFIXES:
            continue
        rel_parts = p.relative_to(ROOT).parts
        if "__pycache__" in rel_parts or "scratch" in rel_parts or ".pytest_cache" in rel_parts:
            continue
        if p.name.endswith(ALLOWLIST_SUFFIXES) or any(
            p.name == a or str(p).endswith(a) for a in ALLOWLIST_SUFFIXES
        ):
            continue
        yield p


def _parse_yaml_nodes(text: str) -> list[dict[str, str]]:
    """Minimal node block parser for RH_THEOREM_GRAPH-style YAML (no pyyaml)."""
    nodes: list[dict[str, str]] = []
    current: dict[str, str] | None = None
    in_nodes = False
    for line in text.splitlines():
        if re.match(r"^nodes:\s*$", line):
            in_nodes = True
            continue
        if in_nodes and re.match(r"^[A-Za-z_]", line):
            if current is not None:
                nodes.append(current)
            break
        if not in_nodes:
            continue
        m_id = re.match(r"^\s+-\s+id:\s*(\S+)\s*$", line)
        if m_id:
            if current is not None:
                nodes.append(current)
            current = {"id": m_id.group(1)}
            continue
        if current is None:
            continue
        m_kv = re.match(r"^\s+([A-Za-z_][A-Za-z0-9_]*)\s*:\s*(.+?)\s*$", line)
        if m_kv:
            key, val = m_kv.group(1), m_kv.group(2)
            if val.startswith('"') and val.endswith('"'):
                val = val[1:-1]
            current[key] = val
    if current is not None:
        nodes.append(current)
    return nodes


def test_no_forbidden_certificate_machine_tokens() -> None:
    offenders: list[str] = []
    compiled = [re.compile(p) for p in FORBIDDEN_PATTERNS]
    for path in iter_targets():
        text = path.read_text(encoding="utf-8", errors="replace")
        for cre in compiled:
            if cre.search(text):
                offenders.append(f"{path.relative_to(ROOT)} :: {cre.pattern}")
                break
        if path.suffix in {".yaml", ".yml"} and PATH_B_LIVE_CERT_ID.search(text):
            offenders.append(
                f"{path.relative_to(ROOT)} :: live Path-B CERT_* node id"
            )
    assert not offenders, "Forbidden certification tokens remain:\n" + "\n".join(
        offenders[:40]
    )


def test_theorem_graph_path_b_nodes_are_numerical_replay() -> None:
    """Sampled-M4 / Path-B graph nodes must not be kind: certificate or CERT_*."""
    graph = ROOT / "rh_theorem_graph.yaml"
    assert graph.is_file(), "rh_theorem_graph.yaml missing"
    text = graph.read_text(encoding="utf-8", errors="replace")
    nodes = _parse_yaml_nodes(text)
    by_id = {n["id"]: n for n in nodes if "id" in n}

    missing = sorted(PATH_B_REPLAY_NODE_IDS - set(by_id))
    assert not missing, f"expected Path-B replay nodes missing: {missing}"

    bad: list[str] = []
    for nid in PATH_B_REPLAY_NODE_IDS:
        node = by_id[nid]
        kind = node.get("kind", "")
        status = node.get("certificate_status", "")
        title = node.get("title", "")
        if kind == "certificate":
            bad.append(f"{nid}: kind=certificate")
        if kind != "numerical_replay":
            bad.append(f"{nid}: kind={kind!r} (want numerical_replay)")
        if status != "NOT_CERTIFIED":
            bad.append(f"{nid}: certificate_status={status!r}")
        if "cert at 5e5" in title.lower():
            bad.append(f"{nid}: title still says 'cert at 5e5'")
        if nid.startswith("CERT_"):
            bad.append(f"{nid}: live ID still CERT_*")

    # No live id: CERT_* for Path-B Simpson/Origin/a-priori chain
    for nid, node in by_id.items():
        if re.match(r"^CERT_G\d+_(SIMPSON|ORIGIN)$", nid):
            bad.append(f"live CERT_* Path-B id remains: {nid}")
        if nid in {
            "CERT_G5_APRIORI",
            "CERT_G16_ATTEMPT",
            "CERT_G16_TIGHT_WEYL",
        }:
            bad.append(f"live CERT_* Path-B id remains: {nid}")
        # historical_alias may record old CERT_* names; live id must not
        if node.get("kind") == "certificate" and (
            "SAMPLED_M4" in nid
            or "SIMPSON" in nid
            or nid == "SIMP01_M4"
            or "ORIGIN" in nid
        ):
            bad.append(f"{nid}: Path-B node still kind=certificate")

    assert not bad, "Theorem-graph Path-B authority leak:\n" + "\n".join(bad)


def _certificate_status_fields(value, location="$"):
    """Enumerate every field independently of its value or neighboring prose."""
    if isinstance(value, dict):
        for key, child in value.items():
            path = f"{location}.{key}"
            if key == "certificate_status":
                yield path, child
            yield from _certificate_status_fields(child, path)
    elif isinstance(value, list):
        for index, child in enumerate(value):
            yield from _certificate_status_fields(child, f"{location}[{index}]")


def test_result_json_declare_not_certified_when_present() -> None:
    """No enclosing disclaimer can mask a contradictory nested status."""
    paths = sorted(ROOT.glob("experiments/*_result.json"))
    assert paths, "empty historical result census"
    bad = []
    statuses_seen = 0
    for path in paths:
        for location, status in _certificate_status_fields(json.loads(path.read_text(encoding="utf-8"))):
            statuses_seen += 1
            if status != "NOT_CERTIFIED":
                bad.append(f"{path.name}:{location}={status!r}")
    assert statuses_seen > 0, "empty certificate-status field census"
    assert not bad, f"historical result statuses are not NOT_CERTIFIED: {bad}"


def test_nested_status_census_cannot_be_cancelled_by_an_outer_disclaimer() -> None:
    payload = {
        "certificate_status": "NOT_CERTIFIED",
        "rows": [{"certificate_status": "CERTIFIED"}, {"certificate_status": None}],
        "notes": "NOT_CERTIFIED",
    }
    assert list(_certificate_status_fields(payload)) == [
        ("$.certificate_status", "NOT_CERTIFIED"),
        ("$.rows[0].certificate_status", "CERTIFIED"),
        ("$.rows[1].certificate_status", None),
    ]
    assert [path for path, value in _certificate_status_fields(payload) if value != "NOT_CERTIFIED"] == [
        "$.rows[0].certificate_status", "$.rows[1].certificate_status"
    ]


def test_live_markdown_spine_no_path_b_overclaims() -> None:
    """Live Markdown spine must not reintroduce retired Path-B / pivot overclaims."""
    offenders: list[str] = []
    for rel in LIVE_MD_SPINE:
        path = ROOT / rel
        if not path.is_file():
            offenders.append(f"missing spine file: {rel}")
            continue
        # terminology sweep is allowlisted for discussing retired phrases as negatives
        if path.name == "m4_terminology_sweep_pr1975.md":
            continue
        text = path.read_text(encoding="utf-8", errors="replace")
        for cre in LIVE_MD_FORBIDDEN:
            if cre.search(text):
                offenders.append(f"{rel} :: {cre.pattern}")
    assert not offenders, "Live Markdown spine overclaims:\n" + "\n".join(offenders)


def test_sl02_origin_density_graph_kind_is_lemma() -> None:
    """Refuted proposition is a lemma/claim node; CX is the counterexample."""
    graph = ROOT / "rh_theorem_graph.yaml"
    text = graph.read_text(encoding="utf-8", errors="replace")
    nodes = _parse_yaml_nodes(text)
    by_id = {n["id"]: n for n in nodes if "id" in n}
    assert "SL02_ORIGIN_DENSITY" in by_id
    assert "CX_ORIGIN_JET_C2" in by_id
    assert by_id["SL02_ORIGIN_DENSITY"].get("kind") == "lemma"
    assert by_id["CX_ORIGIN_JET_C2"].get("kind") == "counterexample"


def test_no_certificate_key_under_sampled_m4() -> None:
    """Forbid certificate keys in payloads where sampled_m4_used is True."""
    import pytest
    from omega_integrity.semantic_contract import (
        SemanticInvariantFailed,
        validate_no_certificate_under_sampled_m4,
    )
    with pytest.raises(SemanticInvariantFailed):
        validate_no_certificate_under_sampled_m4(
            {"sampled_m4_used": True, "certified_" + "positive": True}
        )
