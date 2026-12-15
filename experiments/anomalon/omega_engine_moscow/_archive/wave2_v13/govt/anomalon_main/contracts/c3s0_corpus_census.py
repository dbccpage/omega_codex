"""C3-S0 mechanical corpus census (kinds, statuses, default disposition).

Read-only over contract YAML. Does not rewrite corpus. AuthorityEffect: None.
"""

from __future__ import annotations



import json
import re
from collections import Counter
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

_PY_PKG = Path(__file__).resolve().parent
_REPO = _PY_PKG.parents[1]
_DEFAULT_CORPUS = (
    _REPO
    / "omega_engine"
    / "crates"
    / "omega_engine_governance.contracts"
    / "src"
    / "contract_canonical_definitions"
)
_DEFAULT_INDEX = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-003-s0"
    / "evidence"
    / "review_status_index.json"
)

_FIELD_RE = re.compile(r"^(kind|status|review_status)\s*:\s*(.+?)\s*$")


@dataclass
class CensusReport:
    authority_effect: str = "None"
    corpus_root: str = ""
    total_contracts: int = 0
    kind_histogram: dict[str, int] = field(default_factory=dict)
    status_histogram: dict[str, int] = field(default_factory=dict)
    disposition_histogram: dict[str, int] = field(default_factory=dict)
    anomalies: list[dict[str, str]] = field(default_factory=list)
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Census is measurement only",
            "Default disposition suspect ≠ theorem false; admitted ≠ GlobalGreen",
            "Does not rewrite corpus YAML",
            "AuthorityEffect None",
        ]
    )

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    def to_markdown(self) -> str:
        lines = [
            "# Corpus census baseline (C3-S0)",
            "",
            f"**AuthorityEffect:** `{self.authority_effect}`",
            f"**Corpus root:** `{self.corpus_root}`",
            f"**Total `*.contract.yaml`:** {self.total_contracts}",
            "",
            "## Kind histogram",
            "",
            "| kind | count |",
            "| --- | ---: |",
        ]
        for k, v in sorted(self.kind_histogram.items(), key=lambda x: (-x[1], x[0])):
            lines.append(f"| `{k}` | {v} |")
        lines.extend(
            [
                "",
                "## Status histogram",
                "",
                "| status | count |",
                "| --- | ---: |",
            ]
        )
        for k, v in sorted(self.status_histogram.items(), key=lambda x: (-x[1], x[0])):
            lines.append(f"| `{k}` | {v} |")
        lines.extend(
            [
                "",
                "## Disposition histogram (default suspect)",
                "",
                "| disposition | count |",
                "| --- | ---: |",
            ]
        )
        for k, v in sorted(
            self.disposition_histogram.items(), key=lambda x: (-x[1], x[0])
        ):
            lines.append(f"| `{k}` | {v} |")
        lines.extend(["", "## Anomalies OPEN", ""])
        if not self.anomalies:
            lines.append("_None._")
        else:
            lines.append("| code | detail |")
            lines.append("| --- | --- |")
            for a in self.anomalies:
                lines.append(
                    f"| `{a.get('code', '')}` | {a.get('detail', '').replace('|', '/')} |"
                )
        lines.extend(["", "## Nonclaims", ""])
        for n in self.nonclaims:
            lines.append(f"- {n}")
        lines.append("")
        lines.append("**AuthorityEffect: `None`.**")
        lines.append("")
        return "\n".join(lines)


def _normalize_scalar(raw: str) -> str:
    s = raw.strip()
    if (s.startswith('"') and s.endswith('"')) or (
        s.startswith("'") and s.endswith("'")
    ):
        return s[1:-1]
    return s


def parse_top_fields(text: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in text.splitlines():
        m = _FIELD_RE.match(line)
        if not m:
            continue
        key, val = m.group(1), _normalize_scalar(m.group(2))
        if key not in out:  # first top-level-ish occurrence wins
            out[key] = val
    return out


def load_review_index(path: Path | None) -> dict[str, str]:
    if path is None or not path.is_file():
        return {}
    data = json.loads(path.read_text(encoding="utf-8"))
    entries = data.get("entries") or data.get("by_relpath") or {}
    if isinstance(entries, dict):
        return {str(k): str(v) for k, v in entries.items()}
    return {}


def is_quoted_anomaly(raw_line_val: str) -> bool:
    s = raw_line_val.strip()
    return (s.startswith('"') and s.endswith('"')) or (
        s.startswith("'") and s.endswith("'")
    )


def build_census(
    corpus_root: Path | None = None,
    review_index_path: Path | None = None,
) -> CensusReport:
    corpus_root = corpus_root or _DEFAULT_CORPUS
    index = load_review_index(review_index_path or _DEFAULT_INDEX)
    kinds: Counter[str] = Counter()
    statuses: Counter[str] = Counter()
    dispositions: Counter[str] = Counter()
    anomalies: list[dict[str, str]] = []
    total = 0

    if corpus_root.is_dir():
        for path in sorted(corpus_root.rglob("*.contract.yaml")):
            total += 1
            try:
                text = path.read_text(encoding="utf-8", errors="replace")
            except OSError as e:
                anomalies.append({"code": "DEV-READ", "detail": f"{path}: {e}"})
                continue
            # raw quoted detection before normalize
            for line in text.splitlines():
                if line.startswith("kind:") and is_quoted_anomaly(
                    line.split(":", 1)[1]
                ):
                    anomalies.append(
                        {
                            "code": "DEV-KIND-DRIFT",
                            "detail": f"quoted kind in {path.relative_to(corpus_root)}",
                        }
                    )
                if line.startswith("status:") and is_quoted_anomaly(
                    line.split(":", 1)[1]
                ):
                    anomalies.append(
                        {
                            "code": "DEV-STATUS-DRIFT",
                            "detail": f"quoted status in {path.relative_to(corpus_root)}",
                        }
                    )
            fields = parse_top_fields(text)
            kind = fields.get("kind", "(missing)")
            status = fields.get("status", "(missing)")
            kinds[kind] += 1
            statuses[status] += 1
            try:
                rel = str(path.relative_to(corpus_root)).replace("\\", "/")
            except ValueError:
                rel = path.name
            disp = fields.get("review_status") or index.get(rel) or "suspect"
            if disp not in ("suspect", "admitted", "deprecated"):
                anomalies.append(
                    {
                        "code": "DEV-DISPOSITION",
                        "detail": f"unknown disposition {disp!r} for {rel}",
                    }
                )
                disp = "suspect"
            dispositions[disp] += 1

    # de-dupe anomaly details for stable counts
    seen: set[str] = set()
    uniq: list[dict[str, str]] = []
    for a in anomalies:
        key = a["code"] + "|" + a["detail"]
        if key in seen:
            continue
        seen.add(key)
        uniq.append(a)

    return CensusReport(
        corpus_root=str(corpus_root),
        total_contracts=total,
        kind_histogram=dict(kinds),
        status_histogram=dict(statuses),
        disposition_histogram=dict(dispositions),
        anomalies=uniq,
    )


def write_census(
    out_md: Path,
    out_json: Path | None = None,
    report: CensusReport | None = None,
) -> CensusReport:
    report = report or build_census()
    out_md.parent.mkdir(parents=True, exist_ok=True)
    out_md.write_text(report.to_markdown(), encoding="utf-8")
    if out_json is not None:
        out_json.write_text(
            json.dumps(report.to_dict(), indent=2) + "\n", encoding="utf-8"
        )
    return report


def main(argv: list[str] | None = None) -> int:
    import argparse

    p = argparse.ArgumentParser(description="C3-S0 corpus census")
    p.add_argument("--corpus", type=Path, default=_DEFAULT_CORPUS)
    p.add_argument("--index", type=Path, default=_DEFAULT_INDEX)
    p.add_argument(
        "--out-md",
        type=Path,
        default=(
            _REPO
            / "omega_engine"
            / "research"
            / "product_planning_office"
            / "sprints"
            / "sprint-oe-contract-003-s0"
            / "evidence"
            / "corpus_census_baseline.md"
        ),
    )
    p.add_argument(
        "--out-json",
        type=Path,
        default=(
            _REPO
            / "omega_engine"
            / "research"
            / "product_planning_office"
            / "sprints"
            / "sprint-oe-contract-003-s0"
            / "evidence"
            / "corpus_census_baseline.json"
        ),
    )
    args = p.parse_args(argv)
    report = build_census(corpus_root=args.corpus, review_index_path=args.index)
    write_census(args.out_md, args.out_json, report)
    print(
        f"census total={report.total_contracts} "
        f"kinds={len(report.kind_histogram)} "
        f"statuses={len(report.status_histogram)} "
        f"anomalies={len(report.anomalies)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


