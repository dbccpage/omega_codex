"""OEAGS-S1: consume CONTRACT-002 bijection residuals for watch/once mode.

Evidence-only residual ledger. Does not mint AuthorityEffect or refuse CI.
AuthorityEffect: None.
"""

from __future__ import annotations



import json
from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from omega_engine_governance.contracts.c2s1_bijection import BijectionReport, build_report

_PY_PKG = Path(__file__).resolve().parent
_REPO = _PY_PKG.parents[1]

DEFAULT_BASELINE_MD = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s1"
    / "evidence"
    / "bijection_report_baseline.md"
)

DEFAULT_BASELINE_JSON = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s1"
    / "evidence"
    / "bijection_report_baseline.json"
)


@dataclass
class ResidualRow:
    code: str
    disposition: str  # OPEN | PARTIAL | CLOSED
    detail: str
    source: str = "bijection"
    path: str = ""

    def to_ndjson(self) -> str:
        return json.dumps(asdict(self), ensure_ascii=False)


@dataclass
class OeagsBijectionPacket:
    authority_effect: str = "None"
    swarm: str = "OEAGS"
    mode: str = "once"
    generated_at: str = ""
    live: dict[str, Any] = field(default_factory=dict)
    baseline: dict[str, Any] | None = None
    residuals: list[ResidualRow] = field(default_factory=list)
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Residual ledger is diagnostic only",
            "Does not mint GlobalGreen or AuthorityEffect",
            "Does not auto-refuse CI (C2-S2 owns refuse)",
            "Watch mode must append only, not rewrite contracts",
        ]
    )

    def residuals_ndjson(self) -> str:
        return "\n".join(r.to_ndjson() for r in self.residuals) + (
            "\n" if self.residuals else ""
        )

    def to_markdown_receipt(self) -> str:
        lines = [
            "# OEAGS bijection residual receipt",
            "",
            f"**swarm:** `{self.swarm}`",
            f"**mode:** `{self.mode}`",
            f"**authority_effect:** `{self.authority_effect}`",
            f"**generated_at:** `{self.generated_at}`",
            "",
            "## Live counts",
            "",
            "| Metric | Value |",
            "| --- | ---: |",
            f"| crates | {self.live.get('crate_count', 0)} |",
            f"| leaf_rs | {self.live.get('rs_file_count', 0)} |",
            f"| contract_yaml | {self.live.get('contract_yaml_count', 0)} |",
            f"| rust_binding | {self.live.get('contracts_with_rust_binding', 0)} |",
            "",
        ]
        if self.baseline:
            lines.extend(
                [
                    "## Baseline comparison",
                    "",
                    "| Metric | Baseline | Live | Delta |",
                    "| --- | ---: | ---: | ---: |",
                ]
            )
            for key in (
                "crate_count",
                "rs_file_count",
                "contract_yaml_count",
                "contracts_with_rust_binding",
            ):
                base_val = int(self.baseline.get(key, 0))
                live_val = int(self.live.get(key, 0))
                lines.append(f"| {key} | {base_val} | {live_val} | {live_val - base_val} |")
            lines.append("")
        lines.extend(["## Residuals", ""])
        if not self.residuals:
            lines.append("_None._")
        else:
            lines.append("| Code | Disposition | Detail |")
            lines.append("| --- | --- | --- |")
            for r in self.residuals:
                detail = r.detail.replace("|", "\\|")
                lines.append(f"| `{r.code}` | {r.disposition} | {detail} |")
        lines.extend(["", "## Nonclaims", ""])
        for n in self.nonclaims:
            lines.append(f"- {n}")
        lines.append("")
        lines.append("**AuthorityEffect: `None`.**")
        lines.append("")
        return "\n".join(lines)


def report_counts(report: BijectionReport) -> dict[str, Any]:
    return {
        "crate_count": report.crate_count,
        "rs_file_count": report.rs_file_count,
        "contract_yaml_count": report.contract_yaml_count,
        "contracts_with_rust_binding": report.contracts_with_rust_binding,
    }


def parse_baseline_markdown(text: str) -> dict[str, int]:
    """Extract counts table from C2S1 baseline markdown."""
    mapping = {
        "Crates in include": "crate_count",
        "Leaf `.rs` files (scoped)": "rs_file_count",
        "`*.contract.yaml`": "contract_yaml_count",
        "Contracts with `rust_binding`": "contracts_with_rust_binding",
    }
    out: dict[str, int] = {}
    for line in text.splitlines():
        if not line.startswith("|"):
            continue
        parts = [p.strip() for p in line.strip("|").split("|")]
        if len(parts) != 2:
            continue
        label, val = parts
        if label in mapping and val.isdigit():
            out[mapping[label]] = int(val)
    return out


def load_baseline(
    md_path: Path | None = None,
    json_path: Path | None = None,
) -> dict[str, int] | None:
    json_path = json_path or DEFAULT_BASELINE_JSON
    if json_path.is_file():
        data = json.loads(json_path.read_text(encoding="utf-8"))
        return {
            k: int(data[k])
            for k in (
                "crate_count",
                "rs_file_count",
                "contract_yaml_count",
                "contracts_with_rust_binding",
            )
            if k in data
        }
    md_path = md_path or DEFAULT_BASELINE_MD
    if md_path.is_file():
        parsed = parse_baseline_markdown(md_path.read_text(encoding="utf-8"))
        return parsed or None
    return None


def residuals_from_report(report: BijectionReport) -> list[ResidualRow]:
    rows: list[ResidualRow] = []
    for r in report.residuals_open:
        rows.append(
            ResidualRow(
                code=r.get("code", "DEV-UNCONTRACTED"),
                disposition="OPEN",
                detail=r.get("detail", ""),
                source="bijection_live",
            )
        )
    return rows


def compare_baseline(
    live: dict[str, Any],
    baseline: dict[str, int],
) -> list[ResidualRow]:
    """Flag growth in leaf_rs without contract/yaml growth as pressure residual."""
    rows: list[ResidualRow] = []
    live_rs = int(live.get("rs_file_count", 0))
    base_rs = int(baseline.get("rs_file_count", 0))
    live_y = int(live.get("contract_yaml_count", 0))
    base_y = int(baseline.get("contract_yaml_count", 0))
    if live_rs > base_rs and live_y <= base_y:
        rows.append(
            ResidualRow(
                code="DEV-UNCONTRACTED",
                disposition="OPEN",
                detail=(
                    f"leaf_rs grew {base_rs}→{live_rs} while contract_yaml "
                    f"{base_y}→{live_y} (no corpus growth) — pressure residual"
                ),
                source="bijection_delta",
            )
        )
    if live_rs < base_rs:
        rows.append(
            ResidualRow(
                code="DEV-CORPUS",
                disposition="PARTIAL",
                detail=f"leaf_rs shrunk {base_rs}→{live_rs} (scope or tree change)",
                source="bijection_delta",
            )
        )
    return rows


def build_oeags_packet(
    mode: str = "once",
    crates_root: Path | None = None,
    corpus_root: Path | None = None,
    baseline_md: Path | None = None,
    baseline_json: Path | None = None,
) -> OeagsBijectionPacket:
    report = build_report(crates_root=crates_root, corpus_root=corpus_root)
    live = report_counts(report)
    baseline = load_baseline(md_path=baseline_md, json_path=baseline_json)
    residuals = residuals_from_report(report)
    if baseline:
        residuals.extend(compare_baseline(live, baseline))
    return OeagsBijectionPacket(
        mode=mode,
        generated_at=datetime.now(timezone.utc).isoformat(),
        live=live,
        baseline=baseline,
        residuals=residuals,
    )


def write_packet(
    out_dir: Path,
    packet: OeagsBijectionPacket | None = None,
    mode: str = "once",
) -> OeagsBijectionPacket:
    packet = packet or build_oeags_packet(mode=mode)
    out_dir.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    (out_dir / f"oeags_receipt_{stamp}.md").write_text(
        packet.to_markdown_receipt(), encoding="utf-8"
    )
    (out_dir / "residuals.ndjson").write_text(
        packet.residuals_ndjson(), encoding="utf-8"
    )
    # stable latest for watch consumers
    (out_dir / "oeags_receipt_latest.md").write_text(
        packet.to_markdown_receipt(), encoding="utf-8"
    )
    return packet


def write_baseline_json(
    path: Path | None = None, report: BijectionReport | None = None
) -> Path:
    report = report or build_report()
    path = path or DEFAULT_BASELINE_JSON
    path.parent.mkdir(parents=True, exist_ok=True)
    payload = report_counts(report)
    payload["authority_effect"] = "None"
    payload["unit"] = report.unit
    path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return path


def main(argv: list[str] | None = None) -> int:
    """CLI: write OEAGS residual packet under default sprint evidence/oeags/."""
    import argparse

    p = argparse.ArgumentParser(description="OEAGS bijection residual consumer")
    p.add_argument(
        "--out",
        type=Path,
        default=(
            _REPO
            / "omega_engine"
            / "research"
            / "product_planning_office"
            / "sprints"
            / "sprint-oe-oeags-s1"
            / "evidence"
            / "oeags"
        ),
    )
    p.add_argument("--mode", default="once", choices=("once", "watch", "weekly"))
    p.add_argument("--write-baseline-json", action="store_true")
    args = p.parse_args(argv)
    if args.write_baseline_json:
        path = write_baseline_json()
        print(f"wrote baseline json {path}")
    packet = write_packet(args.out, mode=args.mode)
    print(
        f"oeags residuals={len(packet.residuals)} "
        f"leaf_rs={packet.live.get('rs_file_count')} "
        f"yaml={packet.live.get('contract_yaml_count')} "
        f"out={args.out}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())


