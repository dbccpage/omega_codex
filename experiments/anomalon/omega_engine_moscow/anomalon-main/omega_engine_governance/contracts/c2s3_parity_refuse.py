"""C2-S3 typed parity refuse: wrap C2-S2 pilot with OEAGS-aligned refuse classes.

Reuses S2 pilot set and association logic. Never auto-writes contracts.
AuthorityEffect: None.
"""

from __future__ import annotations



import argparse
import json
from dataclasses import asdict, dataclass, field
from pathlib import Path
from typing import Any

from omega_engine_governance.contracts import c2s2_uncontracted_refuse as c2s2

def _find_anomalon_root() -> Path:
    cur = Path(__file__).resolve().parent
    while cur.parent != cur:
        if cur.name == "anomalon":
            return cur
        if (cur / "omega_engine" / "crates").exists() and cur.name != "omega_engine":
            return cur
        cur = cur.parent
    return Path(__file__).resolve().parents[6]

_REPO = _find_anomalon_root()

def _resolve_file(filename: str, default_path: Path) -> Path:
    if default_path.exists():
        return default_path
    cur = Path(__file__).resolve().parent
    for _ in range(10):
        matches = list(cur.glob(f"**/{filename}"))
        if matches:
            return matches[0]
        if cur.parent == cur:
            break
        cur = cur.parent
    return default_path

_DEFAULT_PILOT = c2s2._DEFAULT_PILOT
_DEFAULT_CORPUS = c2s2._DEFAULT_CORPUS
_DEFAULT_CLASSES = _resolve_file(
    "c2s3_refuse_classes.json",
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-002-s3"
    / "evidence"
    / "c2s3_refuse_classes.json",
)

REQUIRED_CLASS_CODES = (
    "DEV-UNCONTRACTED",
    "DEV-PARITY-STUB",
    "DEV-CORPUS",
    "DEV-BINDING",
    "DEV-THEATER",
    "DEV-AUTHORITY",
)

# Pilot association gap → this class (C2-S2 map)
DEFAULT_MISSING_CLASS = "DEV-UNCONTRACTED"


@dataclass
class TypedMissing:
    target: str
    refuse_class: str = DEFAULT_MISSING_CLASS


@dataclass
class ParityReport:
    authority_effect: str = "None"
    pilot_count: int = 0
    covered: list[str] = field(default_factory=list)
    missing: list[TypedMissing] = field(default_factory=list)
    corpus_bindings: int = 0
    refuse_classes_catalog: list[str] = field(default_factory=list)
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Typed refuse on S2 pilot only — not monorepo 100%",
            "Does not auto-generate contracts",
            "Does not eliminate RustPortPending estate",
            "AuthorityEffect None",
        ]
    )

    @property
    def ok(self) -> bool:
        return len(self.missing) == 0

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        return d

    def to_text(self) -> str:
        lines = [
            "C2S3 typed parity refuse report",
            f"authority_effect: {self.authority_effect}",
            f"pilot_count: {self.pilot_count}",
            f"corpus_bindings: {self.corpus_bindings}",
            f"covered: {len(self.covered)}",
            f"missing: {len(self.missing)}",
            f"ok: {self.ok}",
            f"catalog_codes: {len(self.refuse_classes_catalog)}",
            "",
        ]
        if self.missing:
            lines.append("MISSING:")
            for m in self.missing:
                lines.append(f"  - {m.target}  refuse_class={m.refuse_class}")
        else:
            lines.append("MISSING: (none)")
        lines.append("")
        lines.append("nonclaims:")
        for n in self.nonclaims:
            lines.append(f"  - {n}")
        lines.append("")
        return "\n".join(lines)


def load_refuse_classes(path: Path | None = None) -> list[str]:
    path = path or _DEFAULT_CLASSES
    data = json.loads(path.read_text(encoding="utf-8"))
    codes = [str(c["code"]) for c in data.get("classes") or []]
    return codes


def assert_catalog_complete(codes: list[str]) -> None:
    missing = [c for c in REQUIRED_CLASS_CODES if c not in codes]
    if missing:
        raise ValueError(f"refuse catalog missing codes: {missing}")


def run_parity_refuse(
    pilot_path: Path | None = None,
    corpus_root: Path | None = None,
    classes_path: Path | None = None,
) -> ParityReport:
    codes = load_refuse_classes(classes_path)
    assert_catalog_complete(codes)
    base = c2s2.run_refuse(pilot_path=pilot_path, corpus_root=corpus_root)
    typed = [
        TypedMissing(target=m, refuse_class=DEFAULT_MISSING_CLASS) for m in base.missing
    ]
    return ParityReport(
        pilot_count=base.pilot_count,
        covered=list(base.covered),
        missing=typed,
        corpus_bindings=base.corpus_bindings,
        refuse_classes_catalog=codes,
    )


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="C2-S3 typed parity refuse (S2 pilot)")
    p.add_argument("--pilot", type=Path, default=_DEFAULT_PILOT)
    p.add_argument("--corpus", type=Path, default=_DEFAULT_CORPUS)
    p.add_argument("--classes", type=Path, default=_DEFAULT_CLASSES)
    p.add_argument("--report", type=Path, default=None)
    p.add_argument("--json", action="store_true", help="emit JSON to stdout")
    args = p.parse_args(argv)
    report = run_parity_refuse(
        pilot_path=args.pilot,
        corpus_root=args.corpus,
        classes_path=args.classes,
    )
    if args.json:
        print(json.dumps(report.to_dict(), indent=2))
    else:
        text = report.to_text()
        print(text)
        if args.report:
            args.report.parent.mkdir(parents=True, exist_ok=True)
            args.report.write_text(text, encoding="utf-8")
    return 0 if report.ok else 1


if __name__ == "__main__":
    raise SystemExit(main())



