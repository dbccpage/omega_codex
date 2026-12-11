"""C3-S1 vocabulary refuse-unknown pilot.

Normalize quotes + aliases; report or strict refuse on unknown kind/status.
Does not rewrite corpus. Default missing-kind is residual, not hard fail.
AuthorityEffect: None.
"""

from __future__ import annotations
from pydantic import ConfigDict



import argparse
import json
from collections import Counter
from dataclasses import field
from pydantic.dataclasses import dataclass
from pathlib import Path

from omega_engine_governance.contracts.c3s0_corpus_census import parse_top_fields

_PY_PKG = Path(__file__).resolve().parent
_REPO = _PY_PKG.parents[1]
_DEFAULT_CORPUS = (
    _REPO
    / "omega_engine"
    / "crates"
    / "omega_engine_governance.contracts"
    / "src"
    / "contracts_system"
)
_DEFAULT_VOCAB = (
    _REPO
    / "omega_engine"
    / "research"
    / "product_planning_office"
    / "sprints"
    / "sprint-oe-contract-003-s1"
    / "evidence"
    / "vocab_freeze_v1.json"
)


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class VocabFreeze:
    canonical_kinds: set[str]
    canonical_statuses: set[str]
    kind_aliases: dict[str, str]
    status_aliases: dict[str, str]

    @classmethod
    def load(cls, path: Path) -> "VocabFreeze":
        data = json.loads(path.read_text(encoding="utf-8"))
        return cls(
            canonical_kinds=set(data["canonical_kinds"]),
            canonical_statuses=set(data["canonical_statuses"]),
            kind_aliases={
                str(k): str(v) for k, v in data.get("kind_aliases", {}).items()
            },
            status_aliases={
                str(k): str(v) for k, v in data.get("status_aliases", {}).items()
            },
        )


def normalize_token(raw: str | None, aliases: dict[str, str]) -> str | None:
    if raw is None:
        return None
    s = raw.strip()
    if (s.startswith('"') and s.endswith('"')) or (
        s.startswith("'") and s.endswith("'")
    ):
        s = s[1:-1]
    if s in aliases:
        return aliases[s]
    # also try quoted form as alias key
    q = f'"{s}"'
    if q in aliases:
        return aliases[q]
    return s


@dataclass(config=ConfigDict(arbitrary_types_allowed=True))
class VocabRefuseReport:
    authority_effect: str = "None"
    mode: str = "report"
    total: int = 0
    ok_kind: int = 0
    ok_status: int = 0
    missing_kind: int = 0
    missing_status: int = 0
    unknown_kind: int = 0
    unknown_status: int = 0
    unknown_kind_values: dict[str, int] = field(default_factory=dict)
    unknown_status_values: dict[str, int] = field(default_factory=dict)
    sample_missing_kind: list[str] = field(default_factory=list)
    nonclaims: list[str] = field(
        default_factory=lambda: [
            "Pilot vocabulary refuse only",
            "Missing kind residual unless --fail-missing-kind",
            "Does not rewrite corpus",
            "AuthorityEffect None",
        ]
    )

    def strict_should_fail(self, fail_missing_kind: bool) -> bool:
        if self.unknown_kind > 0 or self.unknown_status > 0:
            return True
        if fail_missing_kind and self.missing_kind > 0:
            return True
        return False

    def to_text(self) -> str:
        lines = [
            "C3S1 vocabulary refuse report",
            f"authority_effect: {self.authority_effect}",
            f"mode: {self.mode}",
            f"total: {self.total}",
            f"ok_kind: {self.ok_kind}",
            f"ok_status: {self.ok_status}",
            f"missing_kind: {self.missing_kind}",
            f"missing_status: {self.missing_status}",
            f"unknown_kind: {self.unknown_kind}",
            f"unknown_status: {self.unknown_status}",
            "",
            "unknown_kind_values:",
        ]
        for k, v in sorted(
            self.unknown_kind_values.items(), key=lambda x: (-x[1], x[0])
        ):
            lines.append(f"  {k}: {v}")
        if not self.unknown_kind_values:
            lines.append("  (none)")
        lines.append("unknown_status_values:")
        for k, v in sorted(
            self.unknown_status_values.items(), key=lambda x: (-x[1], x[0])
        ):
            lines.append(f"  {k}: {v}")
        if not self.unknown_status_values:
            lines.append("  (none)")
        lines.append("")
        lines.append(f"sample_missing_kind ({len(self.sample_missing_kind)} shown):")
        for s in self.sample_missing_kind[:20]:
            lines.append(f"  - {s}")
        lines.append("")
        lines.append("nonclaims:")
        for n in self.nonclaims:
            lines.append(f"  - {n}")
        lines.append("")
        return "\n".join(lines)


def evaluate_corpus(
    vocab: VocabFreeze,
    corpus_root: Path,
    mode: str = "report",
) -> VocabRefuseReport:
    report = VocabRefuseReport(mode=mode)
    if not corpus_root.is_dir():
        return report
    unk_k: Counter[str] = Counter()
    unk_s: Counter[str] = Counter()
    for path in sorted(corpus_root.rglob("*.contract.yaml")):
        report.total += 1
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            report.missing_kind += 1
            continue
        fields = parse_top_fields(text)
        raw_kind = fields.get("kind")
        raw_status = fields.get("status")
        kind = normalize_token(raw_kind, vocab.kind_aliases)
        status = normalize_token(raw_status, vocab.status_aliases)
        try:
            rel = str(path.relative_to(corpus_root)).replace("\\", "/")
        except ValueError:
            rel = path.name

        if not kind or kind == "(missing)":
            report.missing_kind += 1
            if len(report.sample_missing_kind) < 50:
                report.sample_missing_kind.append(rel)
        elif kind in vocab.canonical_kinds:
            report.ok_kind += 1
        else:
            report.unknown_kind += 1
            unk_k[kind] += 1

        if not status:
            report.missing_status += 1
        elif status in vocab.canonical_statuses:
            report.ok_status += 1
        else:
            report.unknown_status += 1
            unk_s[status] += 1

    report.unknown_kind_values = dict(unk_k)
    report.unknown_status_values = dict(unk_s)
    return report


def run(
    vocab_path: Path | None = None,
    corpus_root: Path | None = None,
    mode: str = "report",
    fail_missing_kind: bool = False,
) -> tuple[VocabRefuseReport, int]:
    vocab_path = vocab_path or _DEFAULT_VOCAB
    corpus_root = corpus_root or _DEFAULT_CORPUS
    vocab = VocabFreeze.load(vocab_path)
    report = evaluate_corpus(vocab, corpus_root, mode=mode)
    if mode == "report":
        return report, 0
    if mode == "strict":
        return report, (1 if report.strict_should_fail(fail_missing_kind) else 0)
    raise ValueError(f"unknown mode: {mode}")


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description="C3-S1 vocabulary refuse pilot")
    p.add_argument("--vocab", type=Path, default=_DEFAULT_VOCAB)
    p.add_argument("--corpus", type=Path, default=_DEFAULT_CORPUS)
    p.add_argument(
        "--mode",
        choices=("report", "strict"),
        default="report",
        help="report=exit 0 always; strict=exit 1 on unknown after normalize",
    )
    p.add_argument(
        "--fail-missing-kind",
        action="store_true",
        help="with strict: also fail when kind field missing",
    )
    p.add_argument("--report", type=Path, default=None)
    args = p.parse_args(argv)
    report, code = run(
        vocab_path=args.vocab,
        corpus_root=args.corpus,
        mode=args.mode,
        fail_missing_kind=args.fail_missing_kind,
    )
    text = report.to_text()
    print(text)
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(text, encoding="utf-8")
    return code


if __name__ == "__main__":
    raise SystemExit(main())





