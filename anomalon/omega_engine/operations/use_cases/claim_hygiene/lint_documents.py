"""Use case: Claim-Hygiene Document Linter (U22).

Enforces:
- Exact comparison of bound numbers against receipt fields (zero tolerance).
- Conditional phrase checks:
  * "isolated sandbox" -> requires bound sandbox.profile
  * "RFC 8785" / "JCS" -> requires bound jcs canonical format
  * "advantage" / "outperforms" -> requires bound pre-registration / p-value
  * Negated mentions pass ("not RFC 8785", "no advantage").
  * Historical text fenced with 'historical', 'former', or 'superseded' pass.
- Link checks: bans absolute paths, file:///, .gemini/, and dangling links.
- Receipt freshness: script digest mismatch flags STALE_RECEIPT.
AuthorityEffect: None.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path
from typing import Any

import yaml

from anomalon.omega_engine.operations.domain.claim_hygiene.constants import (
    BANNED_LINK_PATTERNS,
    FORBIDDEN_HYPE_WORDS,
    HISTORICAL_FENCE_PATTERN,
)
from anomalon.omega_engine.operations.domain.claim_hygiene.enums import FindingCode
from anomalon.omega_engine.operations.domain.claim_hygiene.value_objects import (
    LintFinding,
    LintReport,
)

_LINK_REGEX = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")


def resolve_rfc6901_pointer(doc: Any, pointer: str) -> Any:
    """Resolves an RFC 6901 JSON pointer against a Python dict/list."""
    if not pointer or pointer == "/":
        return doc
    parts = pointer.lstrip("/").split("/")
    curr = doc
    for p in parts:
        token = p.replace("~1", "/").replace("~0", "~")
        if isinstance(curr, dict):
            if token not in curr:
                raise KeyError(f"Key '{token}' not found in dict")
            curr = curr[token]
        elif isinstance(curr, list):
            idx = int(token)
            curr = curr[idx]
        else:
            raise KeyError(f"Cannot traverse into scalar value at '{token}'")
    return curr


def _sandbox_unsupported(lower_line: str, text: str) -> bool:
    # 1. "isolated sandbox" or "sandboxed" check
    if "isolated sandbox" not in lower_line and "sandboxed" not in lower_line:
        return False
    if "not sandboxed" in lower_line or "no sandbox" in lower_line:
        return False
    # Look for bound sandbox evidence
    return "sandbox.profile" not in text and "profile:" not in text


def _jcs_unsupported(lower_line: str, text: str) -> bool:
    # 2. "RFC 8785" or "JCS" check
    if "rfc 8785" not in lower_line and "jcs" not in lower_line:
        return False
    if (
        "not rfc 8785" in lower_line
        or "not jcs" in lower_line
        or "without true jcs" in lower_line
    ):
        return False
    return "jcs-rfc8785" not in text and "jcs_canonicalize" not in text


def _advantage_unregistered(lower_line: str, text: str) -> bool:
    # 3. "advantage" or "outperforms" or "significant" check
    if (
        "advantage" not in lower_line
        and "outperforms" not in lower_line
        and "significant" not in lower_line
    ):
        return False
    if (
        "no advantage" in lower_line
        or "no significant" in lower_line
        or "not significant" in lower_line
    ):
        return False
    return "preregistration" not in text and "p_value" not in text and "mcnemar" not in text


class DocumentLinter:
    """Lints Markdown documents for claim hygiene and evidence binding."""

    def __init__(self, tolerance: float = 0.0) -> None:
        self.tolerance = tolerance

    def lint_file(self, document_path: str | Path) -> LintReport:
        path = Path(document_path).resolve()
        if not path.exists():
            return LintReport(
                document_path=str(path),
                findings=(
                    LintFinding(
                        code=FindingCode.DANGLING_LINK,
                        message=f"Document file does not exist: {path}",
                        locus=str(path),
                    ),
                ),
                passed=False,
            )

        text = path.read_text(encoding="utf-8")
        findings: list[LintFinding] = []

        # 1. Check Link hygiene
        findings.extend(self._lint_links(path, text))

        # 2. Check Number bindings via sidecar (claims.bind.yaml or <stem>.bind.yaml)
        findings.extend(self._lint_number_bindings(path, text))

        # 3. Check Conditional phrases and hype verbs
        findings.extend(self._lint_conditional_phrases(path, text))

        return LintReport(
            document_path=str(path),
            findings=tuple(findings),
            passed=len(findings) == 0,
            authority_effect="None",
        )

    def _lint_links(self, doc_path: Path, text: str) -> list[LintFinding]:
        findings: list[LintFinding] = []
        for line_no, line in enumerate(text.splitlines(), start=1):
            # Check banned raw patterns
            for pattern in BANNED_LINK_PATTERNS:
                if pattern.search(line):
                    findings.append(
                        LintFinding(
                            code=FindingCode.ABSOLUTE_LINK,
                            message=f"Absolute, machine-local, or file:/// link detected: {line.strip()}",
                            locus=f"{doc_path.name}:{line_no}",
                        )
                    )
            # Check markdown links for dangling references
            for m in _LINK_REGEX.finditer(line):
                target = m.group(2).split("#")[0].strip()
                if not target or target.startswith(("http://", "https://", "mailto:")):
                    continue
                # Relative local target
                target_path = (doc_path.parent / target).resolve()
                if not target_path.exists():
                    findings.append(
                        LintFinding(
                            code=FindingCode.DANGLING_LINK,
                            message=f"Dangling link target: '{target}'",
                            locus=f"{doc_path.name}:{line_no}",
                        )
                    )
        return findings

    def _load_bindings(self, sidecar: Path, findings: list[LintFinding]) -> list | None:
        try:
            return yaml.safe_load(sidecar.read_text(encoding="utf-8")) or []
        except Exception as exc:
            findings.append(
                LintFinding(
                    code=FindingCode.MISSING_EVIDENCE,
                    message=f"Malformed sidecar {sidecar.name}: {exc}",
                    locus=sidecar.name,
                )
            )
            return None

    def _note_unbound_anchor(
        self, doc_path: Path, text: str, anchor: str, findings: list[LintFinding]
    ) -> None:
        if anchor and anchor not in text:
            findings.append(
                LintFinding(
                    code=FindingCode.UNBOUND_NUMBER,
                    message=f"Anchor '{anchor}' from sidecar not found in document text",
                    locus=doc_path.name,
                )
            )

    def _read_receipt(
        self,
        doc_path: Path,
        sidecar: Path,
        receipt_rel: object,
        findings: list[LintFinding],
    ) -> tuple[Path, Any] | None:
        receipt_path = (doc_path.parent / str(receipt_rel)).resolve()
        if not receipt_path.exists():
            findings.append(
                LintFinding(
                    code=FindingCode.DANGLING_LINK,
                    message=f"Bound receipt not found: {receipt_rel}",
                    locus=sidecar.name,
                )
            )
            return None
        try:
            return receipt_path, json.loads(receipt_path.read_text(encoding="utf-8"))
        except Exception as exc:
            findings.append(
                LintFinding(
                    code=FindingCode.MISSING_EVIDENCE,
                    message=f"Cannot read receipt JSON {receipt_rel}: {exc}",
                    locus=receipt_path.name,
                )
            )
            return None

    def _note_stale_script(
        self,
        doc_path: Path,
        receipt_rel: object,
        receipt_path: Path,
        script_rel: object,
        expected_digest: object,
        findings: list[LintFinding],
    ) -> None:
        script_path = (doc_path.parent / str(script_rel)).resolve()
        if not script_path.exists():
            return
        actual_digest = f"sha256:{hashlib.sha256(script_path.read_bytes()).hexdigest()}"
        if expected_digest != actual_digest:
            findings.append(
                LintFinding(
                    code=FindingCode.STALE_RECEIPT,
                    message=f"Receipt {receipt_rel} is stale: script {script_rel} digest mismatch",
                    locus=receipt_path.name,
                )
            )

    def _append_script_staleness(
        self,
        doc_path: Path,
        receipt_rel: object,
        receipt_path: Path,
        receipt_data: Any,
        findings: list[LintFinding],
    ) -> None:
        # Check receipt freshness if script_digests present
        scripts = receipt_data.get("scripts") or receipt_data.get("script_digests", {})
        if not isinstance(scripts, dict):
            return
        for script_rel, expected_digest in scripts.items():
            self._note_stale_script(
                doc_path, receipt_rel, receipt_path, script_rel, expected_digest, findings
            )

    def _append_number_mismatch(
        self,
        doc_path: Path,
        anchor: str,
        declared_val: object,
        actual_val: object,
        findings: list[LintFinding],
    ) -> None:
        # Compare values: exact integer vs integer, exact string representation
        numeric = isinstance(declared_val, (int, float)) and isinstance(actual_val, (int, float))
        if self.tolerance > 0.0 and numeric:
            if abs(float(declared_val) - float(actual_val)) > self.tolerance:
                findings.append(
                    LintFinding(
                        code=FindingCode.NUMBER_MISMATCH,
                        message=f"Number mismatch for '{anchor}': declared {declared_val} != receipt {actual_val}",
                        locus=doc_path.name,
                    )
                )
            return
        str_declared = str(declared_val).strip()
        str_actual = str(actual_val).strip()
        if str_declared != str_actual:
            findings.append(
                LintFinding(
                    code=FindingCode.NUMBER_MISMATCH,
                    message=f"Exact mismatch for '{anchor}': declared {str_declared} != receipt {str_actual}",
                    locus=doc_path.name,
                )
            )

    def _lint_one_binding(
        self,
        doc_path: Path,
        text: str,
        sidecar: Path,
        binding: dict,
        findings: list[LintFinding],
    ) -> None:
        anchor = str(binding.get("anchor", ""))
        declared_val = binding.get("value")
        receipt_rel = binding.get("receipt")
        pointer = binding.get("pointer", "/")
        self._note_unbound_anchor(doc_path, text, anchor, findings)
        if not receipt_rel:
            return
        loaded = self._read_receipt(doc_path, sidecar, receipt_rel, findings)
        if loaded is None:
            return
        receipt_path, receipt_data = loaded
        self._append_script_staleness(doc_path, receipt_rel, receipt_path, receipt_data, findings)
        try:
            actual_val = resolve_rfc6901_pointer(receipt_data, pointer)
        except Exception as exc:
            findings.append(
                LintFinding(
                    code=FindingCode.MISSING_EVIDENCE,
                    message=f"Pointer '{pointer}' failed in {receipt_rel}: {exc}",
                    locus=receipt_path.name,
                )
            )
            return
        self._append_number_mismatch(doc_path, anchor, declared_val, actual_val, findings)

    def _lint_number_bindings(self, doc_path: Path, text: str) -> list[LintFinding]:
        findings: list[LintFinding] = []
        sidecar_candidates = [
            doc_path.with_name("claims.bind.yaml"),
            doc_path.with_suffix(".bind.yaml"),
        ]
        sidecar = next((p for p in sidecar_candidates if p.exists()), None)
        if not sidecar:
            return findings
        bindings_data = self._load_bindings(sidecar, findings)
        if bindings_data is None:
            return findings
        for binding in bindings_data:
            self._lint_one_binding(doc_path, text, sidecar, binding, findings)
        return findings

    def _append_phrase_finding(
        self,
        findings: list[LintFinding],
        code: FindingCode,
        message: str,
        doc_path: Path,
        line_no: int,
    ) -> None:
        findings.append(
            LintFinding(code=code, message=message, locus=f"{doc_path.name}:{line_no}")
        )

    def _append_hype_findings(
        self, doc_path: Path, line_no: int, lower_line: str, findings: list[LintFinding]
    ) -> None:
        for verb in FORBIDDEN_HYPE_WORDS:
            pattern = rf"\b{re.escape(verb)}\b"
            if not re.search(pattern, lower_line):
                continue
            if f"not {verb}" in lower_line or f"does not {verb}" in lower_line:
                continue
            self._append_phrase_finding(
                findings,
                FindingCode.FORBIDDEN_HYPE_VERB,
                f"Forbidden hype word '{verb}' in un-fenced prose",
                doc_path,
                line_no,
            )

    def _lint_conditional_line(
        self, doc_path: Path, text: str, line_no: int, lower_line: str, findings: list[LintFinding]
    ) -> None:
        if _sandbox_unsupported(lower_line, text):
            self._append_phrase_finding(
                findings,
                FindingCode.SANDBOX_UNSUPPORTED,
                "Claim of 'isolated sandbox' without bound sandbox.profile evidence",
                doc_path,
                line_no,
            )
        if _jcs_unsupported(lower_line, text):
            self._append_phrase_finding(
                findings,
                FindingCode.JCS_UNSUPPORTED,
                "Claim of 'RFC 8785' / 'JCS' without canonical_format or jcs_canonicalize binding",
                doc_path,
                line_no,
            )
        if _advantage_unregistered(lower_line, text):
            self._append_phrase_finding(
                findings,
                FindingCode.ADVANTAGE_UNREGISTERED,
                "Claim of 'advantage' / 'outperforms' without bound pre-registration or p-value",
                doc_path,
                line_no,
            )
        self._append_hype_findings(doc_path, line_no, lower_line, findings)

    def _lint_conditional_phrases(self, doc_path: Path, text: str) -> list[LintFinding]:
        findings: list[LintFinding] = []
        lines = text.splitlines()
        for line_no, raw_line in enumerate(lines, start=1):
            line = raw_line.strip()
            if not line or line.startswith(("#", "<!--")):
                continue
            # If line is inside a historical or superseded fence, skip
            if HISTORICAL_FENCE_PATTERN.search(line):
                continue
            self._lint_conditional_line(doc_path, text, line_no, line.lower(), findings)
        return findings
