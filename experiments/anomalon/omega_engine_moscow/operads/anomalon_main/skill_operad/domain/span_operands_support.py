from __future__ import annotations

import hashlib
import re
from dataclasses import dataclass, field
from typing import Callable, Sequence
from .colours import ADMITTED_FINITE_COLOURS, Colour
from .errors import ArityMismatchError, DomainError, IllTypedCompositionError, InvalidColourError
from omega_engine_operations.domain.rop.result import Err, Ok, Result


def _infer_colour_from_heading(heading: str) -> tuple[str, str]:
    """Infers the multicategory colour and role from markdown section heading keywords."""
    h_strip = heading.strip("# \t\r\n")
    h_lower = h_strip.lower()
    if heading.startswith("# ") or h_lower.endswith("title"):
        return ("Contract", "title_section")
    if any(
        (
            k in h_lower
            for k in (
                "rule",
                "invariant",
                "principle",
                "contract",
                "boundary",
                "directive",
                "frontmatter",
            )
        )
    ):
        return ("Contract", "contract_section")
    if any(
        (k in h_lower for k in ("code", "implementation", "script", "syntax", "python", "rust"))
    ):
        return ("Code", "code_section")
    if any((k in h_lower for k in ("proof", "derivation", "lemma", "theorem", "axiom", "formal"))):
        return ("Proof", "proof_section")
    if any(
        (
            k in h_lower
            for k in (
                "receipt",
                "evidence",
                "check",
                "hash",
                "acceptance criteria",
                "benchmark",
                "verification",
            )
        )
    ):
        return ("Receipt", "receipt_section")
    if any(
        (k in h_lower for k in ("audit", "critique", "adversary", "red-team", "defect", "antibody"))
    ):
        return ("Audit", "audit_section")
    if any((k in h_lower for k in ("diagram", "figure", "visual", "dime", "dag", "ast"))):
        return ("Diagram", "diagram_section")
    if any((k in h_lower for k in ("ledger", "register", "queue", "log", "headstone"))):
        return ("Ledger", "ledger_section")
    if any((k in h_lower for k in ("workflow", "step", "state", "protocol", "pipeline"))):
        return ("State", "workflow_section")
    return ("State", "general_section")


def partition_markdown_document(
    content: str, file_path: str = "document.md"
) -> Result[DocumentSpanPartition, DomainError]:
    """Partition a markdown document into typed, content-addressed SpanOperand objects."""
    from .document_span_partition import DocumentSpanPartition
    from .span_operand import SpanOperand

    raw_bytes = content.encode("utf-8")
    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        return Err(
            DomainError("UTF8_BOM_DETECTED", f"Document {file_path} contains forbidden UTF-8 BOM.")
        )
    lines = content.splitlines(keepends=True)
    total_lines = len(lines)
    total_bytes = len(raw_bytes)
    if total_lines == 0:
        return Ok(
            DocumentSpanPartition(file_path=file_path, total_lines=0, total_bytes=0, spans=())
        )
    spans: list[SpanOperand] = []
    line_idx = 0
    curr_byte_offset = 0
    if lines[0].strip() == "---":
        fm_end = -1
        for i in range(1, total_lines):
            if lines[i].strip() == "---":
                fm_end = i
                break
        if fm_end != -1:
            fm_lines = lines[: fm_end + 1]
            fm_text = "".join(fm_lines)
            fm_bytes = fm_text.encode("utf-8")
            spans.append(
                SpanOperand(
                    file_path=file_path,
                    start_line=1,
                    end_line=fm_end + 1,
                    byte_offset=0,
                    byte_length=len(fm_bytes),
                    colour="Contract",
                    content_sha256=hashlib.sha256(fm_bytes).hexdigest(),
                    raw_text=fm_text,
                    role="frontmatter",
                )
            )
            line_idx = fm_end + 1
            curr_byte_offset = len(fm_bytes)
    sec_start_line = line_idx + 1
    sec_byte_offset = curr_byte_offset
    sec_lines: list[str] = []
    sec_heading = "Header" if spans else "Introduction"
    while line_idx < total_lines:
        line = lines[line_idx]
        is_header = line.startswith("#") and (not line.startswith("```"))
        if is_header and sec_lines:
            if "".join(sec_lines).strip():
                sec_text = "".join(sec_lines)
                sec_bytes = sec_text.encode("utf-8")
                colour, role = _infer_colour_from_heading(sec_heading)
                spans.append(
                    SpanOperand(
                        file_path=file_path,
                        start_line=sec_start_line,
                        end_line=line_idx,
                        byte_offset=sec_byte_offset,
                        byte_length=len(sec_bytes),
                        colour=colour,
                        content_sha256=hashlib.sha256(sec_bytes).hexdigest(),
                        raw_text=sec_text,
                        role=role,
                    )
                )
            sec_start_line = line_idx + 1
            sec_byte_offset = curr_byte_offset
            sec_lines = [line]
            sec_heading = line.strip("# \t\r\n")
        else:
            if not sec_lines and is_header:
                sec_heading = line.strip("# \t\r\n")
            sec_lines.append(line)
        curr_byte_offset += len(line.encode("utf-8"))
        line_idx += 1
    if sec_lines and "".join(sec_lines).strip():
        sec_text = "".join(sec_lines)
        sec_bytes = sec_text.encode("utf-8")
        colour, role = _infer_colour_from_heading(sec_heading)
        spans.append(
            SpanOperand(
                file_path=file_path,
                start_line=sec_start_line,
                end_line=total_lines,
                byte_offset=sec_byte_offset,
                byte_length=len(sec_bytes),
                colour=colour,
                content_sha256=hashlib.sha256(sec_bytes).hexdigest(),
                raw_text=sec_text,
                role=role,
            )
        )
    return Ok(
        DocumentSpanPartition(
            file_path=file_path,
            total_lines=total_lines,
            total_bytes=total_bytes,
            spans=tuple(spans),
        )
    )


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .document_span_partition import DocumentSpanPartition
