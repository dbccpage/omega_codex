"""Offline deterministic source parsers for .tex, .md, .pdf, .lean, and .rs.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
from pathlib import Path
import re
from typing import List, Tuple

from ...domain.models.external_ingest import ParsedSourceDecomposition
from ...domain.ports.external_ingest_port import SourceParserPort


def _extract_pdf_text(raw_bytes: bytes) -> str:
    try:
        import pymupdf  # type: ignore

        with pymupdf.open(stream=raw_bytes, filetype="pdf") as doc:
            return "\n".join(page.get_text() for page in doc)
    except Exception:
        return raw_bytes.decode("utf-8", errors="replace")


def _extract_subject_hints(text: str) -> Tuple[str, ...]:
    lowered = text.lower()
    hints: List[str] = []
    keyword_map = (
        ("MSC2020", ("theorem", "monoid", "finite-state", "retention", "optimization", "lemma")),
        ("PhySH", ("schrodinger", "gauge", "quantum", "relativity", "horizon", "lattice", "hamiltonian")),
        ("PhilPapers", ("epistemology", "ontology", "philosophy", "semantics")),
        ("IEEE", ("control-system", "control system", "discretization", "fault-tolerant", "robust")),
        ("MeSH", ("clinical", "biostatistics", "epidemiology", "trial", "protocol")),
        ("ATLA", ("theology", "creation", "cosmos", "doctrinal")),
    )
    for sys_name, words in keyword_map:
        if any(w in lowered for w in words):
            hints.append(sys_name)
    return tuple(hints)


def _extract_terms(text: str) -> Tuple[Tuple[str, ...], Tuple[str, ...]]:
    defines = list(dict.fromkeys(re.findall(r"`(T_[A-Za-z0-9_]+|S[0-9]+_[A-Za-z0-9_]+|M[0-9]+_[A-Za-z0-9_]+)`", text)))
    for m in re.finditer(r"\b(T_[A-Za-z0-9_]+)\b", text):
        if m.group(1) not in defines:
            defines.append(m.group(1))
    holds: List[str] = []
    for m in re.finditer(r"\b(S[0-9]+_[A-Za-z0-9_]+)\b", text):
        if m.group(1) not in holds:
            holds.append(m.group(1))
    for m in re.finditer(r"\$([A-Za-z0-9_]+)\$", text):
        tok = f"T_{m.group(1)}"
        if tok not in defines:
            defines.append(tok)
    return tuple(defines), tuple(holds)


class DeterministicSourceParser(SourceParserPort):
    """Parses external documents, Lean modules, and Rust checks offline."""

    def parse(
        self,
        raw_bytes: bytes,
        *,
        filename: str = "",
        media_type: str = "",
        scheme_hint: str | None = None,
        identifier_hint: str | None = None,
        uri_hint: str | None = None,
    ) -> ParsedSourceDecomposition:
        ext = Path(filename).suffix.lower() if filename else ""
        media = media_type.strip().lower().split(";", 1)[0].strip()
        ext_modality_map = {
            ".lean": ("lean", "code"),
            ".rs": ("rust", "code"),
            ".py": ("python", "code"),
            ".js": ("code", "code"),
            ".ts": ("code", "code"),
            ".sh": ("code", "code"),
            ".sql": ("code", "code"),
            ".csv": ("csv", "data"),
            ".tsv": ("tsv", "data"),
            ".json": ("json", "data"),
            ".jsonl": ("data", "data"),
            ".yaml": ("yaml", "data"),
            ".yml": ("yaml", "data"),
            ".toml": ("data", "data"),
            ".xml": ("data", "data"),
            ".tex": ("arxiv_tex", "prose"),
            ".md": ("markdown", "prose"),
            ".markdown": ("markdown", "prose"),
            ".rst": ("prose", "prose"),
            ".pdf": ("pdf", "prose"),
            ".txt": ("text", "prose"),
        }
        media_modality_map = {
            "text/x-lean": ("lean", "code"),
            "text/x-rust": ("rust", "code"),
            "text/x-python": ("python", "code"),
            "application/x-python": ("python", "code"),
            "text/csv": ("csv", "data"),
            "application/csv": ("csv", "data"),
            "text/tab-separated-values": ("tsv", "data"),
            "application/json": ("json", "data"),
            "text/json": ("json", "data"),
            "application/yaml": ("yaml", "data"),
            "text/yaml": ("yaml", "data"),
            "application/x-yaml": ("yaml", "data"),
            "application/x-tex": ("arxiv_tex", "prose"),
            "text/x-tex": ("arxiv_tex", "prose"),
            "text/markdown": ("markdown", "prose"),
            "application/pdf": ("pdf", "prose"),
        }
        ext_info = ext_modality_map.get(ext)
        media_info = media_modality_map.get(media)
        if media and media not in ("text/plain", "application/octet-stream") and media_info is None:
            for mkey, minfo in media_modality_map.items():
                if mkey in media:
                    media_info = minfo
                    break

        is_pdf = ext == ".pdf" or "pdf" in media or raw_bytes.startswith(b"%PDF-")
        text = _extract_pdf_text(raw_bytes) if is_pdf else raw_bytes.decode("utf-8", errors="replace")
        norm_text = text.replace("\r\n", "\n").strip()
        emb_sha = hashlib.sha256(norm_text.encode("utf-8")).hexdigest()
        sha_short = hashlib.sha256(raw_bytes).hexdigest()[:12]

        defect_notes: List[str] = []
        theorems: List[str] = []
        rust_tests: List[str] = []
        lean_module = ""
        source_kind = "text"

        is_numeric_ext = bool(re.fullmatch(r"\.[0-9]+", ext))
        unknown_ext = bool(ext) and not is_numeric_ext and ext_info is None
        unknown_media = bool(media) and media not in ("text/plain",) and media_info is None
        has_binary_nul = b"\x00" in raw_bytes and not is_pdf
        modality_conflict = bool(ext_info and media_info and ext_info[1] != media_info[1])
        pdf_header_conflict = bool(ext_info and ext_info[1] != "prose" and raw_bytes.startswith(b"%PDF-"))

        is_python = (not modality_conflict and not pdf_header_conflict) and (
            ext == ".py" or (media_info is not None and media_info[0] == "python")
        )
        is_code_ext = (not modality_conflict and not pdf_header_conflict and not is_python) and (
            ext in (".js", ".ts", ".sh", ".sql")
        )
        is_data = (not modality_conflict and not pdf_header_conflict) and (
            (ext_info is not None and ext_info[1] == "data")
            or (media_info is not None and media_info[1] == "data")
        )
        is_lean = (not modality_conflict and not pdf_header_conflict and not is_python and not is_code_ext and not is_data) and (
            ext == ".lean"
            or (
                (ext in ("", ".txt") or is_numeric_ext)
                and bool(
                    re.search(
                        r"(?m)^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|unsafe)\s+)*(?:namespace|theorem|lemma|axiom)\s+",
                        text,
                    )
                    or re.search(
                        r"(?m)^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|unsafe)\s+)*constant\s+[^\s:({]+\s*:",
                        text,
                    )
                )
            )
        )
        is_rust = (not modality_conflict and not pdf_header_conflict and not is_python and not is_code_ext and not is_data and not is_lean) and (
            ext == ".rs"
            or ((ext in ("", ".txt") or is_numeric_ext) and ("#[test]" in text or ("fn " in text and "assert" in text)))
        )
        is_tex = (not modality_conflict and not is_python and not is_code_ext and not is_data) and (
            ext == ".tex" or "\\title{" in text or "\\begin{abstract}" in text or "\\section{" in text
        )
        is_md = (not modality_conflict and not is_python and not is_code_ext and not is_data) and (
            ext in (".md", ".markdown", ".rst") or text.lstrip().startswith("#")
        )

        if modality_conflict or pdf_header_conflict or unknown_ext or unknown_media or has_binary_nul:
            source_kind = "conflict" if (modality_conflict or pdf_header_conflict) else "unknown"
            if modality_conflict or pdf_header_conflict:
                defect_notes.append("DEFECT_NOTE: Conflicting filename extension and media_type/header modality")
            title = filename or f"Unknown Source {sha_short}"
            summary = f"Unrecognized or ambiguous modality artifact ({filename or media or 'binary'})."
        elif is_python:
            source_kind = "python"
            title = f"Python Module {filename or sha_short}"
            summary = f"Extracted Python source {filename or sha_short}."
        elif is_code_ext:
            source_kind = "code"
            title = f"Code Artifact {filename or sha_short}"
            summary = f"Extracted code artifact from {filename or sha_short}."
        elif is_data:
            if ext_info and ext_info[1] == "data":
                source_kind = ext_info[0]
            elif media_info and media_info[1] == "data":
                source_kind = media_info[0]
            else:
                source_kind = "data"
            title = f"Data Artifact {filename or sha_short}"
            summary = f"Extracted structured data artifact ({source_kind}) from {filename or sha_short}."
        elif is_lean:
            source_kind = "lean"
            ns_match = re.search(r"(?m)^\s*namespace\s+([A-Za-z0-9_.]+)", text)
            stem = Path(filename).stem if filename else f"External_{sha_short}"
            lean_module = ns_match.group(1) if ns_match else stem
            theorems = re.findall(r"(?m)^\s*(?:theorem|lemma)\s+([A-Za-z0-9_']+)", text)
            if not theorems:
                theorems = [f"{stem}_candidate"]
            stripped = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
            stripped = re.sub(r"--[^\n]*", "", stripped)
            if re.search(r"\b(?:sorry|admit)\b", stripped):
                defect_notes.append("DEFECT_NOTE: Lean proof escape hatch (sorry/admit) detected")
            if "Classical.choice" in stripped or re.search(r"\bLean\.(?:ofReduceBool|trustCompiler)\b", stripped):
                defect_notes.append("DEFECT_NOTE: Disallowed Lean axiom (Classical.choice) detected")
            custom_axioms: List[str] = []
            for m in re.finditer(
                r"(?m)^\s*(?:(?:@\[[^\]]*\]|private|protected|noncomputable|unsafe)\s+)*(?:axiom|constant)\s+([^\s:({]+)",
                stripped,
            ):
                ax_name = m.group(1)
                if ax_name not in ("propext", "Quot.sound") and ax_name not in custom_axioms:
                    custom_axioms.append(ax_name)
            if custom_axioms:
                defect_notes.append(
                    f"DEFECT_NOTE: Custom Lean axiom/constant declaration(s) detected: {', '.join(custom_axioms)}"
                )
            if "???" in stripped or re.search(r":\s*:=", stripped):
                defect_notes.append("DEFECT_NOTE: Malformed Lean syntax detected")
            title = f"Lean Module {lean_module}"
            summary = f"Extracted Lean declarations ({', '.join(theorems)}) from {filename or lean_module}."
        elif is_rust:
            source_kind = "rust"
            rust_tests = re.findall(r"#\[test\]\s*(?:async\s+)?fn\s+([A-Za-z0-9_]+)", text)
            if not rust_tests:
                rust_tests = re.findall(r"(?m)^\s*(?:pub\s+)?fn\s+([A-Za-z0-9_]+)", text)
            title = f"Rust Check {filename or sha_short}"
            summary = f"Extracted Rust check(s) ({', '.join(rust_tests) or 'check'}) from {filename or sha_short}."
        elif is_tex:
            source_kind = "arxiv_tex"
            t_match = re.search(r"\\title\{([^}]+)\}", text)
            a_match = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", text, flags=re.S)
            title = t_match.group(1).strip() if t_match else (filename or f"arXiv Source {sha_short}")
            summary = a_match.group(1).strip() if a_match else norm_text[:400]
        elif is_md:
            source_kind = "zenodo_md" if "zenodo" in text.lower() or "zenodo" in filename.lower() else "markdown"
            h1 = re.search(r"(?m)^#\s+(.+)$", text)
            title = h1.group(1).strip() if h1 else (filename or f"Markdown Source {sha_short}")
            summary = norm_text[:400]
        elif is_pdf:
            source_kind = "pdf"
            first_line = next((ln.strip() for ln in norm_text.splitlines() if ln.strip()), "")
            title = first_line[:120] if first_line else (filename or f"PDF Source {sha_short}")
            summary = norm_text[:400] or f"Ingested PDF artifact {filename or sha_short}."
        else:
            title = filename or f"External Source {sha_short}"
            summary = norm_text[:400] or f"Ingested artifact {sha_short}."

        defines_terms, holds_on = _extract_terms(text)

        # Infer external_uri scheme/identifier/uri when not explicitly supplied
        arxiv_match = re.search(r"arxiv[:_\s/]+(\d{4}\.\d{4,5})|(\d{4}[._]\d{5})", f"{filename} {text}", re.I)
        doi_match = re.search(r"\b(10\.\d{4,9}/[-._;()/:A-Za-z0-9]+)\b", text)
        zen_match = re.search(r"zenodo\.(\d+)", f"{filename} {text}", re.I)

        scheme = (scheme_hint or "").strip().lower()
        if not scheme or scheme == "local_file":
            if zen_match or "zenodo" in filename.lower():
                scheme = "zenodo"
            elif arxiv_match or "arxiv" in filename.lower() or is_tex:
                scheme = "arxiv"
            elif doi_match:
                scheme = "doi"
            else:
                scheme = "url"

        identifier = (identifier_hint or "").strip()
        if not identifier:
            if doi_match:
                identifier = doi_match.group(1)
            elif arxiv_match:
                raw_arx = (arxiv_match.group(1) or arxiv_match.group(2)).replace("_", ".")
                identifier = raw_arx
            elif zen_match:
                identifier = f"10.5281/zenodo.{zen_match.group(1)}"
            else:
                identifier = filename or f"ingest-{sha_short}"

        uri = (uri_hint or "").strip()
        if not uri:
            if scheme == "arxiv":
                uri = f"https://arxiv.org/abs/{identifier}"
            elif scheme == "zenodo" and zen_match:
                uri = f"https://zenodo.org/records/{zen_match.group(1)}"
            elif scheme == "doi":
                uri = f"https://doi.org/{identifier}"
            else:
                uri = f"https://omega-codex.local/ingest/{sha_short}"

        return ParsedSourceDecomposition(
            title=title,
            summary=summary or title,
            extracted_text=norm_text,
            embedding_text_sha256=emb_sha,
            source_kind=source_kind,
            defines_terms=defines_terms,
            holds_on=holds_on,
            theorems=tuple(theorems),
            rust_tests=tuple(rust_tests),
            detected_scheme=scheme,
            detected_identifier=identifier,
            detected_uri=uri,
            lean_module=lean_module,
            defect_notes=tuple(defect_notes),
            subject_hints=_extract_subject_hints(text),
        )


__all__ = ["DeterministicSourceParser"]
