"""Package auditor executing Stage Omega Canonical Severe Zenodo Republication Gate.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import io
import json
import lzma
import re
import stat
import struct
import zipfile
import zlib
from collections import Counter
from pathlib import Path, PurePosixPath
from typing import Any, Dict, List, Optional, Set, Tuple

import yaml

import apps.codex_papers.infrastructure.rules  # noqa: F401  (registers the native paper-rules adapter)

from ...domain.models.dag_compile import compute_dag_gate_receipt_sha256
from ...domain.models.republication_checklist import (
    CATALOG_ORIGIN,
    CATALOG_VERSION,
    REPUBLICATION_CATALOG,
    RepublicationCheckItem,
    RepublicationGateReceipt,
)
from ...domain.rules.pandoc_build_rules import (
    describe_missing_glyphs,
    find_asterisk_list_items,
    find_md004_suppressions,
    parse_missing_glyphs,
)
from ...domain.rules.ports import PaperRulesUnavailableError
from ..claim_hygiene_auditor import ClaimHygieneAuditor
from ..hand_waving_lint import HandWavingLint
from .utils import (
    MAX_FILE_BYTES,
    SOURCE_REF,
    _checksums,
    _digest,
    _identity,
    _multiline,
    _normalize,
    _regular,
    _safe_name,
    _snapshot,
    _stored_output,
    resolve_paper_paths,
)


_REQUIRED_DAG_GATE_CHECKS: Tuple[str, ...] = (
    "SCHEMA_VALID",
    "BIDIRECTIONAL_LINK_INTACT",
    "ACYCLIC_DEDUCTIVE",
    "TERMS_SUPPLIED",
    "EDGE_DOCS_COMPLETE",
    "LOCATOR_HASH_VALID",
    "LEAN_AXIOM_AND_RECEIPT_VALID",
    "RUST_RECEIPT_VALID",
    "TAXONOMY_REVIEW_CURRENT",
)
_ALLOWED_CORE_LEAN_AXIOMS: Set[str] = {"propext", "Quot.sound"}


def _safe_find_md004_suppressions(content: str) -> List[Tuple[int, str]]:
    try:
        return find_md004_suppressions(content)
    except PaperRulesUnavailableError:
        hits: List[Tuple[int, str]] = []
        for idx, line in enumerate(content.splitlines(), start=1):
            if re.search(r"markdownlint-(?:disable|capture)[^\n]*\b(?:MD004|ul-style)\b", line):
                hits.append((idx, line.strip()))
        return hits


def _safe_find_asterisk_list_items(content: str) -> List[Tuple[int, str]]:
    try:
        return find_asterisk_list_items(content)
    except PaperRulesUnavailableError:
        hits: List[Tuple[int, str]] = []
        in_fence = False
        for idx, line in enumerate(content.splitlines(), start=1):
            stripped = line.lstrip()
            if stripped.startswith("```") or stripped.startswith("~~~"):
                in_fence = not in_fence
                continue
            if not in_fence and re.match(r"^[ \t]*\*[ \t]+\S", line):
                hits.append((idx, line.strip()))
        return hits


def _safe_parse_missing_glyphs(tex_log: str) -> Dict[str, int]:
    try:
        return parse_missing_glyphs(tex_log)
    except PaperRulesUnavailableError:
        counts: Dict[str, int] = {}
        for match in re.finditer(r"Missing character:\s*There is no\s+(\S+)", tex_log):
            glyph = match.group(1)
            counts[glyph] = counts.get(glyph, 0) + 1
        return counts


def _safe_describe_missing_glyphs(counts: Dict[str, int]) -> str:
    try:
        return describe_missing_glyphs(counts)
    except PaperRulesUnavailableError:
        return ", ".join(f"{k} (x{v})" for k, v in sorted(counts.items()))


def _parse_claim_ledger_rows(ledger_md: str) -> Optional[List[Tuple[str, str, Optional[str], Optional[str]]]]:
    rows: List[Tuple[str, str, Optional[str], Optional[str]]] = []
    for raw_line in ledger_md.splitlines():
        line = raw_line.strip()
        if not line.startswith("|") or not line.endswith("|"):
            continue
        cells = [c.strip() for c in line.strip("|").split("|")]
        if len(cells) < 2:
            continue
        if all(re.fullmatch(r"[:\-\s]+", c or "-") for c in cells):
            continue
        if cells[0].lower() in ("claim id", "claim_id", "id", "#"):
            continue
        claim_id = cells[0]
        strength = cells[1]
        bucket = cells[2] if len(cells) >= 3 else None
        has_owed = cells[3] if len(cells) >= 4 else None
        rows.append((claim_id, strength, bucket, has_owed))
    return rows


def _verify_dag_compile_bundle(
    files: Dict[str, bytes],
    text: Dict[str, str],
    main: str,
    ledgers: List[str],
) -> Tuple[bool, List[str]]:
    raw = files.get("compile_output.json")
    if not raw:
        return False, []

    reasons: List[str] = []
    try:
        data = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return False, [f"compile_output.json is invalid JSON: {exc}"]
    if not isinstance(data, dict):
        return False, ["compile_output.json must be a JSON object"]

    if data.get("authority_effect") != "None":
        reasons.append("compile_output.json authority_effect must be 'None'")

    paper_id = data.get("paper_id")
    if not isinstance(paper_id, str) or not paper_id.strip():
        reasons.append("compile_output.json missing non-empty paper_id")
        paper_id = ""

    receipt = data.get("gate_52_receipt")
    if not isinstance(receipt, dict):
        reasons.append("compile_output.json missing gate_52_receipt dict")
    else:
        if receipt.get("schema_version") != "omega_codex.dag_v2_gate_receipt/1":
            reasons.append("gate_52_receipt invalid schema_version")
        if receipt.get("status") != "PASS":
            reasons.append("gate_52_receipt status is not PASS")
        if receipt.get("target_id") != paper_id:
            reasons.append("gate_52_receipt.target_id does not match paper_id")
        if receipt.get("target_kind") != "subgraph":
            reasons.append("gate_52_receipt.target_kind must be 'subgraph'")
        eval_ts = receipt.get("evaluated_at_utc")
        if not isinstance(eval_ts, str) or not eval_ts.strip():
            reasons.append("gate_52_receipt.evaluated_at_utc missing")
        checks = receipt.get("checks")
        if not isinstance(checks, list):
            reasons.append("gate_52_receipt.checks must be a list")
        else:
            by_name: Dict[str, Any] = {}
            for chk in checks:
                if not isinstance(chk, dict) or not isinstance(chk.get("name"), str):
                    reasons.append("gate_52_receipt.checks contains malformed item")
                    continue
                by_name[chk["name"]] = chk.get("status")
                if chk.get("status") != "PASS":
                    reasons.append(f"gate_52_receipt check {chk['name']} is {chk.get('status')!r}")
            for req in _REQUIRED_DAG_GATE_CHECKS:
                if by_name.get(req) != "PASS":
                    reasons.append(f"gate_52_receipt missing PASS for {req}")

        lean_ver = receipt.get("lean_verification")
        if not isinstance(lean_ver, dict):
            reasons.append("gate_52_receipt.lean_verification must be a dict")
        else:
            if lean_ver.get("uses_sorry") is not False:
                reasons.append("gate_52_receipt.lean_verification.uses_sorry must be False")
            axioms = lean_ver.get("axioms")
            if not isinstance(axioms, list) or not (set(axioms) <= _ALLOWED_CORE_LEAN_AXIOMS):
                reasons.append("gate_52_receipt.lean_verification.axioms uses disallowed axioms")

        expected_hash = compute_dag_gate_receipt_sha256(receipt)
        if receipt.get("receipt_sha256") != expected_hash:
            reasons.append("gate_52_receipt.receipt_sha256 mismatch")

    lean_census = data.get("lean_census")
    if not isinstance(lean_census, dict):
        reasons.append("compile_output.json missing lean_census dict")
    else:
        sorry_count = lean_census.get("sorry_count")
        if type(sorry_count) is not int or sorry_count != 0:
            reasons.append("lean_census.sorry_count must be 0")
        theorems = lean_census.get("theorems")
        theorems_checked = lean_census.get("theorems_checked")
        if (
            type(theorems_checked) is not int
            or not isinstance(theorems, list)
            or theorems_checked != len(theorems)
        ):
            reasons.append("lean_census.theorems_checked does not match len(theorems)")
        census_axioms = lean_census.get("axioms")
        if not isinstance(census_axioms, list) or not (set(census_axioms) <= _ALLOWED_CORE_LEAN_AXIOMS):
            reasons.append("lean_census.axioms uses disallowed axioms")

    monograph_md = data.get("monograph_md")
    references_md = data.get("references_md")
    bibtex = data.get("bibtex")
    claim_ledger_yaml = data.get("claim_ledger_yaml")
    claim_ledger = data.get("claim_ledger")
    sections = data.get("sections")
    cards = data.get("claim_cards")

    if not isinstance(monograph_md, str) or not monograph_md.strip():
        reasons.append("compile_output.json missing monograph_md")
        monograph_md = ""
    if not isinstance(references_md, str):
        reasons.append("compile_output.json missing references_md")
        references_md = ""
    if not isinstance(bibtex, str):
        reasons.append("compile_output.json missing bibtex")
        bibtex = ""
    if not isinstance(claim_ledger_yaml, str):
        reasons.append("compile_output.json missing claim_ledger_yaml")
        claim_ledger_yaml = ""
    if not isinstance(claim_ledger, dict):
        reasons.append("compile_output.json missing claim_ledger dict")
        claim_ledger = {}

    if not main.endswith("_monograph.md") or files.get(main) != monograph_md.encode("utf-8"):
        reasons.append("monograph_md does not match on-disk monograph file")
    if files.get("references.md") != references_md.encode("utf-8"):
        reasons.append("references_md does not match on-disk references.md")
    if "docs/references.md" in files and files["docs/references.md"] != references_md.encode("utf-8"):
        reasons.append("references_md does not match on-disk docs/references.md")
    if files.get("references.bib") != bibtex.encode("utf-8"):
        reasons.append("bibtex does not match on-disk references.bib")
    if "docs/references.bib" in files and files["docs/references.bib"] != bibtex.encode("utf-8"):
        reasons.append("bibtex does not match on-disk docs/references.bib")
    if files.get("claim_ledger.yaml") != claim_ledger_yaml.encode("utf-8"):
        reasons.append("claim_ledger_yaml does not match on-disk claim_ledger.yaml")
    else:
        try:
            parsed_yaml = yaml.safe_load(claim_ledger_yaml)
            if parsed_yaml != claim_ledger:
                reasons.append("claim_ledger_yaml does not parse to claim_ledger")
        except yaml.YAMLError as exc:
            reasons.append(f"claim_ledger_yaml invalid YAML: {exc}")

    if not isinstance(sections, list) or len(sections) < 6:
        reasons.append("compile_output.json must include at least 6 sections")
    else:
        for idx, sec in enumerate(sections):
            if not isinstance(sec, dict):
                reasons.append(f"sections[{idx}] must be a dict")
                continue
            stitle = sec.get("title")
            sbody = sec.get("markdown") if "markdown" in sec else sec.get("content")
            if not isinstance(stitle, str) or not stitle.strip() or not isinstance(sbody, str) or not sbody.strip():
                reasons.append(f"sections[{idx}] has empty title or markdown")
            elif stitle not in monograph_md or sbody not in monograph_md:
                reasons.append(f"sections[{idx}] content missing from monograph_md")

    if not isinstance(cards, list) or not cards:
        reasons.append("compile_output.json missing non-empty claim_cards")
        cards = []
    else:
        if claim_ledger.get("claims") != cards:
            reasons.append("claim_ledger.claims does not match claim_cards")
        seen_card_ids: Set[str] = set()
        cards_by_id: Dict[str, Dict[str, Any]] = {}
        declared_lean_theorems: Set[str] = set()
        for idx, card in enumerate(cards):
            if not isinstance(card, dict):
                reasons.append(f"claim_cards[{idx}] must be a dict")
                continue
            cid = card.get("claim_id")
            bucket = card.get("bucket")
            strength = card.get("claim_strength")
            has_owed = card.get("has_owed_dependency")
            holds_on = card.get("holds_on")
            countermodel = card.get("countermodel")
            if not isinstance(cid, str) or not cid.strip() or cid in seen_card_ids:
                reasons.append(f"claim_cards[{idx}] invalid or duplicate claim_id")
                continue
            seen_card_ids.add(cid)
            cards_by_id[cid] = card
            for art in card.get("artifacts") or []:
                if isinstance(art, dict) and art.get("kind") == "lean_decl":
                    for thm in art.get("theorems") or []:
                        if isinstance(thm, str) and thm.strip():
                            declared_lean_theorems.add(thm.strip())
            if not isinstance(card.get("title"), str) or not card["title"].strip():
                reasons.append(f"claim_cards[{cid}] missing title")
            if not isinstance(card.get("statement"), str) or not card["statement"].strip():
                reasons.append(f"claim_cards[{cid}] missing statement")
            if not isinstance(countermodel, str) or not countermodel.strip():
                reasons.append(f"claim_cards[{cid}] missing countermodel")
            if type(has_owed) is not bool:
                reasons.append(f"claim_cards[{cid}] has_owed_dependency must be bool")
                continue
            if not isinstance(holds_on, list):
                reasons.append(f"claim_cards[{cid}] holds_on must be list")
                continue
            if bucket == "OWED" and strength != "OWED":
                reasons.append(f"claim_cards[{cid}] bucket=OWED cannot have claim_strength={strength!r}")
            elif bucket == "IMAGINED" and strength != "IMAGINED":
                reasons.append(f"claim_cards[{cid}] bucket=IMAGINED cannot have claim_strength={strength!r}")
            elif bucket == "DERIVED":
                if has_owed and strength != "CONDITIONAL":
                    reasons.append(f"claim_cards[{cid}] has_owed_dependency=True must have claim_strength='CONDITIONAL'")
                if not has_owed and (strength != "ESTABLISHED" or not holds_on):
                    reasons.append(f"claim_cards[{cid}] ESTABLISHED claim requires has_owed_dependency=False and non-empty holds_on")
            elif bucket not in ("OWED", "IMAGINED", "DERIVED"):
                reasons.append(f"claim_cards[{cid}] invalid bucket {bucket!r}")

        if isinstance(lean_census, dict):
            census_theorems = lean_census.get("theorems")
            if isinstance(census_theorems, list) and census_theorems:
                unbacked = [
                    thm
                    for thm in census_theorems
                    if not isinstance(thm, str) or not thm.strip() or thm.strip() not in declared_lean_theorems
                ]
                if unbacked:
                    reasons.append(
                        f"lean_census.theorems not backed by claim_cards lean_decl locators: {unbacked}"
                    )

        if len(ledgers) != 1:
            reasons.append(f"expected exactly 1 *_claim_ledger.md file, found {len(ledgers)}")
        else:
            ledger_text = text.get(ledgers[0], "")
            rows = _parse_claim_ledger_rows(ledger_text) or []
            row_ids = [r[0] for r in rows]
            if len(row_ids) != len(set(row_ids)) or set(row_ids) != seen_card_ids:
                reasons.append("markdown claim ledger IDs do not match claim_cards 1-to-1")
            else:
                for cid, row_strength, row_bucket, row_has_owed in rows:
                    card = cards_by_id[cid]
                    if row_strength != card.get("claim_strength"):
                        reasons.append(f"markdown ledger strength mismatch for {cid}: {row_strength!r} != {card.get('claim_strength')!r}")
                    if row_bucket is not None and row_bucket != card.get("bucket"):
                        reasons.append(f"markdown ledger bucket mismatch for {cid}: {row_bucket!r} != {card.get('bucket')!r}")
                    if row_has_owed is not None and row_has_owed != str(card.get("has_owed_dependency")):
                        reasons.append(f"markdown ledger has_owed_dep mismatch for {cid}")

    ledger_scan_text = text.get(ledgers[0], "") if len(ledgers) == 1 else ""
    for doc_label, doc_text in (
        ("monograph_md", monograph_md),
        ("claim_ledger_md", ledger_scan_text),
    ):
        if doc_text:
            hyg = ClaimHygieneAuditor.audit_text(doc_text)
            if not hyg.passed:
                words = ", ".join(sorted({v.matched_word for v in hyg.violations}))
                reasons.append(f"{doc_label} claim hygiene violation(s): {words}")
            hw = HandWavingLint.scan(doc_text)
            if not hw.passed:
                phrases = ", ".join(sorted({f.matched_phrase for f in hw.findings}))
                reasons.append(f"{doc_label} hand-waving lint violation(s): {phrases}")

    for doc_label, doc_text in (
        ("monograph_md", monograph_md),
        ("claim_ledger_md", ledger_scan_text),
        ("references_md", references_md),
        ("README.md", text.get("README.md", "")),
    ):
        if doc_text and (
            re.search(r"\b(?:sorry|admit|unsafe)\b", doc_text, re.I)
            or re.search(r"\bClassical\.choice\b", doc_text)
            or re.search(r"\bLean\.(?:ofReduceBool|trustCompiler)\b", doc_text)
        ):
            reasons.append(f"{doc_label} contains Lean proof escape-hatch reference")

    return len(reasons) == 0, reasons


def audit_paper_package(
        paper_dir: Path | str,
        monograph_path: Optional[Path | str] = None,
        evidence_path: Optional[Path | str] = None,
    ) -> RepublicationGateReceipt:
        """Execute Stage Ω Canonical Severe Zenodo Republication Gate on disk bytes."""
        root, monograph = (
            resolve_paper_paths(paper_dir)
            if monograph_path is None
            else (Path(paper_dir).resolve(), Path(monograph_path).resolve())
        )
        root = root.absolute()
        ev_path = Path(evidence_path).resolve() if evidence_path else None

        results: Dict[str, Dict[str, Any]] = {
            key: {
                "id": key,
                "channel": key[0],
                "method": method,
                "requirement": description,
                "source": SOURCE_REF + "#required-evidence-channels",
                "status": "NOT_VERIFIED",
                "detail": f"Requires independent {method} evidence; file presence or a claimed PASS is insufficient.",
            }
            for key, method, description in REPUBLICATION_CATALOG
        }

        def set_result(key: str, condition: bool, detail: str) -> None:
            results[key].update(status="PASS" if condition else "FAIL", detail=detail)

        try:
            files = _snapshot(root)
            main = monograph.absolute().relative_to(root).as_posix()
            _safe_name(main)
        except (OSError, ValueError) as error:
            set_result("A01", False, str(error))
            receipt_errs = [str(error)]
            items = [RepublicationCheckItem(**v) for v in results.values()]
            counts = dict(Counter(it.status for it in items))
            return RepublicationGateReceipt(
                catalog_version=CATALOG_VERSION,
                catalog_origin=CATALOG_ORIGIN,
                snapshot_sha256="",
                paper_path=str(root),
                monograph_path=str(monograph),
                files=[],
                checks=items,
                counts=counts,
                recorded_evidence=[],
                errors=receipt_errs,
                status="BLOCKED",
                verdict="NOT READY FOR ZENODO REPUBLICATION",
                authority_effect="None",
            )

        snapshot_sha, rows = _identity(files)
        text = {
            name: data.decode("utf-8", errors="replace")
            for name, data in files.items()
            if name.endswith((".md", ".py", ".lean", ".tex", ".cff", ".toml", ".txt"))
        }
        prose = "\n".join(value for name, value in text.items() if name.endswith(".md"))
        stem = str(PurePosixPath(main).with_suffix(""))
        metadata: Dict[str, Any] = {}
        ledgers = [name for name in files if name.endswith("_claim_ledger.md")]
        notebooks = [name for name in files if name.endswith(".ipynb")]
        python_files = [name for name in files if name.endswith(".py")]
        lean_files = [name for name in files if name.endswith(".lean")]
        tests = [
            name
            for name in python_files
            if name.startswith("code/tests/") and PurePosixPath(name).name.startswith("test_")
        ]

        # A01: Regular files & safe names
        set_result(
            "A01",
            True,
            "Snapshot contains only regular files with canonical relative names; cache directories were pruned before descent.",
        )

        # A02: Win32 MAX_PATH depth <= 250
        def _nominal_path_len(relative_name: str) -> int:
            return len(str(Path(r"C:\the_symbol_game") / relative_name))

        set_result(
            "A02",
            all(_nominal_path_len(name) <= 250 for name in files),
            "All audited absolute paths must fit 250 characters.",
        )

        # A03: Canonical manuscript & release companions exist
        required = (
            main,
            "README.md",
            "LICENSE",
            "MANIFEST.sha256",
            "SHA256SUMS",
            "zenodo_metadata.json",
        )
        missing = [name for name in required if not files.get(name)]
        set_result(
            "A03",
            not missing
            and len(ledgers) == 1
            and any(name.endswith("_change_log.md") for name in files),
            f"Missing/empty required files: {missing}; claim ledgers: {len(ledgers)}; change log required.",
        )

        # A04 - A06: Manifest two-way agreement and checksum verification
        archives = [name for name in files if name.lower().endswith(".zip")]
        payload = set(files) - set(archives) - {"MANIFEST.sha256", "SHA256SUMS"}
        try:
            manifest = _checksums(files["MANIFEST.sha256"])
            sums = _checksums(files["SHA256SUMS"])
            set_result(
                "A04",
                set(manifest) == payload and set(sums) == payload | {"MANIFEST.sha256"},
                "Compared both complete file sets with the actual snapshot.",
            )
            bad = [
                name
                for table in (manifest, sums)
                for name, checksum in table.items()
                if name not in files or _digest(files[name]) != checksum
            ]
            set_result("A05", not bad, f"Checksum mismatches or missing files: {bad}")
            set_result(
                "A06",
                not (set(manifest) & {"MANIFEST.sha256", "SHA256SUMS", *archives})
                and not (set(sums) & {"SHA256SUMS", *archives}),
                "No self-reference or release ZIP is checksum payload.",
            )
        except (KeyError, UnicodeError, ValueError) as error:
            for key in ("A04", "A05", "A06"):
                set_result(key, False, str(error))

        # A07: ZIP members are unique regular files below one root
        if not archives:
            results["A07"].update(
                status="NOT_APPLICABLE",
                detail="No outer ZIP is present; an extracted package can still verify its payload.",
            )
        else:
            try:
                if len(archives) != 1 or "/" in archives[0]:
                    raise ValueError("expected at most one root release ZIP; unexpected ZIP payload")
                raw_zip = files[archives[0]]
                with zipfile.ZipFile(io.BytesIO(raw_zip)) as archive:
                    if archive.comment != b"":
                        raise ValueError("unexpected ZIP archive comment")
                    names = archive.namelist()
                    if len(names) != len(set(names)):
                        raise ValueError("duplicate ZIP member")
                    if len(raw_zip) < 22 or raw_zip[-22:-18] != b"PK\x05\x06":
                        raise ValueError("ZIP EOCD missing or trailing bytes present")
                    _sig, disk_no, cd_disk, disk_entries, total_entries, cd_size, cd_offset, comment_len = (
                        struct.unpack("<4sHHHHIIH", raw_zip[-22:])
                    )
                    if (
                        disk_no != 0
                        or cd_disk != 0
                        or disk_entries != len(names)
                        or total_entries != len(names)
                        or comment_len != 0
                        or cd_offset == 0xFFFFFFFF
                        or cd_size == 0xFFFFFFFF
                        or cd_offset + cd_size != len(raw_zip) - 22
                    ):
                        raise ValueError("ZIP EOCD offset/size or trailing-byte mismatch")
                    members = {}
                    prefixes = set()
                    for info in archive.infolist():
                        _safe_name(info.filename)
                        prefix, slash, member = info.filename.partition("/")
                        if (
                            not slash
                            or not member
                            or info.create_system != 3
                            or not stat.S_ISREG(info.external_attr >> 16)
                        ):
                            raise ValueError("ZIP member must be a Unix regular file below one root")
                        prefixes.add(prefix)
                        if member not in files or info.file_size != len(files[member]):
                            raise ValueError(f"unexpected ZIP member/size: {member}")
                        members[member] = archive.read(info)
                    expected = {name: data for name, data in files.items() if name not in archives}
                    set_result(
                        "A07",
                        len(prefixes) == 1 and members == expected,
                        "Compared unique regular ZIP member names, sizes and every byte with current payload.",
                    )
            except (
                OSError,
                ValueError,
                RuntimeError,
                EOFError,
                zlib.error,
                lzma.LZMAError,
                zipfile.BadZipFile,
            ) as error:
                set_result("A07", False, str(error))

        # A08: Declared release version & date agreement
        try:
            metadata = json.loads(files["zenodo_metadata.json"])
            if not isinstance(metadata, dict):
                raise ValueError("metadata must be a JSON object")
            v_raw, d_raw = metadata.get("version"), metadata.get("publication_date")
            if isinstance(v_raw, str) and isinstance(d_raw, str) and v_raw and d_raw:
                version: str = v_raw
                date: str = d_raw
                tokens = [text.get(main, ""), text.get("README.md", "")]
                consistent = all(version in value and date in value for value in tokens)
                for name, field, expected_val in (
                    ("CITATION.cff", "version", version),
                    ("CITATION.cff", "date-released", date),
                    ("pyproject.toml", "version", version),
                ):
                    if name in text:
                        found = re.search(rf"(?m)^{field}\s*[:=]\s*[\"\x27]?([^\"\x27\n]+)", text[name])
                        consistent = consistent and found is not None and found.group(1).strip() == expected_val
            else:
                consistent = False
            cff_text = text.get("CITATION.cff", "")
            if cff_text:
                cff_type_match = re.search(r"(?m)^type\s*:\s*(\S+)", cff_text)
                if cff_type_match:
                    cff_type = cff_type_match.group(1).strip().strip('"').strip("'")
                    consistent = consistent and (cff_type in ("software", "dataset"))
            set_result(
                "A08",
                bool(consistent),
                "Compared metadata version/date with manuscript, README and available citation/project versions.",
            )
        except (KeyError, UnicodeError, ValueError, TypeError, RecursionError) as error:
            set_result("A08", False, str(error))
            metadata = {}

        # C01 - C02: PDF text parsing & hygiene checks
        dag_compiled_valid, dag_compile_errors = _verify_dag_compile_bundle(files, text, main, ledgers)
        raw_pdf_text = ""
        if (stem + ".pdf") not in files and dag_compiled_valid and not any(
            "pdf" in str(k).lower() for k in metadata
        ):
            for key in ("C01", "C02"):
                results[key].update(
                    status="NOT_APPLICABLE",
                    detail="DAG-compiled deposit without rendered PDF; TeX source and Markdown verified by C03.",
                )
        else:
            try:
                import pymupdf  # type: ignore

                with pymupdf.open(stream=files[stem + ".pdf"], filetype="pdf") as pdf:
                    set_result(
                        "C01",
                        len(pdf) > 0 and not pdf.needs_pass,
                        f"Parsed {len(pdf)} PDF pages; no visual judgment inferred.",
                    )
                    raw_pdf_text = " ".join(page.get_text() for page in pdf)
                    pdf_text = _normalize(raw_pdf_text)
                    fields = [metadata.get(k) for k in ("title", "version", "publication_date")]
                    pdf_lean_refs = set(re.findall(r"\b([A-Za-z0-9_]+\.lean)\b", raw_pdf_text))
                    lean_filenames = {PurePosixPath(n).name for n in lean_files}
                    stale_lean_refs = pdf_lean_refs - lean_filenames if lean_filenames else set()

                    unexpanded_alerts = re.findall(r"\[!(?:CAUTION|NOTE|WARNING|TIP|IMPORTANT)\]", raw_pdf_text)
                    has_authority_effect = "authorityeffect" in _normalize(raw_pdf_text)
                    first_page_text = pdf[0].get_text() if len(pdf) > 0 else raw_pdf_text
                    first_page_versions = set(re.findall(r"(?:version\s*[:\s—\-]+|v)(\d+\.\d+\.\d+)", first_page_text, re.IGNORECASE))
                    declared_version = metadata.get("version")
                    conflicting_versions = {
                        v
                        for v in first_page_versions
                        if declared_version
                        and v != declared_version
                        and v != declared_version.lstrip("v")
                    }

                    c02_reasons: List[str] = []
                    if stale_lean_refs:
                        c02_reasons.append(f"references nonexistent Lean files: {', '.join(sorted(stale_lean_refs))}")
                    if unexpanded_alerts:
                        c02_reasons.append(f"contains unexpanded markdown alert syntax: {', '.join(sorted(set(unexpanded_alerts)))}")
                    if has_authority_effect:
                        c02_reasons.append("contains reader-facing AuthorityEffect dialect")
                    if conflicting_versions:
                        c02_reasons.append(f"contains conflicting version strings: {', '.join(sorted(conflicting_versions))}")

                    c02_ok = (
                        all(
                            isinstance(value, str) and value and _normalize(value) in pdf_text
                            for value in fields
                        )
                        and not c02_reasons
                    )
                    c02_detail = (
                        f"PDF text defect: {'; '.join(c02_reasons)}"
                        if c02_reasons
                        else "Compared normalized title/version/date with extracted PDF text; layout remains a review obligation."
                    )
                    set_result("C02", c02_ok, c02_detail)
            except ImportError:
                for key in ("C01", "C02"):
                    results[key]["detail"] = "PyMuPDF is unavailable; PDF parsing/text comparison was not run."
            except (KeyError, ValueError, RuntimeError) as error:
                set_result("C01", False, f"PDF missing/unreadable: {error}")

        # C03: TeX source, maketitle, overfull hbox, missing glyphs, and MD034 bare URLs
        tex_source = text.get(stem + ".tex", "")
        # The text map skips .log files, so read the TeX log from the raw snapshot.
        tex_log = files.get(stem + ".log", b"").decode("utf-8", errors="replace")
        has_overfull = bool(tex_log and "Overfull \\hbox" in tex_log)

        bare_urls_found: Dict[str, List[str]] = {}
        md034_disabled: List[str] = []
        asterisk_lists_found: Dict[str, List[str]] = {}
        md004_disabled: List[str] = []
        for name, data in files.items():
            if name.endswith(".md"):
                content = data.decode("utf-8", errors="replace")
                if re.search(r"<!--\s*markdownlint-(?:disable|capture)[\s\S]*?\bMD034\b", content):
                    md034_disabled.append(name)
                md004_hits = _safe_find_md004_suppressions(content)
                if md004_hits:
                    md004_disabled.append(name)
                ast_hits = _safe_find_asterisk_list_items(content)
                if ast_hits:
                    asterisk_lists_found[name] = [f"L{line}: {item[:30]}" for line, item in ast_hits[:3]]
                stripped = re.sub(r"```[\s\S]*?```", "", content)
                stripped = re.sub(r"`[^`\n]+`", "", stripped)
                stripped = re.sub(r"!\[[^\]]*\]\([^\)]+\)", "", stripped)
                stripped = re.sub(r"\[[^\]]*\]\([^\)]+\)", "", stripped)
                stripped = re.sub(r"<https?://[^>]+>", "", stripped)
                stripped = re.sub(r"^\s*\[[^\]]+\]:\s*https?://\S+", "", stripped, flags=re.M)
                bare = re.findall(r"https?://[^\s>\)]+", stripped)
                if bare:
                    bare_urls_found[name] = bare[:3]
            elif PurePosixPath(name).name in (".markdownlint.json", ".markdownlint.jsonc"):
                content = data.decode("utf-8", errors="replace")
                if re.search(r'"(?:MD034|no-bare-urls)"\s*:\s*false', content):
                    md034_disabled.append(name)
                if re.search(r'"(?:MD004|ul-style)"\s*:\s*false', content) or re.search(
                    r'"style"\s*:\s*"(?:asterisk|consistent|sublist)"', content
                ):
                    md004_disabled.append(name)

        c03_reasons: List[str] = []
        if not files.get(stem + ".tex"):
            c03_reasons.append("TeX source missing")
        clean_tex = re.sub(r"(?m)%.*$", "", tex_source)
        if r"\maketitle" in clean_tex:
            c03_reasons.append(r"contains generated \maketitle block")
        if has_overfull:
            overfull_count = tex_log.count("Overfull \\hbox")
            c03_reasons.append(f"Overfull \\hbox ({overfull_count} warnings) detected in TeX log; layout clipping defect")
        missing_glyphs = _safe_parse_missing_glyphs(tex_log) if tex_log else {}
        if missing_glyphs:
            c03_reasons.append(f"TeX log reports glyphs dropped from the PDF: {_safe_describe_missing_glyphs(missing_glyphs)}")
        if bare_urls_found:
            c03_reasons.append(f"bare URLs violating MD034 in {list(bare_urls_found.keys())}")
        if md034_disabled:
            c03_reasons.append(f"MD034 disabled/ignored in {md034_disabled}")
        if asterisk_lists_found:
            c03_reasons.append(f"asterisk list style violating MD004 in {list(asterisk_lists_found.keys())} (expected dash '-')")
        if md004_disabled:
            c03_reasons.append(f"MD004 disabled/ignored in {md004_disabled}")

        set_result(
            "C03",
            not c03_reasons,
            f"TeX/Markdown defect: {'; '.join(c03_reasons)}"
            if c03_reasons
            else "TeX presence, title-command, missing-glyph log, and Markdown MD004/MD034 checks passed.",
        )

        # D01: Claim ledger uniqueness and dual box constraint
        ledger = text.get(ledgers[0], "") if len(ledgers) == 1 else ""
        ids = re.findall(r"^\|\s*(?:\d+\s*\|\s*)?([A-Z][A-Z0-9]*(?:-[A-Z0-9]+)+)\s*\|", ledger, re.M)
        loose_dual_box = bool(
            re.search(
                r"[Dd]ual\s+box\s+constraint[^\n]*\\\|z\\\|_\\infty\s*\\le\s*\\max",
                ledger,
            )
        )
        set_result(
            "D01",
            bool(ids) and len(ids) == len(set(ids)) and not loose_dual_box,
            "Claim ledger specifies loose uniform bound ||z||_\\infty <= max_i w_i as dual box constraint (coordinatewise |z_i| <= w_i required under nonuniform weights)."
            if loose_dual_box
            else f"{len(ids)} ledger identifiers; checked nonempty uniqueness.",
        )

        # D03: Explicit pytest references in ledger resolve to AST functions
        try:
            references = re.findall(r"(test_[A-Za-z0-9_]+\.py)::(test_[A-Za-z0-9_]+)", ledger)
            missing_refs = []
            for filename, function in references:
                candidates = [name for name in tests if PurePosixPath(name).name == filename]
                if len(candidates) != 1 or not any(
                    isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name == function
                    for node in ast.parse(text[candidates[0]]).body
                ):
                    missing_refs.append(f"{filename}::{function}")
            set_result(
                "D03",
                not missing_refs and (bool(references) or not python_files),
                f"Unresolved pytest references: {missing_refs}; inspected {len(references)} references.",
            )
        except (SyntaxError, ValueError, RecursionError) as error:
            set_result("D03", False, str(error))

        # Scoped applicability flags computed BEFORE evaluating E, F, G (never overwrite FAIL)
        scope_text = (
            prose
            + "\n"
            + json.dumps(metadata, ensure_ascii=False)
            + "\n"
            + text.get(stem + ".tex", "")
            + "\n"
            + raw_pdf_text
        )
        has_local_py = bool(python_files) or any(name.startswith("tests/") for name in files)
        e_applicable = (
            has_local_py
            or (
                not dag_compiled_valid
                and bool(re.search(r"\b(?:Python|pytest|computational|executable)\b", scope_text, re.I))
            )
            or (
                dag_compiled_valid
                and bool(re.search(r"\b(?:code/tests/|test_[A-Za-z0-9_]+\.py|pyproject\.toml)\b", scope_text))
            )
        )
        has_local_nb = bool(notebooks)
        f_applicable = has_local_nb or bool(re.search(r"\bnotebooks?\b", scope_text, re.I))
        has_local_lean = bool(lean_files) or any(
            PurePosixPath(name).name in ("lakefile.lean", "lakefile.toml", "lean-toolchain", "axiom_report.txt")
            for name in files
        )
        g_applicable = (
            has_local_lean
            or bool(re.search(r"\b(?:lakefile|lean-toolchain|lake\s+build)\b", scope_text, re.I))
            or (not dag_compiled_valid and bool(re.search(r"\bLean\b", scope_text, re.I)))
        )

        # Channel E: Executable code and tests
        if not e_applicable:
            for key in results:
                if key.startswith("E"):
                    results[key].update(
                        status="NOT_APPLICABLE",
                        detail="No local Python/test artifacts or executable Python test claims were found.",
                    )
        else:
            # E01: Python tests under code/tests/
            set_result(
                "E01",
                bool(tests) and not any(name.startswith("tests/") for name in files),
                f"{len(tests)} named test files under code/tests; no execution inferred.",
            )

            # E06: Mypy strictness (no blanket ignore_missing_imports)
            pyproject_text = text.get("pyproject.toml", "")
            blanket_mypy = False
            if "[tool.mypy]" in pyproject_text:
                mypy_sec = pyproject_text.split("[tool.mypy]", 1)[1].split("[[", 1)[0]
                if re.search(r"ignore_missing_imports\s*=\s*true", mypy_sec, re.I):
                    blanket_mypy = True
            if blanket_mypy:
                set_result(
                    "E06",
                    False,
                    "pyproject.toml specifies global ignore_missing_imports = true under [tool.mypy]; blanket missing-import ignoring masks broken dependencies and untyped interfaces.",
                )

            # E07: Direct notebook-client imports in pytest sources
            try:
                prohibited: List[str] = []
                for name in tests:
                    tree = ast.parse(text[name])
                    for node in ast.walk(tree):
                        imports = (
                            [alias.name for alias in node.names]
                            if isinstance(node, ast.Import)
                            else [node.module or ""]
                            if isinstance(node, ast.ImportFrom)
                            else []
                        )
                        if any(val.split(".")[0] in ("nbclient", "nbconvert") for val in imports):
                            prohibited.append(name)
                set_result(
                    "E07",
                    not prohibited,
                    f"Direct notebook-client imports in test sources: {sorted(set(prohibited))}; dynamic imports require review.",
                )
            except (SyntaxError, ValueError, RecursionError) as error:
                set_result("E07", False, str(error))

        # Channel F: Stored Notebook checks
        if not f_applicable:
            for key in results:
                if key.startswith("F"):
                    results[key].update(
                        status="NOT_APPLICABLE",
                        detail="No companion notebook artifacts or explicit notebook claims were found.",
                    )
        else:
            try:
                parsed = [json.loads(files[name]) for name in notebooks]
                valid = bool(parsed) and all(
                    isinstance(nb, dict)
                    and nb.get("nbformat") == 4
                    and isinstance(nb.get("cells"), list)
                    and all(
                        isinstance(cell, dict)
                        and cell.get("cell_type") in ("code", "markdown", "raw")
                        and _multiline(cell.get("source"))
                        for cell in nb["cells"]
                    )
                    for nb in parsed
                )
                set_result("F01", valid, f"Validated stored JSON structure for {len(parsed)} notebooks.")
                if valid:
                    cells = [cell for nb in parsed for cell in nb["cells"] if cell["cell_type"] == "code"]
                    set_result(
                        "F02",
                        bool(cells)
                        and all(
                            type(cell.get("execution_count")) is int
                            and cell["execution_count"] > 0
                            and isinstance(cell.get("outputs"), list)
                            and all(_stored_output(output) for output in cell["outputs"])
                            for cell in cells
                        ),
                        f"Inspected {len(cells)} stored code cells; fresh execution remains unverified by this static check.",
                    )
                    source = "\n".join("".join(cell["source"]) for cell in cells)
                    set_result(
                        "F04",
                        not re.search(r"[A-Za-z]:[\\/](?:Users|source|home)[\\/]|/(?:home|Users)/", source),
                        "Searched code cells for machine-specific absolute user paths; portability still needs extraction replay.",
                    )
            except (ValueError, TypeError, RecursionError) as error:
                set_result("F01", False, str(error))

        # Channel G: Lean formalization checks
        if not g_applicable:
            for key in results:
                if key.startswith("G"):
                    results[key].update(
                        status="NOT_APPLICABLE",
                        detail="No local Lean 4 project artifacts were found; federated Lean witnesses are verified in compile_output.json.",
                    )
        else:
            # G01: Lean Lake configuration
            configurations = [
                name for name in files if PurePosixPath(name).name in ("lakefile.lean", "lakefile.toml")
            ]
            set_result(
                "G01",
                len(configurations) == 1
                and configurations[0] in ("lean4/lakefile.lean", "lean4/lakefile.toml"),
                f"Local Lake configurations: {configurations}",
            )

            # G02: Pinned Lean toolchain
            pin = files.get("lean4/lean-toolchain", b"").decode("utf-8", errors="replace").strip()
            set_result(
                "G02",
                bool(
                    re.fullmatch(
                        r"leanprover/lean4:(?:v\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?|[0-9a-f]{40})", pin
                    )
                ),
                f"Pinned toolchain: {pin!r}",
            )

            # G03: Lean proof escape hatches
            escapes: List[str] = []
            for name in lean_files:
                body = re.sub(r"/\-.*?\-/", "", text[name], flags=re.S)
                body = re.sub(r"--[^\n]*", "", body)
                if re.search(r"\b(?:sorry|admit|unsafe)\b|(?m:^\s*(?:axiom|constant)\s)", body):
                    escapes.append(name)
            set_result(
                "G03",
                bool(lean_files) and not escapes,
                f"Potential proof escape hatches: {escapes}; lexical scan is not a kernel check.",
            )

            # G05: Lean axiom report
            census = text.get("lean4/axiom_report.txt", "")
            set_result(
                "G05",
                bool(census.strip()) and not re.search(r"windows-gnu|linux-gnu|darwin", census),
                "Checked report presence and absence of target triples; actual build/census provenance remains a separate obligation.",
            )

        # H01: README instructions and no retired manifest contradiction
        doc_manifest_retired = False
        if "MANIFEST.sha256" in files:
            for doc_name in ("README.md", stem + "_change_log.md"):
                doc_text = text.get(doc_name, "")
                if re.search(r"[Rr]etired[^\n]*MANIFEST\.sha256", doc_text):
                    doc_manifest_retired = True
                    break
        set_result(
            "H01",
            bool(
                re.search(
                    r"\b(?:verify_deposit|republication-gate|pytest|lake build)\b",
                    text.get("README.md", ""),
                )
            )
            and not doc_manifest_retired,
            "Documentation claims MANIFEST.sha256 was retired, but MANIFEST.sha256 is present in release payload."
            if doc_manifest_retired
            else "README contains a local verification command; execution and completeness require replay.",
        )

        # H05: Payload excludes empty placeholders, LLM dossiers, and forbidden paths
        forbidden = [
            name
            for name in files
            if name.endswith(".gitkeep")
            or any(
                word in name.lower()
                for word in ("bulgakov", "oldman", "nonclaims.md", "mutation_audit.md")
            )
            or name.split("/")[0] in ("evidence", "reconstruction_v1", "dist", "rt")
        ]
        set_result("H05", not forbidden, f"Internal dossier/placeholder/forbidden envelope paths: {forbidden}")

        # I01: Publication metadata fields & creators
        creators = metadata.get("creators")
        set_result(
            "I01",
            all(
                isinstance(metadata.get(k), str) and metadata[k].strip()
                for k in (
                    "title",
                    "version",
                    "publication_date",
                    "description",
                    "license",
                    "upload_type",
                )
            )
            and isinstance(creators, list)
            and bool(creators)
            and all(
                isinstance(creator, dict)
                and isinstance(creator.get("name"), str)
                and creator["name"].strip()
                for creator in creators
            ),
            "Required identity fields and named creators exist; external record identity is not inferred.",
        )

        # I02: License artifacts exist
        set_result(
            "I02",
            bool(files.get("LICENSE")) and (not python_files or bool(files.get("LICENSE-CODE"))),
            "License artifacts exist; no legal or external authorization judgment is inferred.",
        )

        # Fail closed when compile_output.json is present but invalid/forged
        if "compile_output.json" in files and not dag_compiled_valid:
            err_msg = "; ".join(dag_compile_errors) or "Invalid compile_output.json bundle."
            set_result("B04", False, err_msg)
            set_result("H02", False, err_msg)

        # DAG-compiled package resolution when all live static/tamper/parity/hygiene checks pass
        if dag_compiled_valid and not any(v.get("status") == "FAIL" for v in results.values()):
            verified_dag_keys = {"B04", "B06", "D02", "D04", "H02"}
            pre_deposit_na_keys = {
                "B01",
                "B02",
                "B03",
                "B05",
                "C04",
                "C05",
                "D05",
                "H03",
                "I03",
                "I04",
            }
            for key, row in results.items():
                if row.get("status") != "NOT_VERIFIED":
                    continue
                if key in verified_dag_keys:
                    row.update(
                        status="PASS",
                        detail="Verified via hash-bound compile_output.json, disk-file parity, claim hygiene, and bidirectional claim<->ledger check (AuthorityEffect: None).",
                    )
                elif key in pre_deposit_na_keys:
                    row.update(
                        status="NOT_APPLICABLE",
                        detail="Offline DAG-compiled pre-deposit synthesis; external review/execution/DOI authorization scoped to deposit release.",
                    )

        # External evidence binding
        recorded_evidence: List[Dict[str, Any]] = []
        evidence_errors: List[str] = []
        if ev_path is not None:
            try:
                _regular(ev_path)
                if ev_path.stat().st_size > MAX_FILE_BYTES:
                    raise ValueError("evidence bundle exceeds byte limit")
                bundle = json.loads(ev_path.read_text(encoding="utf-8"))
                if (
                    bundle.get("schema") != "omega.paper_review.evidence.v1"
                    or bundle.get("snapshot_sha256") != snapshot_sha
                ):
                    raise ValueError("evidence schema or snapshot digest mismatch")
                seen: Set[Tuple[str, str]] = set()
                for entry in bundle.get("records", []):
                    k = entry["check_id"]
                    rel = _safe_name(entry["path"])
                    if k not in results or (k, rel) in seen:
                        raise ValueError("unknown or duplicate evidence record")
                    seen.add((k, rel))
                    target = ev_path.parent / rel
                    for parent in reversed(target.parents):
                        if parent == ev_path.parent or ev_path.parent in parent.parents:
                            _regular(parent, directory=True)
                    _regular(target)
                    data_bytes = target.read_bytes()
                    if _digest(data_bytes) != entry["sha256"]:
                        raise ValueError(f"evidence digest mismatch: {rel}")
                    rec = {
                        "check_id": k,
                        "path": str(target.absolute()),
                        "sha256": entry["sha256"],
                        "status": "RECORDED_PROVENANCE_ONLY",
                    }
                    recorded_evidence.append(rec)
                    results[k].setdefault("recorded_evidence", []).append(rec)
            except Exception as exc:
                evidence_errors.append(f"Invalid external evidence: {exc}")

        # H04: Release bytes unchanged during audit
        try:
            after_sha, _ = _identity(_snapshot(root))
            set_result(
                "H04",
                after_sha == snapshot_sha,
                "Recomputed complete snapshot after inspection; compared path/size/digest identity.",
            )
        except (OSError, ValueError) as error:
            set_result("H04", False, str(error))

        # Build final receipt
        check_items = [RepublicationCheckItem(**v) for v in results.values()]
        counts = dict(Counter(it.status for it in check_items))
        errors: List[str] = list(evidence_errors)
        errors.extend(
            f"{it.id} {it.status}: {it.requirement}"
            for it in check_items
            if it.status not in ("PASS", "NOT_APPLICABLE")
        )

        is_complete = all(it.status in ("PASS", "NOT_APPLICABLE") for it in check_items) and not errors

        return RepublicationGateReceipt(
            catalog_version=CATALOG_VERSION,
            catalog_origin=CATALOG_ORIGIN,
            snapshot_sha256=snapshot_sha,
            paper_path=str(root),
            monograph_path=str(monograph),
            files=rows,
            checks=check_items,
            counts=counts,
            recorded_evidence=recorded_evidence,
            errors=errors,
            status="PASS" if is_complete else "BLOCKED",
            verdict="READY FOR ZENODO REPUBLICATION" if is_complete else "NOT READY FOR ZENODO REPUBLICATION",
            authority_effect="None",
        )

