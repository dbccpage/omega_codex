"""Negative release-gate cases: unknown evidence never becomes publication PASS."""

import hashlib
import json
import lzma
import stat
import zipfile
import zlib
from pathlib import Path

import pytest

from anomalon.omega_engine.research_papers.use_cases.paper_review import checklist, cli


def sha(data):
    return hashlib.sha256(data).hexdigest()


def seal(root):
    files = checklist.snapshot(root)
    names = [
        name
        for name in files
        if name not in ("MANIFEST.sha256", "SHA256SUMS") and not name.endswith(".zip")
    ]
    manifest = "".join(f"{sha(files[name])}  {name}\n" for name in names)
    (root / "MANIFEST.sha256").write_text(manifest, encoding="utf-8", newline="\n")
    files = checklist.snapshot(root)
    sums = "".join(f"{sha(files[name])}  {name}\n" for name in sorted(names + ["MANIFEST.sha256"]))
    (root / "SHA256SUMS").write_text(sums, encoding="utf-8", newline="\n")


@pytest.fixture
def paper(tmp_path):
    root = tmp_path / "paper"
    root.mkdir()
    files = {
        "paper.md": "# Paper\nVersion 1.0.0 Date 2026-09-27\nClaim AA-01.",
        "README.md": "Paper 1.0.0 2026-09-27\npython verify_deposit.py",
        "paper.tex": "\\begin{center}Paper\\end{center}",
        "paper_claim_ledger.md": "| AA-01 | Definition | Example | Text |\n",
        "paper_change_log.md": "1.0.0 2026-09-27",
        "LICENSE": "CC BY 4.0",
        "zenodo_metadata.json": json.dumps(
            {
                "title": "Paper",
                "version": "1.0.0",
                "publication_date": "2026-09-27",
                "creators": [{"name": "Example Author"}],
                "description": "A scoped monograph.",
                "license": "cc-by-4.0",
                "upload_type": "publication",
            }
        ),
    }
    for name, value in files.items():
        (root / name).write_text(value, encoding="utf-8", newline="\n")
    seal(root)
    return root


def rows(receipt):
    return {item["id"]: item for item in receipt["checks"]}


def test_catalog_is_explicit_unique_and_sourced():
    assert len(checklist.CATALOG) == len({item[0] for item in checklist.CATALOG}) == 52
    assert {item[0][0] for item in checklist.CATALOG} == set("ABCDEFGHI")


def test_clean_preflight_cannot_hide_missing_pdf_or_semantic_review(paper, monkeypatch):
    monkeypatch.setattr(cli, "run_stage_0", lambda *a: cli.StageResult(0, "preflight", "PASS"))
    receipt = cli.run_republication_gate(paper, paper / "paper.md")
    checks = rows(receipt.details)
    assert receipt.status == "BLOCKED"
    assert checks["A04"]["status"] == checks["A05"]["status"] == "PASS"
    assert checks["C01"]["status"] in ("FAIL", "NOT_VERIFIED")
    assert checks["B02"]["status"] == checks["I04"]["status"] == "NOT_VERIFIED"
    assert len(checks) == 52


def test_claim_ledger_status_column_and_bold_ids_are_allowed(paper):
    ledger = paper / "paper_claim_ledger.md"
    ledger.write_text("| ID | Claim | Status |\n| --- | --- | --- |\n| **AA-01** | Scoped definition | DEFINITION |\n", encoding="utf-8")
    seal(paper)
    receipt = checklist.audit(paper, paper / "paper.md")
    assert rows(receipt)["D01"]["status"] == "PASS"


def scoped_paper(paper):
    (paper / "paper_claim_ledger.md").unlink()
    path = paper / "paper.md"
    path.write_text(path.read_text(encoding="utf-8") +
                    "\n\n## Mechanism inventory\n\n"
                    "| Mechanism | Mathematical evidence | Executable scope |\n"
                    "| --- | --- | --- |\n"
                    "| Separation | Lean theorem | Finite replay |\n", encoding="utf-8")
    seal(paper)


def test_scoped_inventory_replaces_retired_ledger_without_promoting_review(paper):
    scoped_paper(paper)
    checked = rows(checklist.audit(paper, paper / "paper.md"))
    assert checked["A03"]["status"] == "PASS"
    assert checked["D01"]["status"] == checked["D03"]["status"] == "NOT_APPLICABLE"
    for key in ("B02", "D02", "D04", "E02", "I04"):
        assert checked[key]["status"] == "NOT_VERIFIED"


def test_empty_scoped_inventory_cannot_replace_ledger(paper):
    scoped_paper(paper)
    path = paper / "paper.md"
    path.write_text(path.read_text().replace("| Separation | Lean theorem | Finite replay |\n", ""))
    seal(paper)
    checked = rows(checklist.audit(paper, path))
    assert checked["A03"]["status"] == checked["D01"]["status"] == "FAIL"


def test_scoped_paper_dangling_pytest_reference_is_still_refused(paper):
    scoped_paper(paper)
    path = paper / "paper.md"
    path.write_text(path.read_text() + "\nSee test_missing.py::test_missing.\n")
    seal(paper)
    assert rows(checklist.audit(paper, path))["D03"]["status"] == "FAIL"


def test_claim_id_cross_reference_is_not_a_duplicate_claim(paper):
    ledger = paper / "paper_claim_ledger.md"
    ledger.write_text(
        "| Claim ID | Claim |\n| --- | --- |\n| **AA-01** | Scoped definition |\n\n"
        "| Aspect | Comparison |\n| --- | --- |\n| AA-01 | Statement mapping |\n",
        encoding="utf-8",
    )
    seal(paper)
    receipt = checklist.audit(paper, paper / "paper.md")
    assert rows(receipt)["D01"]["status"] == "PASS"


def test_linked_claim_id_is_counted(paper):
    ledger = paper / "paper_claim_ledger.md"
    ledger.write_text(
        "| ID | Status |\n| --- | --- |\n| [AA-01](paper.md) | PROVED_PROSE |\n",
        encoding="utf-8",
    )
    seal(paper)
    receipt = checklist.audit(paper, paper / "paper.md")
    assert rows(receipt)["D01"]["status"] == "PASS"


@pytest.mark.parametrize(
    "change", ["edit", "extra", "missing", "duplicate", "traversal", "self_reference"]
)
def test_manifest_attacks_block_after_preflight(paper, change):
    if change == "edit":
        (paper / "paper.md").write_text("changed", encoding="utf-8")
    elif change == "extra":
        (paper / "extra.txt").write_text("not declared", encoding="utf-8")
    elif change == "missing":
        (paper / "LICENSE").unlink()
    else:
        path = paper / "MANIFEST.sha256"
        body = path.read_text(encoding="utf-8")
        if change == "duplicate":
            body += body.splitlines()[0] + "\n"
        elif change == "traversal":
            body = "0" * 64 + "  ../escape\n"
        else:
            body += "0" * 64 + "  MANIFEST.sha256\n"
        path.write_text(body, encoding="utf-8")
    receipt = checklist.audit(paper, paper / "paper.md")
    assert receipt["status"] == "BLOCKED"
    assert any(rows(receipt)[key]["status"] == "FAIL" for key in ("A04", "A05", "A06"))


def make_zip(root, mode=stat.S_IFREG, duplicate=False):
    target = root / "release.zip"
    with zipfile.ZipFile(target, "w") as archive:
        for name, data in checklist.snapshot(root).items():
            if name.endswith(".zip"):
                continue
            info = zipfile.ZipInfo("release/" + name)
            info.create_system = 3
            info.external_attr = (mode | 0o644) << 16
            archive.writestr(info, data)
        if duplicate:
            with pytest.warns(UserWarning):
                archive.writestr("release/LICENSE", b"CC BY 4.0")
    return target


def test_archive_member_bytes_are_checked(paper):
    make_zip(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["A07"]["status"] == "PASS"
    (paper / "LICENSE").write_text("changed", encoding="utf-8")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["A07"]["status"] == "FAIL"


@pytest.mark.parametrize("mode", [stat.S_IFIFO, stat.S_IFCHR, stat.S_IFLNK, stat.S_IFSOCK])
def test_nonregular_archive_modes_are_refused(paper, mode):
    make_zip(paper, mode=mode)
    assert rows(checklist.audit(paper, paper / "paper.md"))["A07"]["status"] == "FAIL"


def test_duplicate_zip_members_are_refused(paper):
    make_zip(paper, duplicate=True)
    assert rows(checklist.audit(paper, paper / "paper.md"))["A07"]["status"] == "FAIL"


def test_ambiguous_monograph_is_not_selected_arbitrarily(paper):
    (paper / "appendix.md").write_text("different manuscript", encoding="utf-8")
    with pytest.raises(ValueError, match="Ambiguous"):
        cli.resolve_paper_paths(str(paper))
    assert cli.resolve_paper_paths(str(paper / "paper.md")) == (paper, paper / "paper.md")


@pytest.mark.parametrize(
    "attack", ["claims_pass", "wrong_snapshot", "changed_evidence", "escape", "unknown_id"]
)
def test_external_pass_claims_cannot_promote_a_gate(paper, tmp_path, attack):
    snapshot_sha, _ = checklist.identity(checklist.snapshot(paper))
    proof = tmp_path / "evidence.json"
    proof.write_text('{"status":"PASS","all_52_passed":true}', encoding="utf-8")
    record = {
        "check_id": "B02",
        "path": proof.name,
        "sha256": sha(proof.read_bytes()),
        "status": "PASS",
    }
    if attack == "escape":
        record["path"] = "../escape"
    if attack == "unknown_id":
        record["check_id"] = "UNKNOWN"
    if attack == "changed_evidence":
        record["sha256"] = "0" * 64
    bundle = tmp_path / "bundle.json"
    bundle.write_text(
        json.dumps(
            {
                "schema": "omega.paper_review.evidence.v1",
                "snapshot_sha256": "0" * 64 if attack == "wrong_snapshot" else snapshot_sha,
                "records": [record],
            }
        ),
        encoding="utf-8",
    )
    receipt = checklist.audit(paper, paper / "paper.md", bundle)
    assert receipt["status"] == "BLOCKED"
    assert rows(receipt)["B02"]["status"] == "NOT_VERIFIED"
    assert receipt["authority_effect"] == "None"
    if attack == "claims_pass":
        assert receipt["recorded_evidence"][0]["status"] == "RECORDED_PROVENANCE_ONLY"
    else:
        assert receipt["errors"]


def test_missing_claimed_lean_cannot_be_waived(paper):
    with (paper / "paper.md").open("a", encoding="utf-8") as stream:
        stream.write("\nLean proves the claim.\n")
    seal(paper)
    checks = rows(checklist.audit(paper, paper / "paper.md"))
    assert checks["G01"]["status"] == "FAIL"
    assert checks["G04"]["status"] == "NOT_VERIFIED"


def test_mutation_during_check_is_detected(paper, monkeypatch):
    real = checklist.snapshot
    calls = 0

    def changing(root):
        nonlocal calls
        calls += 1
        if calls == 2:
            (root / "LICENSE").write_text("concurrent mutation", encoding="utf-8")
        return real(root)

    monkeypatch.setattr(checklist, "snapshot", changing)
    assert rows(checklist.audit(paper, paper / "paper.md"))["H04"]["status"] == "FAIL"


def test_cache_pruning_happens_before_descent(paper, monkeypatch):
    cache = paper / ".lake"
    cache.mkdir()
    (cache / "ignored").write_text("cache", encoding="utf-8")
    seen = []
    real = checklist.os.walk

    def walking(*a, **kw):
        for row in real(*a, **kw):
            seen.append(Path(row[0]).name)
            yield row

    monkeypatch.setattr(checklist.os, "walk", walking)
    checklist.snapshot(paper)
    assert ".lake" not in seen


def test_cli_honors_output_and_preserves_nonzero_status(paper, tmp_path, monkeypatch, capsys):
    target = tmp_path / "receipt.json"
    monkeypatch.setattr(
        "sys.argv",
        ["paper-review", "republication-gate", "--paper-path", str(paper), "--output", str(target)],
    )
    assert cli.main() == 1
    data = json.loads(target.read_text(encoding="utf-8"))
    assert len(data["details"]["checks"]) == 52 and data["status"] == "BLOCKED"
    assert json.loads(capsys.readouterr().out) == data


def test_cli_cannot_write_receipt_into_audited_payload(paper, monkeypatch):
    monkeypatch.setattr(
        "sys.argv",
        [
            "paper-review",
            "republication-gate",
            "--paper-path",
            str(paper),
            "--output",
            str(paper / "receipt.json"),
        ],
    )
    with pytest.raises(SystemExit) as error:
        cli.main()
    assert error.value.code == 2
    assert not (paper / "receipt.json").exists()


@pytest.mark.parametrize("error_type", [zlib.error, EOFError, lzma.LZMAError])
def test_corrupt_compression_preserves_all_results(paper, monkeypatch, error_type):
    make_zip(paper)

    def corrupt(*args, **kwargs):
        raise error_type("invalid compressed data")

    monkeypatch.setattr(zipfile.ZipFile, "read", corrupt)
    receipt = checklist.audit(paper, paper / "paper.md")
    assert len(receipt["checks"]) == 52
    assert rows(receipt)["A07"]["status"] == "FAIL"


@pytest.mark.parametrize(
    "target,check_id",
    [("zenodo_metadata.json", "A08"), ("example.ipynb", "F01"), ("evidence.json", None)],
)
def test_deep_json_cannot_discard_a_receipt(paper, tmp_path, target, check_id):
    path = (tmp_path if check_id is None else paper) / target
    path.write_text("[" * 2000 + "0" + "]" * 2000, encoding="utf-8")
    seal(paper)
    receipt = checklist.audit(paper, paper / "paper.md", path if check_id is None else None)
    assert len(receipt["checks"]) == 52 and receipt["status"] == "BLOCKED"
    if check_id:
        assert rows(receipt)[check_id]["status"] == "FAIL"
    else:
        assert receipt["errors"]


@pytest.mark.parametrize("channel,claim", [("E", "Python"), ("F", "notebooks"), ("G", "Lean")])
def test_metadata_claims_cannot_waive_missing_channels(paper, channel, claim):
    (paper / "README.md").write_text("Paper 1.0.0 2026-09-27\nverify_deposit", encoding="utf-8")
    path = paper / "zenodo_metadata.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    data["description"] = f"{claim} establishes our results."
    path.write_text(json.dumps(data), encoding="utf-8")
    seal(paper)
    receipt = checklist.audit(paper, paper / "paper.md")
    assert all(
        row["status"] != "NOT_APPLICABLE" for row in receipt["checks"] if row["channel"] == channel
    )


def test_pdf_only_claims_cannot_waive_lean(paper):
    pymupdf = pytest.importorskip("pymupdf")
    with pymupdf.open() as pdf:
        pdf.new_page().insert_text((40, 40), "Paper 1.0.0 2026-09-27. Lean proves our result.")
        pdf.save(paper / "paper.pdf")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["G04"]["status"] == "NOT_VERIFIED"


def test_unreadable_directory_is_not_silently_pruned(paper, monkeypatch):
    def unreadable(*args, **kwargs):
        kwargs["onerror"](PermissionError("unreadable payload directory"))
        return iter(())

    monkeypatch.setattr(checklist.os, "walk", unreadable)
    receipt = checklist.audit(paper, paper / "paper.md")
    assert len(receipt["checks"]) == 52
    assert rows(receipt)["A01"]["status"] == "FAIL"


def test_nested_helper_is_not_a_top_level_pytest_reference(paper):
    tests = paper / "code/tests"
    tests.mkdir(parents=True)
    test = tests / "test_example.py"
    test.write_text("def helper():\n    def test_claim():\n        pass\n", encoding="utf-8")
    (paper / "paper_claim_ledger.md").write_text(
        "| AA-01 | test_example.py::test_claim |\n", encoding="utf-8"
    )
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["D03"]["status"] == "FAIL"
    test.write_text("def test_claim():\n    pass\n", encoding="utf-8")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["D03"]["status"] == "PASS"


def test_citation_date_must_match_release(paper):
    citation = paper / "CITATION.cff"
    citation.write_text('version: "1.0.0"\ndate-released: 2020-01-01\n', encoding="utf-8")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["A08"]["status"] == "FAIL"
    citation.write_text('version: "1.0.0"\ndate-released: 2026-09-27\n', encoding="utf-8")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["A08"]["status"] == "PASS"


@pytest.mark.parametrize(
    "attack,check_id",
    [
        ("bad_markdown_source", "F01"),
        ("empty_output", "F02"),
        ("unknown_output", "F02"),
        ("stream_without_text", "F02"),
    ],
)
def test_invalid_notebook_cells_and_outputs_are_rejected(paper, attack, check_id):
    code = {
        "cell_type": "code",
        "source": ["print(1)"],
        "execution_count": 1,
        "outputs": [{"output_type": "stream", "name": "stdout", "text": "1\n"}],
    }
    markdown = {"cell_type": "markdown", "source": ["# Example"]}
    path = paper / "example.ipynb"
    notebook = {"nbformat": 4, "cells": [markdown, code]}
    path.write_text(json.dumps(notebook), encoding="utf-8")
    seal(paper)
    clean = rows(checklist.audit(paper, paper / "paper.md"))
    assert clean["F01"]["status"] == clean["F02"]["status"] == "PASS"
    if attack == "bad_markdown_source":
        markdown["source"] = [17]
    elif attack == "empty_output":
        code["outputs"] = [{}]
    elif attack == "unknown_output":
        code["outputs"] = [{"output_type": "invented"}]
    else:
        code["outputs"] = [{"output_type": "stream", "name": "stdout"}]
    path.write_text(json.dumps(notebook), encoding="utf-8")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))[check_id]["status"] == "FAIL"


@pytest.mark.parametrize("target", ["bundle.json", "evidence.json"])
def test_cli_cannot_overwrite_its_evidence(paper, tmp_path, monkeypatch, target):
    proof = tmp_path / "evidence.json"
    proof.write_text('{"status":"PASS"}', encoding="utf-8")
    snapshot_sha, _ = checklist.identity(checklist.snapshot(paper))
    bundle = tmp_path / "bundle.json"
    bundle.write_text(
        json.dumps(
            {
                "schema": "omega.paper_review.evidence.v1",
                "snapshot_sha256": snapshot_sha,
                "records": [
                    {"check_id": "B02", "path": proof.name, "sha256": sha(proof.read_bytes())}
                ],
            }
        ),
        encoding="utf-8",
    )
    output = tmp_path / target
    original = output.read_bytes()
    monkeypatch.setattr(
        "sys.argv",
        [
            "paper-review",
            "republication-gate",
            "--paper-path",
            str(paper),
            "--output",
            str(output),
            "--evidence",
            str(bundle),
        ],
    )
    with pytest.raises(SystemExit) as error:
        cli.main()
    assert error.value.code == 2 and output.read_bytes() == original


def test_ast_recursion_does_not_discard_a_receipt(paper, monkeypatch):
    tests = paper / "code/tests"
    tests.mkdir(parents=True)
    (tests / "test_example.py").write_text("def test_claim():\n    pass\n", encoding="utf-8")
    (paper / "paper_claim_ledger.md").write_text(
        "| AA-01 | test_example.py::test_claim |\n", encoding="utf-8"
    )
    seal(paper)

    def exhausted(*args, **kwargs):
        raise RecursionError("source exceeds AST recursion limit")

    monkeypatch.setattr(checklist.ast, "parse", exhausted)
    receipt = checklist.audit(paper, paper / "paper.md")
    assert len(receipt["checks"]) == 52
    assert rows(receipt)["D03"]["status"] == rows(receipt)["E07"]["status"] == "FAIL"


@pytest.mark.parametrize("name", ["module.py", "src/module.py"])
def test_python_outside_code_is_still_applicable(paper, name):
    path = paper / name
    path.parent.mkdir(exist_ok=True)
    path.write_text("answer = 42\n", encoding="utf-8")
    (paper / "README.md").write_text("Paper 1.0.0 2026-09-27\nverify_deposit", encoding="utf-8")
    seal(paper)
    checks = rows(checklist.audit(paper, paper / "paper.md"))
    assert checks["E01"]["status"] == checks["I02"]["status"] == "FAIL"
    assert checks["E02"]["status"] == "NOT_VERIFIED"


def test_evidence_bundle_is_size_bounded_before_json_parse(tmp_path, monkeypatch):
    bundle = tmp_path / "bundle.json"
    bundle.write_bytes(b" " * 101)
    monkeypatch.setattr(checklist, "MAX_FILE_BYTES", 100)
    records, errors = checklist._evidence(bundle, "unused", {})
    assert not records and "byte limit" in errors[0]


def test_tex_log_missing_glyphs_fail_c03(paper):
    (paper / "paper.log").write_text("Output written on paper.pdf (1 page).\n", encoding="utf-8")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["C03"]["status"] == "PASS"
    (paper / "paper.log").write_text(
        "Missing character: There is no ∖ (U+2216) in font [lmroman10-regular]:mapping=tex-text;!\n",
        encoding="utf-8",
    )
    seal(paper)
    c03 = rows(checklist.audit(paper, paper / "paper.md"))["C03"]
    assert c03["status"] == "FAIL"
    assert "glyphs dropped" in c03["detail"] and r"\setminus" in c03["detail"]


def test_md004_asterisk_list_style_fails_c03(paper):
    (paper / "paper.log").write_text("Output written on paper.pdf (1 page).\n", encoding="utf-8")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["C03"]["status"] == "PASS"

    (paper / "paper.md").write_text(
        "# Paper\nVersion 1.0.0 Date 2026-09-27\nClaim AA-01.\n\n* Unordered item with asterisk\n",
        encoding="utf-8",
        newline="\n",
    )
    seal(paper)
    c03 = rows(checklist.audit(paper, paper / "paper.md"))["C03"]
    assert c03["status"] == "FAIL"
    assert "asterisk list style violating MD004" in c03["detail"]


def test_md004_suppression_fails_c03(paper):
    (paper / "paper.log").write_text("Output written on paper.pdf (1 page).\n", encoding="utf-8")
    (paper / "paper.md").write_text(
        "# Paper\nVersion 1.0.0 Date 2026-09-27\nClaim AA-01.\n<!-- markdownlint-disable MD004 -->\n- Dash item\n",
        encoding="utf-8",
        newline="\n",
    )
    seal(paper)
    c03 = rows(checklist.audit(paper, paper / "paper.md"))["C03"]
    assert c03["status"] == "FAIL"
    assert "MD004 disabled/ignored" in c03["detail"]


@pytest.mark.parametrize("identifiers", [("C1", "C2"), ("C01", "C02")])
def test_existing_short_claim_ids_are_preserved_and_duplicates_rejected(paper, identifiers):
    ledger = paper / "paper_claim_ledger.md"
    content = "| ID | Claim |\n| --- | --- |\n" + "".join(
        f"| {identity} | Scoped statement |\n" for identity in identifiers)
    ledger.write_text(content)
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["D01"]["status"] == "PASS"
    ledger.write_text(content + f"| {identifiers[0]} | Duplicated identity |\n")
    seal(paper)
    assert rows(checklist.audit(paper, paper / "paper.md"))["D01"]["status"] == "FAIL"
