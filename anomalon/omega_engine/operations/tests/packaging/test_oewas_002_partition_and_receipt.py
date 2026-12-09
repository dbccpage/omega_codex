"""EPIC-OE-OEWAS-002: named partition and schema-checked four-host receipt.

AuthorityEffect: None. These tests do not admit a skill.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

import pytest

_REPO = Path(__file__).resolve().parents[3]
_SYNC_PATH = (
    Path(__file__).resolve().parents[2]
    / "use_cases"
    / "packaging"
    / "sync_cross_host_skills.py"
)
_PARSER_PATH = (
    _REPO
    / "anomalon/omega_engine/operads"
    / "infrastructure"
    / "lossless_skill_parser.py"
)


def _load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot load {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


sync = _load("sync_cross_host_skills_oewas_002", _SYNC_PATH)
parser = _load("lossless_skill_parser_oewas_002", _PARSER_PATH)


def test_partition_keeps_lf_and_crlf_bytes() -> None:
    """Mutation: normalise newlines inside from_bytes and the CRLF case fails."""
    lf = b"---\nname: demo\n---\n\nbody\n"
    crlf = b"---\r\nname: demo\r\n---\r\n\r\nbody\r\n"
    assert parser.SkillBytePartition.from_bytes(lf).render() == lf
    assert parser.SkillBytePartition.from_bytes(crlf).render() == crlf


def test_partition_is_not_the_document_type() -> None:
    """A same-shaped document is a different type and must not compare equal."""
    raw = b"---\nname: demo\n---\n"
    partition = parser.SkillBytePartition.from_bytes(raw)
    document = parser.parse_bytes(raw)
    assert partition != document
    assert partition.render() == document.render()


def test_text_newline_difference_still_agrees_in_the_receipt(tmp_path: Path) -> None:
    """LF and CRLF text share one full digest. Raw byte parity would split them."""
    hosts = ("src", "dst")
    bodies = (b"---\nname: demo\n---\n", b"---\r\nname: demo\r\n---\r\n")
    for host, body in zip(hosts, bodies, strict=True):
        target = tmp_path / host / "demo" / "SKILL.md"
        target.parent.mkdir(parents=True)
        target.write_bytes(body)
    mirror = sync.FourHostSkillMirror(root=tmp_path, source_host="src", hosts=hosts)

    receipt = mirror.receipt(["demo"])

    row = receipt.skill_rows[0]
    assert mirror.compare_package("demo", "dst") == []
    assert row.digests_agree is True
    assert len({digest for _host, digest in row.host_digests}) == 1
    assert all(digest is not None and len(digest) == 64 for _host, digest in row.host_digests)


def test_binary_newline_difference_does_not_agree(tmp_path: Path) -> None:
    """The same newline change on a non-text suffix stays a real difference."""
    for host, body in (("src", b"\x00\r\n"), ("dst", b"\x00\n")):
        target = tmp_path / host / "demo" / "fixture.bin"
        target.parent.mkdir(parents=True)
        target.write_bytes(body)
    mirror = sync.FourHostSkillMirror(
        root=tmp_path, source_host="src", hosts=("src", "dst")
    )

    receipt = mirror.receipt(["demo"])

    assert mirror.compare_package("demo", "dst")
    assert receipt.skill_rows[0].digests_agree is False
    assert receipt.all_agree() is False


def test_copy_package_refuses_destination_only_file_without_deleting(tmp_path: Path) -> None:
    source = tmp_path / "src" / "demo"
    dest = tmp_path / "dst" / "demo"
    source.mkdir(parents=True)
    dest.mkdir(parents=True)
    (source / "SKILL.md").write_text("canonical", encoding="utf-8")
    extra = dest / "local-only.md"
    extra.write_text("preserve me", encoding="utf-8")
    mirror = sync.FourHostSkillMirror(
        root=tmp_path, source_host="src", hosts=("src", "dst")
    )

    with pytest.raises(RuntimeError, match="destination has files"):
        mirror.copy_package("demo", "dst")

    assert extra.read_text(encoding="utf-8") == "preserve me"


def test_truncated_digest_fails_the_schema() -> None:
    """A 16-hex print prefix is not a packaging digest."""
    row = sync.SkillHostDigestRow(
        "demo",
        (("src", "a" * 16), ("dst", "a" * 16)),
        True,
    )
    receipt = sync.FourHostPackagingReceipt(
        schema_version=sync.RECEIPT_SCHEMA,
        authority_effect="None",
        source_host="src",
        hosts=("src", "dst"),
        text_hash_law=sync.TEXT_HASH_LAW,
        binary_hash_law=sync.BINARY_HASH_LAW,
        skill_rows=(row,),
    )

    with pytest.raises(sync.PackagingReceiptError, match="DIGEST"):
        receipt.validate()


def test_receipt_refuses_a_non_string_authority_and_a_raw_text_law() -> None:
    row = sync.SkillHostDigestRow("demo", (("src", "a" * 64),), True)
    raw_law = sync.FourHostPackagingReceipt(
        schema_version=sync.RECEIPT_SCHEMA,
        authority_effect="None",
        source_host="src",
        hosts=("src",),
        text_hash_law="raw_bytes",
        binary_hash_law=sync.BINARY_HASH_LAW,
        skill_rows=(row,),
    )
    bad_authority = sync.FourHostPackagingReceipt(
        schema_version=sync.RECEIPT_SCHEMA,
        authority_effect="Granted",
        source_host="src",
        hosts=("src",),
        text_hash_law=sync.TEXT_HASH_LAW,
        binary_hash_law=sync.BINARY_HASH_LAW,
        skill_rows=(row,),
    )

    with pytest.raises(sync.PackagingReceiptError, match="TEXT_LAW"):
        raw_law.validate()
    with pytest.raises(sync.PackagingReceiptError, match="AUTHORITY"):
        bad_authority.validate()


def test_integer_agreement_flag_is_not_a_bool() -> None:
    row = sync.SkillHostDigestRow("demo", (("src", None),), 1)  # type: ignore[arg-type]
    receipt = sync.FourHostPackagingReceipt(
        schema_version=sync.RECEIPT_SCHEMA,
        authority_effect="None",
        source_host="src",
        hosts=("src",),
        text_hash_law=sync.TEXT_HASH_LAW,
        binary_hash_law=sync.BINARY_HASH_LAW,
        skill_rows=(row,),
    )

    with pytest.raises(sync.PackagingReceiptError, match="AGREEMENT"):
        receipt.validate()
