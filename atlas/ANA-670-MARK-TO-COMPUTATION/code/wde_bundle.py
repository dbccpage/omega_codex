"""Byte-exact sections of witnessed_difference_erasure/evidence_packets_sources.md.

Each former evidence, packet, and source file is one section. ``bytes`` is the
payload length. A payload that does not end in a newline is followed by one
extra newline before the closing fence, and that newline is not part of the payload.
"""

from __future__ import annotations

import hashlib
import re


BUNDLE_NAME = "evidence_packets_sources.md"
RECEIPT_REL = "evidence/review_bridges_receipt.json"

_SECTION = re.compile(
    br"## `([^`]+)`\n\n<a id=\"([^\"]+)\"></a>\n\n- sha256: `([0-9a-f]{64})`\n- bytes: (\d+)\n\n(`+)\n"
)


def anchor_id(rel: str) -> str:
    return rel.replace("/", "-").replace(".", "-").replace("_", "-")


def render_section(rel: str, payload: bytes, fence: bytes) -> bytes:
    digest = hashlib.sha256(payload).hexdigest()
    head = (
        f"## `{rel}`\n\n"
        f'<a id="{anchor_id(rel)}"></a>\n\n'
        f"- sha256: `{digest}`\n"
        f"- bytes: {len(payload)}\n\n"
    ).encode("utf-8")
    tail = b"" if payload.endswith(b"\n") else b"\n"
    return head + fence + b"\n" + payload + tail + fence + b"\n\n"


def render_document(pairs: list[tuple[str, bytes]], fence: bytes) -> bytes:
    intro = (
        "# Evidence, packets, and sources\n\n"
        "This file holds the former `evidence/`, `packets/`, and `sources/` trees "
        "of witnessed-difference erasure. Each section is one original file. "
        "`bytes` is the exact payload length between the fences.\n\n"
    ).encode("utf-8")
    return intro + b"".join(render_section(rel, payload, fence) for rel, payload in pairs)


def extract(document: bytes, rel: str) -> bytes:
    rel_b = rel.encode("utf-8")
    for match in _SECTION.finditer(document):
        if match.group(1) != rel_b:
            continue
        count = int(match.group(4))
        payload = document[match.end() : match.end() + count]
        if len(payload) != count:
            raise ValueError(rel)
        return payload
    raise KeyError(rel)


def splice(document: bytes, rel: str, payload: bytes) -> bytes:
    rel_b = rel.encode("utf-8")
    for match in _SECTION.finditer(document):
        if match.group(1) != rel_b:
            continue
        count = int(match.group(4))
        fence = match.group(5)
        payload_end = match.end() + count
        if len(document) < payload_end:
            raise ValueError(rel)
        stored = document[match.end() : payload_end]
        if hashlib.sha256(stored).hexdigest() != match.group(3).decode("ascii"):
            raise ValueError(rel)
        closing = fence + b"\n\n"
        rest = document[payload_end:]
        if stored.endswith(b"\n"):
            if not rest.startswith(closing):
                raise ValueError(rel)
            section_end = payload_end + len(closing)
        else:
            extra = b"\n" + closing
            if not rest.startswith(extra):
                raise ValueError(rel)
            section_end = payload_end + len(extra)
        return document[: match.start()] + render_section(rel, payload, fence) + document[section_end:]
    raise KeyError(rel)
