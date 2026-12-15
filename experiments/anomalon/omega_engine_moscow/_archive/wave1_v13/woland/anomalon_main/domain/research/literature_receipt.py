"""OEARS S5 literature binding receipts. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import re
import uuid
from dataclasses import asdict, dataclass
from datetime import datetime, timezone
from typing import Any, Literal, Optional

SourceKind = Literal["manual", "fixture", "lookup_stub"]
_ARXIV_RE = re.compile(
    r"^(?P<id>(\d{4}\.\d{4,5}|[a-z\-]+/\d{7})(v\d+)?)$", re.IGNORECASE
)
_DOI_RE = re.compile(r"^10\.\d{4,9}/[-._;()/:A-Z0-9]+$", re.IGNORECASE)


class LiteratureError(ValueError):
    """Illegal literature receipt."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass(frozen=True)
class LiteratureReceipt:
    receipt_id: str
    package_id: str
    cite_key: str
    title: str
    authors: str = ""
    year: str = ""
    venue: str = ""
    arxiv_id: str = ""
    doi: str = ""
    url: str = ""
    binding_note: str = ""
    source_kind: str = "manual"
    bound_at_utc: str = ""
    content_fingerprint: str = ""
    authority_effect: str = "None"
    claims_global_green: bool = False
    schema_version: str = "omega.oears.literature_receipt.v0"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise LiteratureError("authority_effect must be None")
        if self.claims_global_green:
            raise LiteratureError("literature receipt must not claim GlobalGreen")
        if (
            not self.package_id.strip()
            or not self.cite_key.strip()
            or not self.title.strip()
        ):
            raise LiteratureError("package_id, cite_key, title required")
        if self.source_kind not in ("manual", "fixture", "lookup_stub"):
            raise LiteratureError(f"bad source_kind {self.source_kind!r}")
        if self.arxiv_id and not _ARXIV_RE.match(self.arxiv_id.strip()):
            raise LiteratureError(f"malformed arxiv_id {self.arxiv_id!r}")
        if self.doi and not _DOI_RE.match(self.doi.strip()):
            raise LiteratureError(f"malformed doi {self.doi!r}")

    def to_dict(self) -> dict[str, Any]:
        d = asdict(self)
        d["law"] = (
            "Bibliographic binding only; not related-work completeness; AuthorityEffect None"
        )
        return d

    @classmethod
    def issue(
        cls,
        *,
        package_id: str,
        cite_key: str,
        title: str,
        authors: str = "",
        year: str = "",
        venue: str = "",
        arxiv_id: str = "",
        doi: str = "",
        url: str = "",
        binding_note: str = "",
        source_kind: SourceKind = "manual",
        receipt_id: Optional[str] = None,
    ) -> LiteratureReceipt:
        payload = "|".join(
            [
                package_id.strip(),
                cite_key.strip(),
                title.strip(),
                authors.strip(),
                year.strip(),
                venue.strip(),
                arxiv_id.strip(),
                doi.strip(),
                url.strip(),
                source_kind,
            ]
        )
        return cls(
            receipt_id=receipt_id or str(uuid.uuid4()),
            package_id=package_id.strip(),
            cite_key=cite_key.strip(),
            title=title.strip(),
            authors=authors.strip(),
            year=year.strip(),
            venue=venue.strip(),
            arxiv_id=arxiv_id.strip(),
            doi=doi.strip(),
            url=url.strip(),
            binding_note=binding_note.strip(),
            source_kind=source_kind,
            bound_at_utc=_utc_now(),
            content_fingerprint=hashlib.sha256(payload.encode()).hexdigest(),
        )
