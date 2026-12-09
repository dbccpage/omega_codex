"""Domain entities for claim-ID bijection auditing.

AuthorityEffect: None.
Origin: anomalon/omega_engine/operations/domain/cicd (EPIC-OE-OECICD)
Claim: urn:omega:operations:cicd:claim_id_bijection:v1
Scope fence: Pure domain regex tokens and immutable bijection report entities; creates no execution authority.
"""

from __future__ import annotations

import re
from collections.abc import Iterable
from dataclasses import dataclass
from enum import Enum
from typing import Optional

# Ledger table rows: | ID | ... |  or | `ID` | ... |
LEDGER_ID_RE = re.compile(
    r"^\|\s*`?(?P<id>(?:[A-Za-z][A-Za-z0-9_.\-]*|[0-9]+_[A-Za-z0-9_.\-]+)(?:-[A-Za-z0-9_.\-]+)*)`?\s*\|"
)

HEADER_SKIP = re.compile(
    r"^(ID|Id|Claim|---|Type|Status|Hypotheses|Proof|Mechanization|Open|"
    r"Obligation|Obligations|Surface|Encyclopedia|Axis|Item|Row|Notes|"
    r"Upgrade path|Non-claim|Nonclaim|Home|Field|Source|Master|Body|"
    r"Document|Reference Document)$",
    re.IGNORECASE,
)

BODY_ID_CANDIDATE_RE = re.compile(
    r"(?<![A-Za-z0-9_])("
    r"ABSORB-[A-Za-z0-9_.\-]+"
    r"|[A-Z]{1,6}-[A-Z]{0,6}\d+[A-Za-z0-9\-]*"  # GTFOC-01, P0-C10, OBS-D1
    r"|P\d+-C\d+[a-z]?"  # P2-C8a
    r"|PL-GTOC-\d+"
    r"|PL-OBS-\d+"
    r"|ENC-\d+"
    r"|PA-[A-Z0-9\-]+"
    r"|AIN-[A-Za-z0-9]+"
    r"|AUT-\d+[a-z]?"
    r"|WIT-[A-Z0-9]+"
    r"|MEAS-[A-Z0-9]+"
    r"|INF-\d+"
    r"|OBS-[A-Z0-9]+"
    r")(?![A-Za-z0-9_])"
)


class BijectionStatus(str, Enum):
    PASS = "PASS"
    REPAIRABLE = "REPAIRABLE"
    BLOCKED = "BLOCKED"


@dataclass(frozen=True)
class PaperCheckReport:
    paper_path: str
    ledger_path: Optional[str]
    status: BijectionStatus
    ledger_ids_count: int
    only_in_ledger_count: int
    only_in_body_count: int
    missing_in_body: tuple[str, ...] = ()
    missing_in_ledger: tuple[str, ...] = ()
    notes: str = ""

    def __post_init__(self) -> None:
        if not isinstance(self.missing_in_body, tuple):
            items: Iterable[str] = self.missing_in_body
            object.__setattr__(self, "missing_in_body", tuple(items))
        if not isinstance(self.missing_in_ledger, tuple):
            items_ledger: Iterable[str] = self.missing_in_ledger
            object.__setattr__(self, "missing_in_ledger", tuple(items_ledger))
