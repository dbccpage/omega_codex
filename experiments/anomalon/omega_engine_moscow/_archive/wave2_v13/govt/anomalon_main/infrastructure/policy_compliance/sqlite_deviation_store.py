"""SQLite Policy Deviation Store.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from datetime import datetime, timezone

from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import SequenceNumber
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import UtcTimestamp
from omega_engine_governance.domain.policy_compliance.compensating_control import CompensatingControl
from omega_engine_governance.domain.policy_compliance.deviation_record import DeviationRecord
from omega_engine_governance.domain.policy_compliance.rule_disposition import RuleDisposition
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


class SqliteDeviationStore:
    """Persists and retrieves DeviationRecord aggregate roots using SQLite."""

    def __init__(self, uow: SqliteGovernanceUnitOfWork) -> None:
        self._uow = uow

    def save(self, record: DeviationRecord) -> None:
        conn = self._uow.connection
        cursor = conn.cursor()
        now_iso = datetime.now(timezone.utc).isoformat()

        controls_list = [
            {"id": c.id.value, "description": c.description}
            for c in record.controls
        ]

        cursor.execute(
            """
            INSERT INTO policy_compliance_records
            (record_id, rule_id, disposition, justification, adopter, expires_at,
             compensating_controls_json, version, evaluated_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(record_id) DO UPDATE SET
                rule_id = excluded.rule_id,
                disposition = excluded.disposition,
                justification = excluded.justification,
                adopter = excluded.adopter,
                expires_at = excluded.expires_at,
                compensating_controls_json = excluded.compensating_controls_json,
                version = excluded.version,
                evaluated_at = excluded.evaluated_at
            """,
            (
                record.id.value,
                record.rule_id.value,
                record.disposition.value,
                record.justification,
                record.adopter,
                record.expires_at.value if record.expires_at else None,
                json.dumps(controls_list, sort_keys=True),
                record.version.value,
                now_iso,
            ),
        )
        self._uow.register_aggregate(record)

    def get(self, record_id: str) -> DeviationRecord | None:
        conn = self._uow.connection
        cursor = conn.cursor()
        cursor.execute(
            """
            SELECT record_id, rule_id, disposition, justification, adopter, expires_at,
                   compensating_controls_json, version
            FROM policy_compliance_records
            WHERE record_id = ?
            """,
            (record_id,),
        )
        row = cursor.fetchone()
        if not row:
            return None

        controls_raw = json.loads(row["compensating_controls_json"])
        controls = tuple(
            CompensatingControl(control_id=c["id"], description=c["description"])
            for c in controls_raw
        )

        record = DeviationRecord(
            id=Identifier(row["record_id"]),
            version=SequenceNumber(row["version"]),
            rule_id=Identifier(row["rule_id"]),
            justification=row["justification"],
            adopter=row["adopter"],
            disposition=RuleDisposition(row["disposition"]),
            expires_at=UtcTimestamp(row["expires_at"]) if row["expires_at"] else None,
            controls=controls,
        )
        return record
