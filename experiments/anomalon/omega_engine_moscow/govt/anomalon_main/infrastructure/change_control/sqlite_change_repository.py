"""SQLite Change Proposal Repository.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from datetime import datetime, timezone

from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.digest_kind import DigestKind
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import SequenceNumber
from omega_engine_governance.domain.change_control.change_proposal import ChangeProposal
from omega_engine_governance.domain.change_control.change_status import ChangeStatus
from omega_engine_governance.domain.change_control.mutation_action import MutationAction
from omega_engine_governance.domain.change_control.mutation_item_v1 import MutationItemV1
from omega_engine_governance.domain.change_control.mutation_manifest_v1 import MutationManifestV1
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import SqliteGovernanceUnitOfWork


class SqliteChangeRepository:
    """Persists and retrieves ChangeProposal aggregate roots using SQLite."""

    def __init__(self, uow: SqliteGovernanceUnitOfWork) -> None:
        self._uow = uow

    def save(self, proposal: ChangeProposal) -> None:
        conn = self._uow.connection
        cursor = conn.cursor()
        now_iso = datetime.now(timezone.utc).isoformat()

        manifest_json = "null"
        if proposal.manifest is not None:
            items_list = [
                {
                    "action": item.action.value,
                    "content_sha256": item.content_sha256,
                    "expected_old_blob_oid": item.expected_old_blob_oid,
                    "new_blob_oid": item.new_blob_oid,
                    "path": item.path,
                }
                for item in proposal.manifest.items
            ]
            manifest_json = json.dumps(
                {
                    "items": items_list,
                    "manifest_sha256": proposal.manifest.manifest_sha256,
                },
                sort_keys=True,
            )

        cursor.execute(
            """
            INSERT INTO change_proposals
            (proposal_id, title, status, target_ref, carrier_oid, carrier_oid_kind,
             manifest_json, firewall_result_json, version, created_at, updated_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(proposal_id) DO UPDATE SET
                title = excluded.title,
                status = excluded.status,
                target_ref = excluded.target_ref,
                carrier_oid = excluded.carrier_oid,
                carrier_oid_kind = excluded.carrier_oid_kind,
                manifest_json = excluded.manifest_json,
                firewall_result_json = excluded.firewall_result_json,
                version = excluded.version,
                updated_at = excluded.updated_at
            """,
            (
                proposal.id.value,
                proposal.title,
                proposal.status.value,
                proposal.target_ref,
                proposal.carrier_oid.value if proposal.carrier_oid else None,
                proposal.carrier_oid.kind.value if proposal.carrier_oid else None,
                manifest_json,
                None,
                proposal.version.value,
                now_iso,
                now_iso,
            ),
        )
        self._uow.register_aggregate(proposal)

    def get(self, proposal_id: Identifier) -> ChangeProposal | None:
        conn = self._uow.connection
        cursor = conn.cursor()
        cursor.execute(
            """
            SELECT proposal_id, title, status, target_ref, carrier_oid, carrier_oid_kind,
                   manifest_json, version
            FROM change_proposals
            WHERE proposal_id = ?
            """,
            (proposal_id.value,),
        )
        row = cursor.fetchone()
        if not row:
            return None

        manifest_data = json.loads(row["manifest_json"])
        manifest = None
        if manifest_data is not None and "items" in manifest_data:
            manifest = MutationManifestV1(
                items=tuple(
                    MutationItemV1(
                        action=MutationAction(item["action"]),
                        path=item["path"],
                        expected_old_blob_oid=item.get("expected_old_blob_oid", ""),
                        new_blob_oid=item.get("new_blob_oid", ""),
                        content_sha256=item.get("content_sha256", ""),
                    )
                    for item in manifest_data["items"]
                ),
                manifest_sha256=manifest_data.get("manifest_sha256", ""),
            )
        carrier_oid = None
        if row["carrier_oid"]:
            kind = row["carrier_oid_kind"]
            carrier_oid = Digest.from_str(
                row["carrier_oid"], DigestKind(kind) if kind else None
            )

        proposal = ChangeProposal(
            id=Identifier(row["proposal_id"]),
            version=SequenceNumber(row["version"]),
            title=row["title"],
            target_ref=row["target_ref"],
            carrier_oid=carrier_oid,
            manifest=manifest,
            status=ChangeStatus(row["status"]),
        )
        return proposal
