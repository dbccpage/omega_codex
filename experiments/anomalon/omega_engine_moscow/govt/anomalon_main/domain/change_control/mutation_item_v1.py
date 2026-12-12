"""Mutation Item V1 for Change Control.

AuthorityEffect: None.
"""

from dataclasses import dataclass

from .mutation_action import MutationAction


@dataclass(frozen=True, slots=True, eq=True)
class MutationItemV1:
    """Declared file mutation item."""

    path: str
    action: MutationAction
    expected_old_blob_oid: str = ""
    new_blob_oid: str = ""
    content_sha256: str = ""
