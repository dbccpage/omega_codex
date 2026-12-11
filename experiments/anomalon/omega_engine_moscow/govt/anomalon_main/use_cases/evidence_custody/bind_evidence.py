"""Application Service: Bind Evidence.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_governance.domain.shared_kernel.result import Err, Ok, Result
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.evidence_custody.evidence_binding import EvidenceBinding


def create_evidence_binding(binding_id: str, subject_id: str) -> Result[EvidenceBinding, DomainInvariantError]:
    """Create a new evidence binding returning Result."""
    try:
        b_id = Identifier(binding_id)
        s_id = Identifier(subject_id)
        return Ok(EvidenceBinding(id=b_id, subject_id=s_id))
    except DomainInvariantError as e:
        return Err(e)
