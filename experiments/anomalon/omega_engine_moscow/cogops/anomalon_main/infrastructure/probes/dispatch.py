"""Dispatch a probe id to its adapter. AuthorityEffect: None."""

from __future__ import annotations

from omega_engine_cognitive_operations.domain.probe import Finding
from omega_engine_cognitive_operations.domain.refusal import Refusal, RefusalCode
from omega_engine_cognitive_operations.domain.result import Err, Result
from omega_engine_cognitive_operations.domain.value_objects import ProbeId
from omega_engine_cognitive_operations.infrastructure.probes import (
    authority_frontmatter,
    domain_import_boundary,
    dossier_binding,
    vacuous_test,
)


class DispatchRunner:
    def run(
        self,
        probe: ProbeId,
        path: str,
        source: str,
        bound_ids: frozenset[str] | None,
    ) -> Result[tuple[Finding, ...], Refusal]:
        if probe is ProbeId.VACUOUS_TEST:
            return vacuous_test.run(path, source)
        if probe is ProbeId.AUTHORITY_FRONTMATTER:
            return authority_frontmatter.run(path, source)
        if probe is ProbeId.DOSSIER_BINDING:
            return dossier_binding.run(path, source, bound_ids)
        if probe is ProbeId.DOMAIN_IMPORT_BOUNDARY:
            return domain_import_boundary.run(path, source)
        return Err(Refusal(RefusalCode.UNKNOWN_PROBE, str(probe)))
