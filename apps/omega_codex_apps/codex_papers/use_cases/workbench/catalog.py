"""Read-only source catalog for the Omega Engine and DDA workbench.

The catalog provides navigation and file-presence information only. It does
not build Lean files, validate paper claims, or confer any authority.

AuthorityEffect: None.
"""

from __future__ import annotations

from pathlib import Path
from typing import Optional

from omega_engine_applications.omega_codex_apps.codex_papers.domain.rop.result import Err, Ok, Refusal, Result

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import PaperRecord, SourceDescriptor
from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.ports import PaperInventoryPort, RepositoryRootPort
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.workbench.paper_inventory import (
    count_source_suffixes,
    inspect_paper_folder,
    verifier_present,
)
from omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.workbench.repository_root import locate_repository_root

REFERENCE_SOURCES = Path(
    "omega_engine_applications/omega_codex_apps/codex_papers/infrastructure/workbench/reference_sources"
)
PRIME_ALGOS_RELATIVE_PATH = REFERENCE_SOURCES / "prime_algorithm_package"
DDC_RELATIVE_PATH = REFERENCE_SOURCES / "discrete_deformation_calculus_package"
_WORKBENCH_KEYS = {
    PRIME_ALGOS_RELATIVE_PATH: "omega_engine_prime_algos",
    DDC_RELATIVE_PATH: "omega_engine_discrete_deformation_calculus",
}


def check_verifier_present(folder: Path) -> bool:
    """Return whether a paper verifier file is present in ``folder``."""

    return verifier_present(folder)


def _count_source_suffixes(root: Path) -> tuple[int, int]:
    """Count source suffixes while omitting cache and vendor trees."""

    return count_source_suffixes(root)


def list_papers(
    root_port: RepositoryRootPort | None = None,
    inventory: PaperInventoryPort | None = None,
) -> Result[tuple[PaperRecord, ...], Refusal]:
    """Inventory the paper folders whose sources the workbench demos load."""

    resolve_root = locate_repository_root if root_port is None else root_port
    inspect = inspect_paper_folder if inventory is None else inventory
    located = resolve_root()
    if located.is_err:
        return Err(located.unwrap_err())
    repo = located.unwrap()
    records: list[PaperRecord] = []
    for relative_path in (PRIME_ALGOS_RELATIVE_PATH, DDC_RELATIVE_PATH):
        facts = inspect(repo / relative_path)
        if not facts.is_directory:
            continue
        records.append(
            PaperRecord(
                directory_name=_WORKBENCH_KEYS[relative_path],
                relative_path=relative_path,
                readme_present=facts.readme_present,
                python_file_count=facts.python_file_count,
                lean_file_count=facts.lean_file_count,
                verifier_present=facts.verifier_present,
            )
        )
    return Ok(tuple(sorted(records, key=lambda record: record.directory_name)))


def paper_by_name(name: str) -> Result[PaperRecord, Refusal]:
    """Return an inventory record by folder name, or a refusal when it is absent."""

    if type(name) is not str or not name.strip():
        return Err(
            Refusal(
                code="PAPER_NOT_IN_INVENTORY",
                message="Paper name must be a non-empty string",
                locus="directory_name",
            )
        )
    found = list_papers()
    if found.is_err:
        return Err(found.unwrap_err())
    for record in found.unwrap():
        if record.directory_name == name:
            return Ok(record)
    return Err(
        Refusal(
            code="PAPER_NOT_IN_INVENTORY",
            message="No workbench paper inventory record is named {0}".format(name),
            locus=name,
        )
    )


def source_descriptors() -> tuple[SourceDescriptor, ...]:
    """Return known, narrow adapters used by the workbench demos."""

    ddc_code = DDC_RELATIVE_PATH / "code" / "ddc"
    return (
        SourceDescriptor(
            "omega",
            "Omega Engine finite cochain reference",
            PRIME_ALGOS_RELATIVE_PATH / "code" / "oe_prime_algorithms.py",
            optional_dependency="numpy",
        ),
        SourceDescriptor("E", "DDA exact repair", ddc_code / "exact_repair.py"),
        SourceDescriptor("R", "DDA residual projection", ddc_code / "residual_projection.py"),
        SourceDescriptor("C", "DDA context exposure", ddc_code / "context_exposure.py"),
        SourceDescriptor("I", "DDA integration tape", ddc_code / "integration_tape.py"),
        SourceDescriptor("Lambda", "DDA structural lift", ddc_code / "structural_lift.py"),
        SourceDescriptor("D", "DDA descent", ddc_code / "descent.py"),
        SourceDescriptor("M", "DDA typed refusal", ddc_code / "typed_refusal.py"),
        SourceDescriptor("T", "DDA terminalization", ddc_code / "terminalization.py"),
    )


def source_by_identifier(identifier: str) -> Optional[SourceDescriptor]:
    """Find a known source descriptor by its stable app identifier."""

    for descriptor in source_descriptors():
        if descriptor.identifier == identifier:
            return descriptor
    return None


def resolve_source_path(descriptor: SourceDescriptor) -> Result[Path, Refusal]:
    """Resolve a descriptor against the checkout root."""

    if type(descriptor) is not SourceDescriptor:
        return Err(
            Refusal(
                code="SOURCE_DESCRIPTOR_MISSING",
                message="Source path resolution requires a SourceDescriptor",
                locus="source",
            )
        )
    located = locate_repository_root()
    if located.is_err:
        return Err(located.unwrap_err())
    return Ok(descriptor.path(located.unwrap()))


__all__ = [
    "DDC_RELATIVE_PATH",
    "PRIME_ALGOS_RELATIVE_PATH",
    "check_verifier_present",
    "list_papers",
    "paper_by_name",
    "resolve_source_path",
    "source_by_identifier",
    "source_descriptors",
]
