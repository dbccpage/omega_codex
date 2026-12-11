"""Command Handler: Verify Catalog."""

from __future__ import annotations

from omega_engine_operations.domain.rop.result import Err, Ok, Result

from ..dtos.api_error_dto import ApiErrorDTO
from .verify_catalog_command import VerifyCatalogCommand
from ..dtos.verify_catalog_result_dto import VerifyCatalogResultDTO
from ..ports.strict_operad_port import StrictOperadPort
from ..ports.unit_of_work_port import OeopUnitOfWorkPort
from .compile_catalog import catalog_content_digest, catalog_storage_snapshot_digest


class VerifyCatalogHandler:
    def __init__(
        self,
        uow: OeopUnitOfWorkPort,
        operad_port: StrictOperadPort,
    ) -> None:
        self._uow = uow
        self._operad_port = operad_port

    def handle(self, command: VerifyCatalogCommand) -> Result[VerifyCatalogResultDTO, ApiErrorDTO]:
        cat_res = self._uow.get_catalog(command.catalog_id)
        if cat_res.is_err:
            return Err(
                ApiErrorDTO(
                    code="CATALOG_LOOKUP_FAILED",
                    message=str(cat_res.unwrap_err()),
                    status_code=500,
                )
            )
        catalog = cat_res.unwrap()
        if catalog is None:
            return Err(
                ApiErrorDTO(
                    code="CATALOG_NOT_FOUND",
                    message=f"Catalog {command.catalog_id} not found",
                    status_code=404,
                )
            )

        errors = []
        owners = {}
        for doc in catalog.skills.values():
            for op in doc.operations:
                if op.operation_id in owners:
                    errors.append(f"Duplicate operation owner: {op.operation_id}")
                owners[op.operation_id] = doc.skill_id
        if set(owners) != set(catalog.operations):
            errors.append("Catalog operation ownership does not match its operations")
        elif (
            catalog_content_digest(catalog.skills, catalog.operations, owners)
            != catalog.catalog_digest
        ):
            errors.append("Catalog content digest mismatch")
        if not getattr(catalog, "storage_integrity_valid", True) or (
            catalog.storage_digest is not None
            and catalog_storage_snapshot_digest(catalog) != catalog.storage_digest
        ):
            errors.append("Catalog storage snapshot digest mismatch")
        # Verify operations
        for op in catalog.operations.values():
            if not op.operation_id:
                errors.append("Empty operation_id detected")

        # Verify compositions in skill documents
        for doc in catalog.skills.values():
            for comp in doc.compositions:
                root_op = catalog.operations.get(comp.root_operation_id)
                if not root_op:
                    errors.append(
                        f"Composition root operation {comp.root_operation_id} not found in catalog"
                    )
                    continue
                resolved_slots = []
                for slot_idx, child_id in comp.slot_bindings:
                    child_op = catalog.operations.get(child_id)
                    if not child_op:
                        errors.append(
                            f"Composition child operation {child_id} not found in catalog"
                        )
                        continue
                    resolved_slots.append((slot_idx, child_op))
                if resolved_slots:
                    v_res = self._operad_port.verify_composition(root_op, (), tuple(resolved_slots))
                    if v_res.is_err:
                        errors.append(
                            f"Composition {comp.composition_id} failed verification: {v_res.unwrap_err()}"
                        )
                    elif v_res.unwrap() is not True:
                        errors.append(f"Composition {comp.composition_id} failed verification")

        is_valid = len(errors) == 0
        return Ok(
            VerifyCatalogResultDTO(
                catalog_id=catalog.catalog_id,
                is_valid=is_valid,
                total_operations_verified=len(catalog.operations),
                errors=tuple(errors),
            )
        )
