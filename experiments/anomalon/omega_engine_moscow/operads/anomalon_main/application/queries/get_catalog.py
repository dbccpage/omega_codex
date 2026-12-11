"""Query Handler: Get Catalog."""

from __future__ import annotations

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..dtos.api_error_dto import ApiErrorDTO
from ..dtos.catalog_view_dto import CatalogViewDTO
from .get_catalog_query import GetCatalogQuery
from ..ports.unit_of_work_port import OeopUnitOfWorkPort


class GetCatalogHandler:
    def __init__(self, uow: OeopUnitOfWorkPort) -> None:
        self._uow = uow

    def handle(self, query: GetCatalogQuery) -> Result[CatalogViewDTO, ApiErrorDTO]:
        if query.catalog_id == "latest":
            res = self._uow.get_latest_catalog()
        else:
            res = self._uow.get_catalog(query.catalog_id)

        if res.is_err:
            return Err(ApiErrorDTO(code="CATALOG_LOOKUP_FAILED", message=str(res.unwrap_err()), status_code=500))
        catalog = res.unwrap()
        if catalog is None:
            return Err(ApiErrorDTO(code="CATALOG_NOT_FOUND", message=f"Catalog {query.catalog_id} not found", status_code=404))
        catalog_view = CatalogViewDTO(
            catalog_id=catalog.catalog_id,
            estate_ref=str(catalog.estate_ref),
            epoch=catalog.epoch,
            total_skills=catalog.total_skills,
            total_operations=catalog.total_operations,
            catalog_digest=str(catalog.catalog_digest),
            compiled_at=catalog.compiled_at,
            storage_integrity_valid=catalog.storage_integrity_valid,
            skills=dict(catalog.skills),
            operations=dict(catalog.operations),
        )
        return Ok(catalog_view)
