"""Use case verifying Codd 6NF + Zero-NULL + Zero-Trigger schema invariants."""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.models import SchemaInvariantReport
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.ports import StudioSchemaAuditPort
from omega_engine_applications.omega_codex_apps.codex_studio.backend.domain.rop import (
    Err,
    Ok,
    Refusal,
    Result,
    StudioErrorCode,
)


@dataclass(frozen=True, slots=True)
class VerifySchemaInvariantsUseCase:
    """Fail-closed verifier validating schema compliance via StudioSchemaAuditPort."""

    audit_port: StudioSchemaAuditPort

    def run(self) -> Result[SchemaInvariantReport, Refusal]:
        """Execute catalog audit and refuse on any nullable, array, trigger, or missing object."""
        result = self.audit_port.audit_schema_invariants()
        if isinstance(result, Err):
            return result

        report = result.unwrap()
        violations: list[str] = list(report.violations)
        if report.nullable_base_column_count != 0:
            violations.append(
                f"Expected 0 nullable base columns, found {report.nullable_base_column_count}"
            )
        if report.array_column_count != 0:
            violations.append(f"Expected 0 ARRAY columns, found {report.array_column_count}")
        if report.trigger_count != 0:
            violations.append(f"Expected 0 triggers, found {report.trigger_count}")
        if report.base_table_count == 0:
            violations.append("Expected >0 base tables in schema")
        if report.view_count < 5:
            violations.append(f"Expected >=5 views in schema, found {report.view_count}")
        if report.partition_count < 2:
            violations.append(
                f"Expected >=2 partitions on receipt table, found {report.partition_count}"
            )

        if violations or not report.passed:
            unique_violations = tuple(dict.fromkeys(violations))
            return Err(
                Refusal(
                    StudioErrorCode.SCHEMA_INVARIANT_VIOLATION,
                    "; ".join(unique_violations) or "Schema invariant audit failed",
                    subject=report.schema_name,
                    details=tuple(("violation", item) for item in unique_violations),
                )
            )
        return Ok(report)
