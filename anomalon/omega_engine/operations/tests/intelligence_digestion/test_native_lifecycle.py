"""Native-host acceptance test for the intelligence lifecycle adapter."""

from __future__ import annotations

import hashlib

from anomalon.omega_engine.operations.infrastructure.intelligence_digestion import (
    NativeIntelligenceLifecycle,
)


def test_native_lifecycle_round_trip_discharge() -> None:
    lifecycle = NativeIntelligenceLifecycle()
    sealed = lifecycle.seal_manifest(
        {
            "producer_id": "omega_woland",
            "source_class": "run_bundle",
            "source_locator": "_intelligence/_woland/runs/native-lifecycle-test",
            "entries": [
                {
                    "path": "receipt.json",
                    "size_bytes": 2,
                    "sha256": "sha256:" + hashlib.sha256(b"{}").hexdigest(),
                }
            ],
        }
    )

    decision = lifecycle.evaluate_lifecycle(
        {
            "source": {
                "source_id": sealed["source_id"],
                "producer_id": sealed["producer_id"],
                "source_class": sealed["source_class"],
                "source_schema_version": sealed["schema_version"],
                "manifest_sha256": sealed["manifest_sha256"],
                "sealed": True,
                "review_scope": "native-host-acceptance",
            },
            "extraction": {
                "complete": True,
                "extractor_version": "test-extractor",
                "checker_version": "test-checker",
                "coverage_gaps": [],
                "parse_residuals": [],
            },
            "findings": [],
        }
    )

    assert decision["state"] == "DISCHARGED"
    assert decision["archive_eligible"] is True
    assert decision["certificate"]["kind"] == "DISCHARGE"
