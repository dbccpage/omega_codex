"""omega_engine_pipeline — SCALE-004 S4 skeleton (Prompt → Diagnosis → Repair).

Thin composition over omega_factory_interfaces. Not full PIPELINE-001 host.
AuthorityEffect: None. No auto-apply. No GlobalGreen.
"""

from omega_engine_pipeline.skeleton import (
    SKELETON_STAGE_IDS,
    SkeletonPipeline,
    SkeletonRunReceipt,
    run_skeleton,
)

__all__ = [
    "SKELETON_STAGE_IDS",
    "SkeletonPipeline",
    "SkeletonRunReceipt",
    "run_skeleton",
]
