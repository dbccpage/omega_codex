"""Application-layer certified pipelines and pure diagnostic runners.

AuthorityEffect: None.
"""

from __future__ import annotations

from gr_l1.application.pipelines.certified import (
    FingerprintedBag,
    Pipeline,
    TransitionCert,
)
from gr_l1.application.pipelines.higgs_certificate import generate_certificate
from gr_l1.application.pipelines.presheaf_lp_coupling import (
    CompatibilityRegime,
    PresheafComplexLink,
    PresheafLpCouplingReport,
    PresheafMismatchReport,
    PresheafOverlapMap,
    build_simplicial_overlap_presheaf,
    evaluate_presheaf_lp_coupling,
    evaluate_presheaf_mismatch,
    extract_simplicial_d0_and_overlap,
    run_3d_s3_presheaf_lp_coupling,
    run_4d_s4_presheaf_lp_coupling,
)
from gr_l1.application.pipelines.pure_diagnostics import (
    run_ewsb_pure_diagnostic,
    run_fermion_pure_diagnostic,
    run_higgs_pure_diagnostic,
)

__all__ = [
    "FingerprintedBag",
    "CompatibilityRegime",
    "Pipeline",
    "PresheafComplexLink",
    "PresheafLpCouplingReport",
    "PresheafMismatchReport",
    "PresheafOverlapMap",
    "TransitionCert",
    "build_simplicial_overlap_presheaf",
    "evaluate_presheaf_lp_coupling",
    "evaluate_presheaf_mismatch",
    "extract_simplicial_d0_and_overlap",
    "generate_certificate",
    "run_3d_s3_presheaf_lp_coupling",
    "run_4d_s4_presheaf_lp_coupling",
    "run_ewsb_pure_diagnostic",
    "run_fermion_pure_diagnostic",
    "run_higgs_pure_diagnostic",
]
