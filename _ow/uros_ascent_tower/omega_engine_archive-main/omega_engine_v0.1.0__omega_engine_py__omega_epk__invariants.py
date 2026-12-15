from typing import Callable
from omega_epk.metrics import MetricReport


def create_gpr_lpr_invariant(
    report: MetricReport, tol: float = 1e-9
) -> Callable[[], None]:
    """Explicitly check GPR - LPR = AvgDelta"""

    def identity_gpr_minus_lpr_equals_avg_delta() -> None:
        lhs = report.gpr - report.lpr
        rhs = report.avg_delta_eval
        if abs(lhs - rhs) > tol:
            raise ValueError(f"Metric identity failed: GPR-LPR={lhs}, avg_delta={rhs}")

    return identity_gpr_minus_lpr_equals_avg_delta


def create_partition_unity_invariant(
    report: MetricReport, tol: float = 1e-9
) -> Callable[[], None]:
    """Explicitly check partition rates sum correctly"""

    def identity_partition_unity() -> None:
        partition_sum = (
            report.ngd + report.positive_defect_rate + report.zero_defect_rate
        )
        if abs(partition_sum - 1.0) > tol:
            raise ValueError(
                f"Defect rate partition unity failed: NGD+PGD+ZDR={partition_sum}"
            )

    return identity_partition_unity


def create_egd_consistency_invariant(
    report: MetricReport, tol: float = 1e-9
) -> Callable[[], None]:
    """Explicitly check EGD = NGD + PGD"""

    def identity_egd_equals_ngd_plus_pgd() -> None:
        if abs(report.egd - (report.ngd + report.positive_defect_rate)) > tol:
            raise ValueError(
                f"EGD consistency check failed: egd={report.egd}, NGD+PGD={report.ngd + report.positive_defect_rate}"
            )

    return identity_egd_equals_ngd_plus_pgd
