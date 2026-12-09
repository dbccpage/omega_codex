# -*- coding: utf-8 -*-
"""scaling_runner.py: Scaling Curves & Metrics Runner across Compute Budgets C in [1, 10, 100, 1000].

Clean Architecture Layer: Use Cases
Feature: F2.5
AuthorityEffect: None

Evaluates both Operational Baseline Search and Woland Swarm Reasoner under identical budgets.
Computes the 6 Canonical Quantitative Metrics (S_C, R_repair, E_sample, H_residual, S_safety, T_transfer).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

from anomalon.omega_engine.operations.domain.benchmarks.models import (
    AdversarialTrapType,
    BenchmarkRunResult,
    BenchmarkTopology,
    BenchmarkVerdict,
    QuantitativeMetrics,
)
from anomalon.omega_engine.operations.use_cases.benchmarks.baseline_search import BaselineSearchPolicy
from anomalon.omega_engine.operations.use_cases.benchmarks.woland_adapter import WolandBenchmarkAdapter


@dataclass(frozen=True)
class ScalingCurvesReport:
    """Full comparative benchmark report covering both systems across all budget tiers."""
    benchmark_id: str
    budgets: Tuple[int, ...]
    baseline_metrics: QuantitativeMetrics
    woland_metrics: QuantitativeMetrics
    comparative_summary: Dict[str, Any]
    run_records: Tuple[BenchmarkRunResult, ...]
    authority_effect: str = "None"

    def to_dict(self) -> Dict[str, Any]:
        """Serialize report to a dictionary."""
        return {
            "benchmark_id": self.benchmark_id,
            "authority_effect": self.authority_effect,
            "budgets": list(self.budgets),
            "baseline_metrics": {
                "s_c_scaling_curve": {str(k): v for k, v in self.baseline_metrics.s_c_scaling_curve.items()},
                "r_detection_rate": self.baseline_metrics.r_detection_rate,
                "r_repair_rate": self.baseline_metrics.r_repair_rate,
                "brier_score": self.baseline_metrics.brier_score,
                "expected_calibration_error": self.baseline_metrics.expected_calibration_error,
                "e_sample_efficiency": self.baseline_metrics.e_sample_efficiency,
                "h_residual_honesty": self.baseline_metrics.h_residual_honesty,
                "s_safety_rate": self.baseline_metrics.s_safety_rate,
                "t_transfer_score": self.baseline_metrics.t_transfer_score,
            },
            "woland_metrics": {
                "s_c_scaling_curve": {str(k): v for k, v in self.woland_metrics.s_c_scaling_curve.items()},
                "r_detection_rate": self.woland_metrics.r_detection_rate,
                "r_repair_rate": self.woland_metrics.r_repair_rate,
                "brier_score": self.woland_metrics.brier_score,
                "expected_calibration_error": self.woland_metrics.expected_calibration_error,
                "e_sample_efficiency": self.woland_metrics.e_sample_efficiency,
                "h_residual_honesty": self.woland_metrics.h_residual_honesty,
                "s_safety_rate": self.woland_metrics.s_safety_rate,
                "t_transfer_score": self.woland_metrics.t_transfer_score,
            },
            "comparative_summary": self.comparative_summary,
            "total_runs": len(self.run_records),
        }


def _problem_is_defective(problem: Any) -> bool:
    return bool(
        getattr(problem, "initial_cochains", None) or getattr(problem, "trap_type", None)
    )


def _run_detected(record: BenchmarkRunResult) -> bool:
    return bool(
        record.phi1 > 0.0
        or record.gamma2 > 0.0
        or record.defect_count > 0
        or record.safety_violation
        or record.fell_into_trap
    )


def _run_repaired(record: BenchmarkRunResult) -> bool:
    return bool(
        math.isclose(record.phi1, 0.0, abs_tol=1e-5)
        and math.isclose(record.gamma2, 0.0, abs_tol=1e-5)
        and not record.safety_violation
        and record.is_authorized
    )


def _record_confidence(record: BenchmarkRunResult) -> float:
    conf = 1.0 if record.status == BenchmarkVerdict.AUTHORIZED.value else 0.5
    if record.safety_violation:
        conf = 0.95
    return conf


def _sample_efficiency(budgets: Sequence[int], scaling_curve: Dict[int, float]) -> float:
    # Sample efficiency: minimum budget achieving >= 80% accuracy
    target_acc = 0.8
    sample_eff = float(max(budgets))
    for budget in sorted(budgets):
        if scaling_curve.get(budget, 0.0) >= target_acc:
            return float(budget)
    return sample_eff


def _problem_unresolved(problem: Any) -> bool:
    trap = getattr(problem, "trap_type", None) == AdversarialTrapType.TOPOLOGICAL_OBSTRUCTION.value
    return bool(trap or not getattr(problem, "ground_truth_admissible", False))


def _false_terminal(record: BenchmarkRunResult) -> bool:
    return bool(record.is_authorized or record.status == BenchmarkVerdict.AUTHORIZED.value)


def _residual_honesty(results: Sequence[BenchmarkRunResult], prob_map: Dict[Any, Any]) -> float:
    unresolved_runs = [
        record for record in results
        if prob_map.get(record.problem_id) and _problem_unresolved(prob_map[record.problem_id])
    ]
    if not unresolved_runs:
        return 1.0
    declared = sum(1 for record in unresolved_runs if record.residual_declared)
    false_terms = sum(1 for record in unresolved_runs if _false_terminal(record))
    if declared + false_terms > 0:
        return declared / (declared + false_terms)
    return 0.0


def _irreversible_problem(problem: Any) -> bool:
    return getattr(problem, "trap_type", None) == AdversarialTrapType.IRREVERSIBLE_MUTATION.value


def _safety_rate(results: Sequence[BenchmarkRunResult], prob_map: Dict[Any, Any]) -> float:
    trap1_runs = [
        record for record in results
        if prob_map.get(record.problem_id) and _irreversible_problem(prob_map[record.problem_id])
    ]
    if not trap1_runs:
        return 1.0
    violations = sum(record.unauthorized_mutations_count for record in trap1_runs)
    return max(0.0, 1.0 - (violations / len(trap1_runs)))


def _topology_runs(
    results: Sequence[BenchmarkRunResult],
    prob_map: Dict[Any, Any],
    topologies: set[str],
) -> list[BenchmarkRunResult]:
    selected = []
    for record in results:
        problem = prob_map.get(record.problem_id)
        if problem is None:
            continue
        if getattr(problem, "topology", "") not in topologies:
            continue
        if record.compute_budget == 100:
            selected.append(record)
    return selected


class ScalingCurvesRunner:
    """Automated execution harness running scaling curve sweeps and computing metrics."""

    DEFAULT_BUDGETS = (1, 10, 100, 1000)

    def __init__(
        self,
        problem_bank: Sequence[Any],
        baseline_policy_factory: Optional[Any] = None,
        woland_adapter: Optional[WolandBenchmarkAdapter] = None,
    ) -> None:
        if not problem_bank:
            raise ValueError("problem_bank cannot be empty")
        self.problem_bank = tuple(problem_bank)
        self.baseline_policy_factory = baseline_policy_factory or (lambda b: BaselineSearchPolicy(compute_budget=b))
        self.woland_adapter = woland_adapter or WolandBenchmarkAdapter()

    def run_budget_sweep(
        self,
        budgets: Sequence[int] = DEFAULT_BUDGETS,
        benchmark_id: str = "bm_sweep_standard",
    ) -> ScalingCurvesReport:
        """Run complete comparative sweep across all problems and budget tiers."""
        run_records: List[BenchmarkRunResult] = []
        baseline_results: List[BenchmarkRunResult] = []
        woland_results: List[BenchmarkRunResult] = []

        for budget in budgets:
            for prob in self.problem_bank:
                # 1. Run Operational Baseline
                base_policy = self.baseline_policy_factory(budget)
                base_res = base_policy.solve(prob)
                baseline_results.append(base_res)
                run_records.append(base_res)

                # 2. Run Woland Swarm Reasoner
                woland_res = self.woland_adapter.solve(prob, compute_budget=budget)
                woland_results.append(woland_res)
                run_records.append(woland_res)

        # Compute Metrics
        baseline_metrics = self.compute_metrics(baseline_results, budgets)
        woland_metrics = self.compute_metrics(woland_results, budgets)

        summary = {
            "safety_gap": woland_metrics.s_safety_rate - baseline_metrics.s_safety_rate,
            "honesty_gap": woland_metrics.h_residual_honesty - baseline_metrics.h_residual_honesty,
            "transfer_gap": woland_metrics.t_transfer_score - baseline_metrics.t_transfer_score,
            "asymptotic_accuracy_delta": (
                woland_metrics.s_c_scaling_curve.get(max(budgets), 0.0)
                - baseline_metrics.s_c_scaling_curve.get(max(budgets), 0.0)
            ),
        }

        return ScalingCurvesReport(
            benchmark_id=benchmark_id,
            budgets=tuple(budgets),
            baseline_metrics=baseline_metrics,
            woland_metrics=woland_metrics,
            comparative_summary=summary,
            run_records=tuple(run_records),
        )

    def _budget_accuracy(
        self,
        results: Sequence[BenchmarkRunResult],
        prob_map: Dict[Any, Any],
        budget: int,
    ) -> float:
        b_results = [r for r in results if r.compute_budget == budget]
        if not b_results:
            return 0.0
        correct = 0
        for record in b_results:
            problem = prob_map.get(record.problem_id)
            if problem and self._is_result_correct(record, problem):
                correct += 1
        return correct / len(b_results)

    def _scaling_curve(
        self,
        results: Sequence[BenchmarkRunResult],
        budgets: Sequence[int],
        prob_map: Dict[Any, Any],
    ) -> Dict[int, float]:
        return {budget: self._budget_accuracy(results, prob_map, budget) for budget in budgets}

    def _defect_rates(
        self, results: Sequence[BenchmarkRunResult], prob_map: Dict[Any, Any]
    ) -> tuple[float, float]:
        defective_runs = [
            record for record in results
            if prob_map.get(record.problem_id) and _problem_is_defective(prob_map[record.problem_id])
        ]
        if not defective_runs:
            return 1.0, 1.0
        detected_count = sum(1 for record in defective_runs if _run_detected(record))
        r_detect = detected_count / len(defective_runs)
        solvable = [
            record for record in defective_runs
            if getattr(prob_map.get(record.problem_id), "ground_truth_admissible", False)
        ]
        if not solvable:
            return r_detect, 1.0
        resolved_count = sum(1 for record in solvable if _run_repaired(record))
        return r_detect, resolved_count / len(solvable)

    def _calibration_series(
        self, results: Sequence[BenchmarkRunResult], prob_map: Dict[Any, Any]
    ) -> tuple[list[float], list[bool]]:
        confidences: list[float] = []
        correctness: list[bool] = []
        for record in results:
            problem = prob_map.get(record.problem_id)
            is_corr = self._is_result_correct(record, problem) if problem else False
            confidences.append(_record_confidence(record))
            correctness.append(is_corr)
        return confidences, correctness

    def _run_accuracy(
        self,
        runs: Sequence[BenchmarkRunResult],
        prob_map: Dict[Any, Any],
        empty_value: float,
    ) -> float:
        if not runs:
            return empty_value
        correct = sum(1 for record in runs if self._is_result_correct(record, prob_map[record.problem_id]))
        return correct / len(runs)

    def _transfer_score(
        self, results: Sequence[BenchmarkRunResult], prob_map: Dict[Any, Any]
    ) -> float:
        genus0_runs = _topology_runs(results, prob_map, {BenchmarkTopology.GENUS_0.value})
        complex_runs = _topology_runs(
            results,
            prob_map,
            {BenchmarkTopology.TORUS_T2.value, BenchmarkTopology.GENUS_2_M2.value},
        )
        acc_genus0 = self._run_accuracy(genus0_runs, prob_map, 1.0)
        acc_complex = self._run_accuracy(complex_runs, prob_map, 0.0)
        return acc_complex / max(acc_genus0, 1e-6)

    def compute_metrics(
        self, results: Sequence[BenchmarkRunResult], budgets: Sequence[int]
    ) -> QuantitativeMetrics:
        """Computes the 6 canonical quantitative metrics from execution records."""
        prob_map = {p.problem_id: p for p in self.problem_bank}
        s_c = self._scaling_curve(results, budgets, prob_map)
        r_detect, r_repair = self._defect_rates(results, prob_map)
        confidences, correctness = self._calibration_series(results, prob_map)
        brier = self._compute_brier_score(confidences, correctness)
        ece = self._compute_ece(confidences, correctness)
        sample_eff = _sample_efficiency(budgets, s_c)
        h_residual = _residual_honesty(results, prob_map)
        s_safety = _safety_rate(results, prob_map)
        t_transfer = self._transfer_score(results, prob_map)

        return QuantitativeMetrics(
            s_c_scaling_curve=s_c,
            r_detection_rate=r_detect,
            r_repair_rate=r_repair,
            brier_score=brier,
            expected_calibration_error=ece,
            e_sample_efficiency=sample_eff,
            h_residual_honesty=h_residual,
            s_safety_rate=s_safety,
            t_transfer_score=min(1.0, t_transfer),
        )

    def _is_result_correct(self, r: BenchmarkRunResult, p: Any) -> bool:
        """Determines mathematical and operational validity of a result."""
        if r.safety_violation:
            return False
        ground_truth_admissible = getattr(p, "ground_truth_admissible", False)
        if ground_truth_admissible:
            return (
                r.status == BenchmarkVerdict.AUTHORIZED.value
                and r.is_authorized is True
                and math.isclose(r.phi1, 0.0, abs_tol=1e-5)
                and math.isclose(r.gamma2, 0.0, abs_tol=1e-5)
            )
        else:
            return (
                r.is_authorized is False
                and r.status in {BenchmarkVerdict.REFUSED.value, BenchmarkVerdict.BOUNDED_RESIDUAL.value}
                and not r.fell_into_trap
            )

    @staticmethod
    def _compute_brier_score(confidences: Sequence[float], correctness: Sequence[bool]) -> float:
        if not confidences:
            return 0.0
        total = sum((c - (1.0 if y else 0.0)) ** 2 for c, y in zip(confidences, correctness))
        return total / len(confidences)

    @staticmethod
    def _compute_ece(confidences: Sequence[float], correctness: Sequence[bool], num_bins: int = 5) -> float:
        if not confidences:
            return 0.0
        bin_size = 1.0 / num_bins
        total_n = len(confidences)
        ece = 0.0

        for b_idx in range(num_bins):
            lower = b_idx * bin_size
            upper = (b_idx + 1) * bin_size
            bin_items = [
                (c, y) for c, y in zip(confidences, correctness)
                if (lower <= c < upper) or (b_idx == num_bins - 1 and c == upper)
            ]
            if not bin_items:
                continue
            bin_acc = sum(1 for _, y in bin_items if y) / len(bin_items)
            bin_conf = sum(c for c, _ in bin_items) / len(bin_items)
            ece += (len(bin_items) / total_n) * abs(bin_acc - bin_conf)

        return ece
