"""One-step pipeline that orchestrates obstruction engine components."""

from __future__ import annotations

from typing import Optional

from omega_engines.obstruction_engine import (
    BestScoreSelector,
    CandidateGenerator,
    CandidateSelector,
    EvaluatedCandidate,
    ObstructionEvaluator,
    ObstructionFunctional,
    ObstructionMetrics,
    ObstructionVerdict,
    ScoreWeights,
    obstruction_score,
)


class ObstructionStep:
    def __init__(
        self,
        step_index: int,
        parent_metrics: ObstructionMetrics,
        evaluated: list,
        selected: Optional[EvaluatedCandidate] = None,
    ) -> None:
        self.step_index = step_index
        self.parent_metrics = parent_metrics
        self.evaluated = evaluated
        self.selected = selected


class ObstructionPipeline:
    """Evaluate and select candidates for exactly one runtime step."""

    def __init__(
        self,
        functional: ObstructionFunctional,
        evaluator: ObstructionEvaluator,
        generator: CandidateGenerator,
        selector: CandidateSelector | None = None,
        weights: ScoreWeights | None = None,
        *,
        validate_weights: bool = True,
    ) -> None:
        self.functional = functional
        self.evaluator = evaluator
        self.generator = generator
        self.selector = selector or BestScoreSelector()
        self.weights = weights or ScoreWeights.default()
        if validate_weights:
            self.weights.validate()

    def run_step(self, state, step_index: int) -> ObstructionStep:
        parent_metrics = self.functional.compute(state)
        evaluated = []
        for index, candidate in enumerate(self.generator.generate(state)):
            metrics = self.functional.compute(candidate.state)
            verdict = self.evaluator.decide(parent_metrics, metrics)
            score = (
                float("-inf")
                if verdict == ObstructionVerdict.Invalid
                else obstruction_score(metrics, self.weights)
            )
            evaluated.append(
                EvaluatedCandidate(index, candidate, metrics, verdict, score)
            )
        selected = self.selector.select(evaluated)
        return ObstructionStep(step_index, parent_metrics, evaluated, selected)


__all__ = ["ObstructionPipeline", "ObstructionStep"]
