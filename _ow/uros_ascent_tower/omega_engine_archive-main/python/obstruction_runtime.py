"""Iterative runtime over an obstruction pipeline."""

from __future__ import annotations

from omega_pipelines.obstruction_pipeline import ObstructionPipeline, ObstructionStep

RuntimeStep = ObstructionStep


class ObstructionRuntime:
    def __init__(
        self,
        seed_state,
        functional,
        evaluator,
        generator,
        selector=None,
        weights=None,
        *,
        validate_weights: bool = True,
    ) -> None:
        self.current_state = seed_state
        self.pipeline = ObstructionPipeline(
            functional,
            evaluator,
            generator,
            selector,
            weights,
            validate_weights=validate_weights,
        )
        self.functional = functional
        self.evaluator = evaluator
        self.generator = generator
        self.selector = self.pipeline.selector
        self.weights = self.pipeline.weights
        self.step_index = 0
        self.trace: list[RuntimeStep] = []

    @classmethod
    def try_new(cls, seed_state, functional, evaluator, generator, weights):
        weights.validate()
        return cls(seed_state, functional, evaluator, generator, weights=weights)

    @classmethod
    def new_unchecked(cls, seed_state, functional, evaluator, generator, weights):
        return cls(
            seed_state,
            functional,
            evaluator,
            generator,
            weights=weights,
            validate_weights=False,
        )

    @classmethod
    def try_with_selector(
        cls, seed_state, functional, evaluator, generator, selector, weights
    ):
        weights.validate()
        return cls(
            seed_state,
            functional,
            evaluator,
            generator,
            selector=selector,
            weights=weights,
        )

    def get_current_state(self):
        return self.current_state

    def get_step_index(self) -> int:
        return self.step_index

    def get_trace(self) -> list[RuntimeStep]:
        return self.trace

    def step(self) -> RuntimeStep:
        result = self.pipeline.run_step(self.current_state, self.step_index)
        if result.selected is not None:
            self.current_state = result.selected.candidate.state
        self.step_index += 1
        self.trace.append(result)
        return result


__all__ = ["ObstructionRuntime", "RuntimeStep"]
