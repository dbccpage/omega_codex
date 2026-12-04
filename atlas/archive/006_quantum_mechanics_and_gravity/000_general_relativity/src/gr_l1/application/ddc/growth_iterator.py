"""Cell Growth Iterator solving discrete L1 extension optimization.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import List, Tuple

import numpy as np
from scipy.optimize import linprog

from gr_l1.domain.geometry.poset import Extension, Poset


@dataclass
class IteratorResult:
    """Result of one iterator run."""

    final_poset: Poset
    final_section: np.ndarray
    l1_norm_history: List[float]
    augmentations: List[Extension]
    converged: bool
    steps: int

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other) or not isinstance(other, IteratorResult):
            return False
        return (
            self.final_poset == other.final_poset
            and np.array_equal(self.final_section, other.final_section)
            and self.l1_norm_history == other.l1_norm_history
            and self.augmentations == other.augmentations
            and self.converged == other.converged
            and self.steps == other.steps
        )


class CellGrowthIterator:
    """Cell Growth Iterator for discrete L1 optimization over poset subdivisions."""

    def __init__(self, tolerance: float = 1e-6, max_steps: int = 1000) -> None:
        self.tolerance = tolerance
        self.max_steps = max_steps

    def _build_lp(
        self, poset: Poset, admissible: List[Extension], defect: np.ndarray
    ) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """Formulate extension selection as a linear program."""
        num_ext = len(admissible)
        c = np.ones(num_ext)
        num_edges = len(poset.edges)
        a_eq = np.zeros((num_edges, num_ext))
        b_eq = np.abs(defect)

        for idx, ext in enumerate(admissible):
            if ext.type == "subdivide":
                e_idx = poset.edges.index(ext.source_edge)
                a_eq[e_idx, idx] = b_eq[e_idx]
                c[idx] = ext.cost

        return c, a_eq, b_eq

    def step(
        self, poset: Poset, section: np.ndarray
    ) -> Tuple[Poset, np.ndarray, float, List[Extension]]:
        """Execute one minimal iterator step."""
        delta_s = poset.coboundary(section)
        l1_norm = float(np.sum(np.abs(delta_s)))
        if l1_norm < self.tolerance:
            return poset, section, l1_norm, []

        admissible = poset.get_admissible_extensions(delta_s, self.tolerance)
        if not admissible:
            return poset, section, l1_norm, []

        c, a_eq, b_eq = self._build_lp(poset, admissible, delta_s)
        bounds = [(0, 1) for _ in range(len(c))]
        result = linprog(c, A_eq=a_eq, b_eq=b_eq, bounds=bounds, method="highs")

        if result.success and result.x is not None:
            lambda_star = [
                ext for i, ext in enumerate(admissible) if result.x[i] > 1e-3
            ]
        else:
            lambda_star = admissible

        if not lambda_star:
            return poset, section, l1_norm, []

        poset_new = poset.add_extensions(lambda_star)
        new_section = np.zeros(poset_new.num_vertices)
        new_section[: poset.num_vertices] = section

        w = poset.num_vertices
        for ext in lambda_star:
            if ext.type == "subdivide":
                u, v = ext.source_edge
                new_section[w] = (section[u] + section[v]) / 2.0
                w += len(ext.new_vertices)

        l1_norm_new = float(np.sum(np.abs(poset_new.coboundary(new_section))))
        return poset_new, new_section, l1_norm_new, lambda_star

    def iterate(self, poset_0: Poset, section_0: np.ndarray) -> IteratorResult:
        """Run until topological equilibrium or step bound."""
        poset = poset_0
        section = section_0
        l1_history: List[float] = []
        all_augmentations: List[Extension] = []
        steps_executed = 0

        for step in range(self.max_steps):
            current_norm = float(np.sum(np.abs(poset.coboundary(section))))
            l1_history.append(current_norm)
            if current_norm < self.tolerance:
                return IteratorResult(
                    final_poset=poset,
                    final_section=section,
                    l1_norm_history=l1_history,
                    augmentations=all_augmentations,
                    converged=True,
                    steps=step,
                )

            poset, section, new_norm, aux = self.step(poset, section)
            steps_executed = step + 1
            all_augmentations.extend(aux)
            if (
                not aux
                or poset.num_vertices >= 200
                or (step > 0 and abs(new_norm - current_norm) < self.tolerance)
            ):
                break

        final_norm = float(np.sum(np.abs(poset.coboundary(section))))
        l1_history.append(final_norm)
        return IteratorResult(
            final_poset=poset,
            final_section=section,
            l1_norm_history=l1_history,
            augmentations=all_augmentations,
            converged=(final_norm < self.tolerance),
            steps=steps_executed,
        )


AutopoeticIterator = CellGrowthIterator

__all__ = ["AutopoeticIterator", "CellGrowthIterator", "IteratorResult"]
