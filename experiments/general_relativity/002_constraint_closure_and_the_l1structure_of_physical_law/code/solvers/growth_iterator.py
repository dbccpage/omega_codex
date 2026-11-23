import numpy as np
from scipy.optimize import linprog
from dataclasses import dataclass
from typing import Tuple, List

try:
    from lib.poset import Poset, Extension
except ImportError:
    from poset import Poset, Extension

@dataclass
class IteratorResult:
    """Result of one iterator step."""
    final_poset: Poset
    final_section: np.ndarray
    l1_norm_history: List[float]
    augmentations: List[Extension]
    converged: bool
    steps: int

class CellGrowthIterator:
    """
    Formal Cell Growth Iterator solving the Discrete L1 Optimization Constraint
    using a Wasserstein-equivalent LinProg algorithm.
    """

    def __init__(self, tolerance: float = 1e-6, max_steps: int = 1000):
        self.tolerance = tolerance
        self.max_steps = max_steps

    def _build_lp(self, poset: Poset, admissible: List[Extension], defect: np.ndarray) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
        """
        Formulate as a linear program solving: Λ* = argmin_{Λ ∈ A} I_{P U Λ}(s)
        This corresponds to a discrete Wasserstein-1 dual formulation:
        Minimize topological extension cost (c) subject to required boundary satisfaction (A * x >= defect).
        """
        num_ext = len(admissible)
        c = np.ones(num_ext)  # Uniform L1 geometry extension cost
        
        num_edges = len(poset.edges)
        A_eq = np.zeros((num_edges, num_ext))
        b_eq = np.abs(defect)
        
        for idx, ext in enumerate(admissible):
            if ext.type == "subdivide":
                # Find the source edge experiencing tension
                e_idx = poset.edges.index(ext.source_edge)
                # Setting this extension to 1.0 absorbs 100% of the local tension 
                A_eq[e_idx, idx] = b_eq[e_idx]
                c[idx] = ext.cost

        return c, A_eq, b_eq

    def step(self, poset: Poset, section: np.ndarray) -> Tuple[Poset, np.ndarray, float, List[Extension]]:
        """
        Execute one minimal iterator step computing the optimal structure to heal tension.
        Returns:
            (augmented_poset, new_section, new_l1_norm, applied_extensions)
        """
        # 1. Compute current defect
        delta_s = poset.coboundary(section)
        l1_norm = float(np.sum(np.abs(delta_s)))

        if l1_norm < self.tolerance:
            return poset, section, l1_norm, []

        # 2. Extract allowed W1 topological mappings (extensions)
        admissible = poset.get_admissible_extensions(delta_s, self.tolerance)
        if not admissible:
            return poset, section, l1_norm, []

        # 3. Build LP matrices
        c, A_eq, b_eq = self._build_lp(poset, admissible, delta_s)
        num_ext = len(c)
        bounds = [(0, 1) for _ in range(num_ext)]

        # Solve (Using method="highs" for modern solver)
        result = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method='highs')
        
        # 4. Extract minimal mathematical extension
        if result.success:
            Lambda_star = [ext for i, ext in enumerate(admissible) if result.x[i] > 1e-3]
        else:
            # Under constraint failure, geometry inherently defaults to full expansion across tension points
            Lambda_star = admissible
            
        if not Lambda_star:
            return poset, section, l1_norm, []

        # 5. Augment poset geometry
        poset_new = poset.add_extensions(Lambda_star)
        
        # 6. Smooth section scalar to new domain
        new_section = np.zeros(poset_new.num_vertices)
        new_section[:poset.num_vertices] = section
        
        for ext in Lambda_star:
            if ext.type == "subdivide":
                u, v = ext.source_edge
                w = poset.num_vertices # The new element's explicit index appended
                new_section[w] = (section[u] + section[v]) / 2.0

        return poset_new, new_section, l1_norm, Lambda_star

    def iterate(self, poset_0: Poset, section_0: np.ndarray) -> IteratorResult:
        """
        Run to topological equilibrium (convergence).
        """
        poset = poset_0
        section = section_0
        l1_history = []
        all_augmentations = []

        for step in range(self.max_steps):
            delta_s = poset.coboundary(section)
            current_norm = float(np.sum(np.abs(delta_s)))
            l1_history.append(current_norm)
            
            if current_norm < self.tolerance:
                return IteratorResult(
                    final_poset=poset,
                    final_section=section,
                    l1_norm_history=l1_history,
                    augmentations=all_augmentations,
                    converged=True,
                    steps=step
                )
                
            poset, section, new_norm, aux = self.step(poset, section)
            all_augmentations.extend(aux)
            
            if not aux: # Break if no geometry could be instantiated
                break

        final_norm = float(np.sum(np.abs(poset.coboundary(section))))
        l1_history.append(final_norm)

        return IteratorResult(
            final_poset=poset,
            final_section=section,
            l1_norm_history=l1_history,
            augmentations=all_augmentations,
            converged=(final_norm < self.tolerance),
            steps=self.max_steps
        )

# Backward compatibility alias
AutopoeticIterator = CellGrowthIterator
