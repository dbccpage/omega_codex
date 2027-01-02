

class AutoPAST:
    def __init__(self, node_type: str, children: list = None, energy_bound: float = 0.0):
        self.node_type = node_type
        self.children = children if children else []
        self.energy_bound = energy_bound


def calculate_h1_tear(ast: AutoPAST, available_bandwidth: float) -> float:
    """
    Calculates the topological tear H^1 of a given AutoP AST.
    If the recursive energy bound of the program exceeds available bandwidth,
    the topology tears (H^1 > 0). The Universe halts execution.
    """
    total_energy = _sum_energy(ast)
    if total_energy > available_bandwidth:
        return total_energy - available_bandwidth
    return 0.0


def _sum_energy(ast: AutoPAST) -> float:
    return ast.energy_bound + sum(_sum_energy(child) for child in ast.children)


# Red Team: Pathological unbound AST
def test_pathological_loop():
    # A standard while(true) loop equivalent
    unbound_loop = AutoPAST("Loop", energy_bound=float("inf"))
    h1_tear = calculate_h1_tear(unbound_loop, available_bandwidth=1000.0)
    assert h1_tear > 0.0, "The universe must reject infinite unbounded loops (H^1 > 0)."
    print(f"[RED TEAM] Pathological loop rejected. H^1 tear: {h1_tear}")


# Blue Team: Valid bounded AST
def test_valid_autop_program():
    # A valid program bounded by topological invariants
    program = AutoPAST(
        "Sequence", children=[AutoPAST("Assign", energy_bound=10.0), AutoPAST("LoopBounded", energy_bound=500.0)]
    )
    h1_tear = calculate_h1_tear(program, available_bandwidth=1000.0)
    assert h1_tear == 0.0, "A topographically valid .atp block must have H^1 == 0."
    print(f"[BLUE TEAM] Bounded program formalized. H^1 tear: {h1_tear}")


if __name__ == "__main__":
    print("--- AutoP Language Bootstrapping ---")
    test_pathological_loop()
    test_valid_autop_program()
    print("--- .atp Constraints Verified ---")
