from typing import Optional


class EverettNodeId:
    def __init__(self, val: str):
        self.val = str(val)

    def __str__(self):
        return self.val

    def __repr__(self):
        return f"EverettNodeId('{self.val}')"

    def __eq__(self, other):
        if isinstance(other, EverettNodeId):
            return self.val == other.val
        return self.val == str(other)

    def __hash__(self):
        return hash(self.val)


class EverettNode:
    def __init__(
        self,
        id_val,
        amplitude: float,
        configuration_sign_field: list,
        child_indices: Optional[list] = None,
    ):
        self.id = (
            EverettNodeId(id_val) if not isinstance(id_val, EverettNodeId) else id_val
        )
        self.amplitude = float(amplitude)
        self.configuration_sign_field = [int(x) for x in configuration_sign_field]
        self.child_indices = list(child_indices) if child_indices is not None else []


class EverettArena:
    def __init__(self, nodes: Optional[list] = None):
        self.nodes = list(nodes) if nodes is not None else []


class ManyWorldsDAG:
    support_grade: str = "ToyDiagnosticOnly"
    authority_effect: str = "None"

    def __init__(self, arena: EverettArena, root_index: int):
        self.arena = arena
        self.root_index = root_index
        self.support_grade = "ToyDiagnosticOnly"
        self.authority_effect = "None"

    def to_dict(self) -> dict:
        return {
            "support_grade": self.support_grade,
            "authority_effect": self.authority_effect,
            "root_index": self.root_index,
            "node_count": len(self.arena.nodes),
        }

    @classmethod
    def new_root(cls, id_val: str, amplitude: float, sign_field: list):
        root = EverettNode(
            id_val=id_val,
            amplitude=amplitude,
            configuration_sign_field=sign_field,
            child_indices=[],
        )
        arena = EverettArena(nodes=[root])
        return cls(arena, 0)
