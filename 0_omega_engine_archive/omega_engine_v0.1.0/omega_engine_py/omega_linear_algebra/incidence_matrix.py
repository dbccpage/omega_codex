import numpy as np
from .basic_matrix import BasicMatrix, MatrixError


class IncidenceMatrixError(Exception):
    pass


class EdgeIndexOutOfBounds(IncidenceMatrixError):
    def __init__(self, edge_index, source_node, target_node, num_nodes):
        super().__init__(
            f"edge index out of bounds at edge {edge_index}: "
            f"({source_node}, {target_node}), num_nodes={num_nodes}"
        )


class SelfLoop(IncidenceMatrixError):
    def __init__(self, edge_index, node):
        super().__init__(f"self-loop at edge {edge_index}: node={node}")


def incidence_matrix(num_nodes: int, edges: list) -> BasicMatrix:
    try:
        matrix = BasicMatrix.zero(len(edges), num_nodes, zero_val=0)
    except MatrixError as e:
        raise IncidenceMatrixError(str(e))

    for row, (source, target) in enumerate(edges):
        if source >= num_nodes or target >= num_nodes:
            raise EdgeIndexOutOfBounds(row, source, target, num_nodes)

        if source == target:
            raise SelfLoop(row, source)

        try:
            matrix.set(row, source, -1)
            matrix.set(row, target, 1)
        except MatrixError as e:
            raise IncidenceMatrixError(str(e))

    return matrix


def incidence_matrix_dmatrix(num_nodes: int, edges: list) -> np.ndarray:
    bm = incidence_matrix(num_nodes, edges)
    # Return as 2D numpy array
    arr = np.zeros((bm.rows(), bm.cols()), dtype=int)
    for r in range(bm.rows()):
        for c in range(bm.cols()):
            arr[r, c] = bm.get(r, c)
    return arr
