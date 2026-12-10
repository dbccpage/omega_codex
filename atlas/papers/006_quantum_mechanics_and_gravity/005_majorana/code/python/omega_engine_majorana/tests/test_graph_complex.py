# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Jeremy H. Carroll

import unittest

from omega_engine_majorana.engines.terminalizer import terminalize
from omega_engine_majorana.complexes.graph_complex import (
    get_triangle_complex,
    get_plaquette_complex,
    get_prism_complex,
)


class TestGraphComplex(unittest.TestCase):
    def test_graph_to_complex_toy_graphs(self):
        # Triangle graph
        tri = get_triangle_complex()
        self.assertEqual(tri.num_vertices, 3)
        self.assertEqual(tri.num_edges, 3)
        self.assertEqual(tri.num_faces, 1)

        # Plaquette grid
        grid = get_plaquette_complex()
        self.assertEqual(grid.num_vertices, 4)
        self.assertEqual(grid.num_edges, 4)
        self.assertEqual(grid.num_faces, 1)

        # Prism cell complex
        prism = get_prism_complex()
        self.assertEqual(prism.num_vertices, 6)
        self.assertEqual(prism.num_edges, 9)
        self.assertEqual(prism.num_faces, 5)

    def test_graph_complex_terminalizer(self):
        tri = get_triangle_complex()

        # Exact mismatch (a loop mismatch - which is in im(D0) for triangle loop boundary of vertices)
        carrier_exact = tri.create_carrier([1, 1, 0])
        res_exact = terminalize(carrier_exact.D0, carrier_exact.D1, carrier_exact.residual)
        self.assertEqual(res_exact["terminal_status"], "Exact")

        # Open obstruction (fails D1 * r = 0)
        # For example, mismatching only 1 edge [1, 0, 0]
        carrier_open = tri.create_carrier([1, 0, 0])
        res_open = terminalize(carrier_open.D0, carrier_open.D1, carrier_open.residual)
        self.assertEqual(res_open["terminal_status"], "OpenObstruction")


if __name__ == "__main__":
    unittest.main()


def test_adapter_counts_incidences_mod_two_and_keeps_empty_faces():
    from omega_engine_majorana.adapters.graph_to_complex import GraphToComplexAdapter

    pair = GraphToComplexAdapter(["u", "v"], [(0, 1)], [])
    assert pair.D1.shape() == (0, 1)
    assert pair.create_carrier([1]).C2_dim == 0
    folded = GraphToComplexAdapter(["u"], [(0, 0)], [[0, 0]])
    assert folded.D0.data == folded.D1.data == [[0]]


def test_missing_or_malformed_trace_cannot_certify_a_zero_record():
    from omega_engine_majorana.engines.trace import process_trace

    base = {"declared_parity_checks": [[0, 1], [1, 2]], "shots": [0, 0]}
    assert process_trace(base)["terminal_status"] == "Exact"
    for patch in ({"shots": []}, {"shots": [0]}, {"shots": [0, 2]}, {"shot_checks": [0]},
                  {"shot_checks": [0, 2]}, {"readout_policy": "unknown"},
                  {"readout_policy": "declared_window"}, {"declared_window": [1, 1]},
                  {"declared_window": [0, 3]}, {"readout_policy": "threshold", "threshold": 2}):
        assert process_trace(base | patch)["terminal_status"] == "RepresentationInvalid", patch

def test_chain_and_graph_adapter_agree_on_a_retraced_edge():
    from omega_engine_majorana.adapters.graph_to_complex import GraphToComplexAdapter
    from omega_engine_majorana.arithmos.linear_algebra.proof import ProvenanceKind, TheoremId, TheoremProvenance
    from omega_engine_majorana.complexes.chain_complex import GF2ChainComplex
    from omega_engine_majorana.complexes.finite_directed_graph import DirectedGraphBuilder

    origin = TheoremProvenance(kind=ProvenanceKind.FOUNDATION, theorem_id=TheoremId("folded-face"))
    graph = DirectedGraphBuilder.from_named(nodes=["u", "v"], named_edges=[("u", "v")], provenance=origin)
    chain = GF2ChainComplex(graph, ((0, 0),)).to_cochain()
    adapter = GraphToComplexAdapter.from_finite_directed_graph(graph, [[0, 0]])
    assert chain.d0.data == adapter.D0.data
    assert chain.d1.data == adapter.D1.data == [[0]]
