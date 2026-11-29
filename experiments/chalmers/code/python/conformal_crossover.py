"""Replay the finite crossover comparison on the shared pair of track reports."""

from fractions import Fraction
from itertools import permutations, product
import json
from pathlib import Path

from gr_l1.domain.regge.conformal_descent import ConformalEdgeTable
from gr_l1.domain.result import Ok

FIXTURE = Path(__file__).resolve().parents[2] / "evidence" / "conformal_crossover_fixture.json"


def transport_table(edges, matching):
    return {tuple(sorted((matching[u], matching[v]))): value for (u, v), value in edges.items()}


def decode(source_data, source_calibration, target_calibration):
    return source_data ^ source_calibration ^ target_calibration


def replay():
    fixture = json.loads(FIXTURE.read_text())
    edges = {(u, v): Fraction(value) for u, v, value in fixture["edge_squares"]}
    source_result = ConformalEdgeTable.from_edge_squares(edges)
    assert isinstance(source_result, Ok)
    source = source_result.value
    target_result = source.rescale(Fraction(*fixture["target_scale"]))
    assert isinstance(target_result, Ok)
    target = target_result.value
    source_report = source.canonical_representative().to_dict()
    target_report = target.canonical_representative().to_dict()
    assert source.causal_cones() == target.causal_cones()
    assert source.to_dict() != target.to_dict()

    # Port roles and the calibration-to-data links are retained by each report.
    matchings = [
        p for p in permutations(range(4))
        if all(i // 2 == p[i] // 2 for i in range(4))
        and all(p[i ^ 2] == p[i] ^ 2 for i in range(4))
        and transport_table(source_report, p) == target_report
    ]
    assert [list(p) for p in matchings] == fixture["matchings"]
    data = fixture["source_data_port"]
    calibration = fixture["source_calibration_port"]
    delivered = [p[data] for p in matchings]
    anchors = [p[calibration] for p in matchings]
    assert delivered == fixture["delivered_ports"] and len(set(delivered)) == 2
    assert anchors == fixture["calibration_ports"]
    assert [decode(data, calibration, anchor) for anchor in anchors] == delivered

    # Independently rename both sides. Reordering the report moves its links too.
    for p, (source_rename, target_rename) in product(matchings, product(range(2), repeat=2)):
        renamed = tuple(p[i ^ source_rename] ^ target_rename for i in range(4))
        assert transport_table(source_report, renamed) == target_report
        assert decode(data ^ source_rename, calibration ^ source_rename,
                      renamed[calibration ^ source_rename]) == p[data] ^ target_rename

    # Erase the calibration and both possible deliveries return to the same fibre.
    assert len({p[data] for p in matchings}) == 2
    return {"matchings": len(matchings), "delivered_ports": delivered, "calibrated_ports": anchors}


if __name__ == "__main__":
    print(json.dumps(replay(), sort_keys=True))
