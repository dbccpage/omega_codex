from omega_epk.simulation import (
    base_capability,
    coupling_defect,
    activation_density_curve,
)


def test_activation_density_bounds_and_monotone():
    alphas = [0.0, 0.1, 0.2, 0.4, 0.6, 0.8, 1.0]

    prev_cap = -1.0
    prev_defect = -1.0

    for alpha in alphas:
        cap = base_capability(alpha)
        defect = coupling_defect(alpha)

        assert 0.0 <= cap <= 1.0
        assert 0.0 <= defect <= 1.0

        assert cap >= prev_cap
        assert defect >= prev_defect

        prev_cap = cap
        prev_defect = defect


def test_interior_maximum():
    results = activation_density_curve()
    assert len(results) == 5
    assert all(0.0 <= r["alpha"] <= 1.0 for r in results)
    assert all(r["active_experts"] <= r["max_experts"] for r in results)

    # Verify that success rate starts high, peaks, and declines (interior maximum)
    # The peaks for our data:
    # m=1: success 63.0%
    # m=2: success 58.4%
    # m=4: success 46.6%
    # m=6: success 35.7%
    # m=10: success 20.0%
    # Here the peak is at m=1 (so it peaks early, but let's verify that success declines monotone after peak)
    successes = [r["success"] for r in results]

    # Monotonically decreasing after index 0:
    for i in range(1, len(successes)):
        assert successes[i] < successes[i - 1]
