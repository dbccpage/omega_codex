"""Kill test: sampled finite-difference M4 is not a supremum certificate.

AuthorityEffect: None.

OMC red-team PR #1975: a 1.25 * sampled_max recipe must NOT call itself a
supremum bound on ||f^(4)||_inf when a narrow spike sits between sample nodes.
"""

from __future__ import annotations

import math

import numpy as np


def sampled_m4_estimate(f, T0: float, n: int, order: int = 4) -> float:
    """Same recipe family as exp_c025 max_f_deriv_vec (np.gradient cascade)."""
    ts = np.linspace(0.0, T0, n)
    vals = np.array([f(float(t)) for t in ts], dtype=float)
    dt = float(ts[1] - ts[0])
    g = vals
    for _ in range(order):
        g = np.gradient(g, dt)
    m = max(order * 4, 20)
    return float(np.max(np.abs(g[m:-m])))


def spiky_fourth_derivative_function(
    t_spike: float, width: float, amp: float
):
    """Smooth bump whose fourth derivative peaks near t_spike.

    Uses a scaled C^infty bump rho(u) = exp(-1/(1-u^2)) for |u|<1.
    """

    def rho(u: float) -> float:
        if abs(u) >= 1.0:
            return 0.0
        return math.exp(-1.0 / (1.0 - u * u))

    def f(t: float) -> float:
        # integrate a spike in f^{(4)} four times via a scaled bump for f itself
        # that is tall and narrow: f = amp * width^4 * rho((t-t_spike)/width)
        # (scale so fourth derivative ~ amp * rho'''' ~ large near spike)
        u = (t - t_spike) / width
        return amp * (width**4) * rho(u)

    return f


def true_peak_proxy(f, T0: float, n_dense: int = 200_000) -> float:
    """Dense finite-difference proxy for true peak of |f^(4)| (adversary grid)."""
    return sampled_m4_estimate(f, T0, n_dense, order=4)


def test_sampled_m4_underestimates_between_nodes() -> None:
    T0 = 10.0
    # coarse sample grid as in experimental M4 measurement (order of 1e3–4e4)
    n_coarse = 401
    ts = np.linspace(0.0, T0, n_coarse)
    # place spike midpoint between two interior nodes
    i = n_coarse // 2
    t_mid = 0.5 * (float(ts[i]) + float(ts[i + 1]))
    width = 0.15 * (float(ts[1]) - float(ts[0]))  # narrower than node spacing
    amp = 1e6
    f = spiky_fourth_derivative_function(t_mid, width, amp)

    m4_sample = sampled_m4_estimate(f, T0, n_coarse, order=4)
    m4_declared = 1.25 * m4_sample
    m4_true_proxy = true_peak_proxy(f, T0)

    # Adversary wins: declared envelope fails to dominate dense proxy of true peak
    assert m4_true_proxy > m4_declared, (
        f"kill test failed to expose gap: true_proxy={m4_true_proxy} "
        f"declared={m4_declared} sample={m4_sample}"
    )


def test_honest_label_is_conditional_not_certificate() -> None:
    """An exact off-grid derivative witnesses the gap without a dense proxy.

    rho(u)=exp(-1/(1-u^2))=exp(-1)*(1-u^2-u^4/2+O(u^6)),
    so the fourth derivative at the center is -12/e. Scaling by
    amp*width^4 leaves the exact fourth derivative -12*amp/e.
    """
    T0, n, amp = 10.0, 401, 1e6
    nodes = np.linspace(0, T0, n)
    midpoint = float((nodes[200] + nodes[201]) / 2)
    width = float(nodes[1] - nodes[0]) * 0.15
    f = spiky_fourth_derivative_function(midpoint, width, amp)
    assert all(f(float(t)) == 0 for t in nodes)
    estimated_supremum = 1.25 * sampled_m4_estimate(f, T0, n)
    exact_derivative_magnitude_at_center = 12 * amp / math.e
    assert estimated_supremum == 0
    assert exact_derivative_magnitude_at_center > estimated_supremum
