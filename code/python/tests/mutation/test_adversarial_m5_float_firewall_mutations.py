"""Mutation test: Adversarial float and boolean injection across M5 functions.

AuthorityEffect: None; strict float/bool firewall enforcement.
"""

from fractions import Fraction
import pytest

from wdp.core import GaussianRational, RefusalCode
from wdp.quantum_supplements import (
    compute_helstrom_bound,
    pythagorean_unitary_2x2,
    evaluate_born_difference,
    verify_davis_kahan_bound,
)
from wdp.genesis_bridges import (
    scale_factor_difference,
    evaluate_future_horizon_compression,
)
from wdp.standalone_calculi import (
    solve_exact_primal_dual_lp,
    route_packet,
)


def test_float_injection_rejected():
    one = GaussianRational.from_parts(1, 0)
    zero = GaussianRational.from_parts(0, 0)
    rho = ((one, zero), (zero, zero))

    # Float prior in helstrom
    res = compute_helstrom_bound(rho, rho, 0.5)
    assert not res.is_ok
    assert res.code == RefusalCode.INVALID_INPUT

    # Float in pythagorean unitary
    res_py = pythagorean_unitary_2x2(3.0, 4, 5)
    assert not res_py.is_ok
    assert res_py.code == RefusalCode.INVALID_INPUT

    # Float in scale factor difference
    res_scale = scale_factor_difference([1.0, 2.0], [0], [1])
    assert not res_scale.is_ok
    assert res_scale.code == RefusalCode.INVALID_INPUT

    # Float in horizon compression
    res_hor = evaluate_future_horizon_compression([1.0], h=1)
    assert not res_hor.is_ok
    assert res_hor.code == RefusalCode.INVALID_INPUT

    # Float in LP solver
    res_lp = solve_exact_primal_dual_lp([1.0], [[1.0]], [1.0])
    assert not res_lp.is_ok
    assert res_lp.code == RefusalCode.INVALID_INPUT


def test_bool_injection_rejected():
    # Boolean in numeric roles
    res_py = pythagorean_unitary_2x2(True, 4, 5)
    assert not res_py.is_ok
    assert res_py.code == RefusalCode.INVALID_INPUT

    res_hor = evaluate_future_horizon_compression([True], h=1)
    assert not res_hor.is_ok
    assert res_hor.code == RefusalCode.INVALID_INPUT
