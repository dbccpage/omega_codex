"""Tests for core gaps in functional, operator algebra, abstract algebra, and lifts."""

from omega_functional import classify_exact, TriRefused
from omega_operator_algebra import RTProjection
from omega_abstract_algebra import (
    F29Element,
    F29GaloisRepresentationPacket,
    verify_f29_representation,
)
from omega_lifts import ForcedLift, verify_forced_lift


def test_classify_exact_refusal():
    # Shape mismatch should return TriRefused rather than raising DimensionMismatch
    d0 = [[1.0, 0.0], [0.0, 1.0]]
    d1 = []
    # x has 3 elements instead of 2
    res = classify_exact(d0, d1, [1.0, 2.0, 3.0])
    assert isinstance(res, TriRefused)
    assert "DimensionMismatch" in res.reason


def test_rt_projection_idempotency():
    # d0 maps R^1 -> R^2: alpha -> [alpha, alpha]
    d0 = [[1.0], [1.0]]
    proj_op = RTProjection(d0)

    # Input x = [2.0, 3.0]
    # Optimal alpha is 2.5 (minimizes L1 of [2-alpha, 3-alpha])
    # Set of optimal vertices: [ (2.0,), (3.0,) ]
    optimal_set = [(2.0,), (3.0,)]

    # Lexicographic tie break should pick (2.0,)
    p1 = proj_op.apply([2.0, 3.0], optimal_set)
    assert p1 == (0.0, 1.0)  # [2, 3] - [2, 2] = [0, 1]

    # Verify idempotency
    assert proj_op.verify_idempotency([2.0, 3.0], optimal_set) is True


def test_f29_algebra():
    # basic arithmetic modulo 29
    a = F29Element(20)
    b = F29Element(15)

    assert a + b == F29Element(6)  # (20 + 15) % 29 = 35 % 29 = 6
    assert a - b == F29Element(5)  # (20 - 15) % 29 = 5
    assert a * b == F29Element(10)  # (20 * 15) % 29 = 300 % 29 = 10

    # division
    # 20 / 15: 15 * inv(15) = 1 mod 29. inv(15) = 2 == 15 * 2 = 30 = 1 mod 29.
    # 20 * 2 = 40 = 11 mod 29.
    assert a / b == F29Element(11)


def test_f29_representation_verification():
    # trace at p=2 is 1 (Weil bound: |tr| <= 2 * sqrt(2) = 2.82)
    # trace at p=3 is -1 (signed value) => value = 28. (Weil bound: 2 * sqrt(3) = 3.46)
    valid_rep = F29GaloisRepresentationPacket({2: 1, 3: 28})
    assert verify_f29_representation(valid_rep) is True

    # Invalid trace: trace at p=2 is 10 (Weil bound 2.82)
    invalid_rep = F29GaloisRepresentationPacket({2: 10})
    res = verify_f29_representation(invalid_rep)
    assert isinstance(res, TriRefused) or "WeilBoundViolation" in str(res)


def test_forced_lift_verification():
    # Forced lift from R -> R^2: x -> (x, x^2)
    # Obstruction resolved if the second coordinate is > 5
    lift = ForcedLift(
        name="quadratic_lift",
        lift_map=lambda x: (x, x**2),
        obstruction_resolver=lambda coords: coords[1] > 5,
    )

    # state = 3. 3^2 = 9 > 5 => True
    assert verify_forced_lift(lift, 3) is True

    # state = 2. 2^2 = 4 <= 5 => Refused
    res = verify_forced_lift(lift, 2)
    assert isinstance(res, TriRefused) or "ForcedLiftFailure" in str(res)
