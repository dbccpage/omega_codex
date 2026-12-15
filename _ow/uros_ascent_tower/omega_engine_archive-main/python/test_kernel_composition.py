from omega_epk.fixtures import (
    exact_composition_fixture,
)
from omega_kernels.evaluated_path import (
    segment_kernel,
    composed_kernel,
    compose_kernels,
)


def test_kernel_composition_exact():
    # Load exact composition fixture
    segments_a_to_b, segments_b_to_c, composed_paths, boundary_ids = (
        exact_composition_fixture()
    )

    beta = 1.0

    # Compute kernels
    z_ba = segment_kernel(segments_a_to_b, beta)  # Omega(S_a, B)
    z_cb = segment_kernel(segments_b_to_c, beta)  # Omega(B, S_c)

    # Compose left and right kernels over the boundary slice.
    # In composition notation (z_right o z_left), the boundary-to-target kernel (z_right)
    # is passed as "left", and the source-to-boundary kernel (z_left) is passed as "right".
    z_composed_est = compose_kernels(left=z_cb, right=z_ba, boundary_ids=boundary_ids)

    # Compute the actual composed kernel
    z_composed_act = composed_kernel(composed_paths, beta)

    key = ("S_a", "S_c")
    assert key in z_composed_act
    assert key in z_composed_est

    # Let's check calculations manually:
    # Z(S_b1|S_a) = e^{-1 * 1.0} = e^{-1.0}
    # Z(S_b2|S_a) = 0.0 (eval_pass is False)
    # Z(S_c|S_b1) = e^{-1 * 2.0} = e^{-2.0}
    # Z(S_c|S_b2) = e^{-1 * 1.0} = e^{-1.0}
    #
    # Estimated: Z(S_c|S_b1)*Z(S_b1|S_a) + Z(S_c|S_b2)*Z(S_b2|S_a)
    # = e^{-2.0} * e^{-1.0} + e^{-1.0} * 0.0 = e^{-3.0}
    #
    # Actual:
    # path 1: S_a -> S_b1 -> S_c: cost 3.0, global True -> e^{-3.0}
    # path 2: S_a -> S_b2 -> S_c: cost 2.5, global False -> 0.0
    # Total = e^{-3.0}
    #
    # They should match exactly.
    assert abs(z_composed_act[key] - z_composed_est[key]) < 1e-12
