"""Discrete momentum balance, graph balance, symplectic area-preserving flows, and Noether checks."""

from dataclasses import dataclass
from fractions import Fraction
import math
from typing import Sequence, Tuple

from .u0_comparison import _require_exact_rational


def _vec_fraction(values: Sequence[int | Fraction], label: str) -> Tuple[Fraction, ...]:
    return tuple(_require_exact_rational(v, f"{label}[{i}]") for i, v in enumerate(values))


@dataclass(frozen=True)
class QuadraticEdgeAction:
    """Action sum_{k=0}^{n-1} c_k * (q_{k+1} - q_k)^2 with exact rational derivatives."""

    couplings: Tuple[Fraction, ...]

    @classmethod
    def from_rationals(cls, couplings: Sequence[int | Fraction]) -> "QuadraticEdgeAction":
        return cls(couplings=_vec_fraction(couplings, "couplings"))

    def total_action(self, path: Sequence[int | Fraction]) -> Fraction:
        """Compute A(q) = sum_{k=0}^{n-1} c_k (q_{k+1} - q_k)^2."""
        q = _vec_fraction(path, "path")
        if len(q) != len(self.couplings) + 1:
            raise ValueError("path length must equal len(couplings) + 1")
        return sum(self.couplings[k] * (q[k + 1] - q[k]) ** 2 for k in range(len(self.couplings)))

    def interior_residuals(self, path: Sequence[int | Fraction]) -> Tuple[Fraction, ...]:
        """Compute r_k = d_2 K_{k-1}(q_{k-1}, q_k) + d_1 K_k(q_k, q_{k+1}) for 1 <= k <= n-1."""
        q = _vec_fraction(path, "path")
        if len(q) != len(self.couplings) + 1:
            raise ValueError("path length must equal len(couplings) + 1")
        residuals = []
        for k in range(1, len(q) - 1):
            p_in = 2 * self.couplings[k - 1] * (q[k] - q[k - 1])
            p_out = 2 * self.couplings[k] * (q[k + 1] - q[k])
            residuals.append(p_in - p_out)
        return tuple(residuals)

    def discrete_momenta(self, path: Sequence[int | Fraction]) -> Tuple[Tuple[Fraction, Fraction], ...]:
        """Return (p_k^in, p_k^out) pairs at each interior vertex."""
        q = _vec_fraction(path, "path")
        if len(q) != len(self.couplings) + 1:
            raise ValueError("path length must equal len(couplings) + 1")
        pairs = []
        for k in range(1, len(q) - 1):
            p_in = 2 * self.couplings[k - 1] * (q[k] - q[k - 1])
            p_out = 2 * self.couplings[k] * (q[k + 1] - q[k])
            pairs.append((p_in, p_out))
        return tuple(pairs)

    def first_variation(self, path: Sequence[int | Fraction], variation: Sequence[int | Fraction]) -> Fraction:
        """Compute linear eps-coefficient of A(q + eps*v) - A(q) with fixed endpoints v_0 = v_n = 0."""
        q = _vec_fraction(path, "path")
        v = _vec_fraction(variation, "variation")
        if len(v) != len(q):
            raise ValueError("variation length must equal path length")
        if v[0] != 0 or v[-1] != 0:
            raise ValueError("fixed-endpoint variations require v_0 = v_n = 0")
        residuals = self.interior_residuals(q)
        return sum(residuals[k - 1] * v[k] for k in range(1, len(q) - 1))


def check_discrete_momentum_balance() -> dict[str, object]:
    """Verify DYN-02: stationarity <=> p_k^in = p_k^out at every interior node."""
    action = QuadraticEdgeAction.from_rationals([1, 2, 1])
    # For couplings (1, 2, 1) and endpoints q_0 = 0, q_3 = 5:
    # q_1 - q_0 = 2(q_2 - q_1), 2(q_2 - q_1) = q_3 - q_2 => steps (2, 1, 2) => q = (0, 2, 3, 5).
    stationary_q = (Fraction(0), Fraction(2), Fraction(3), Fraction(5))
    momenta = action.discrete_momenta(stationary_q)
    residuals = action.interior_residuals(stationary_q)
    for p_in, p_out in momenta:
        if p_in != p_out:
            raise ValueError("expected p_k^in == p_k^out on stationary path")
    if any(r != 0 for r in residuals):
        raise ValueError("expected zero interior residuals on stationary path")
    # Perturbed path fails balance:
    perturbed_q = (Fraction(0), Fraction(1), Fraction(3), Fraction(5))
    if all(r == 0 for r in action.interior_residuals(perturbed_q)):
        raise ValueError("expected nonzero residual on perturbed path")
    return {
        "stationary_path": stationary_q,
        "momenta_pairs": momenta,
        "stationary_residuals": residuals,
        "perturbed_residuals": action.interior_residuals(perturbed_q),
    }


def check_graph_balance_and_repair_invariance() -> dict[str, object]:
    """Verify math_sheet_v5 rows 4-5: z_{k+1} = z_k + d0^T j_k and <A + d0 lam, gamma> = <A, gamma>."""
    # Oriented triangle: edges 0->1, 1->2, 2->0.
    # Coboundary matrix d0 (3 edges x 3 vertices): (d0 f)_e = f_{head(e)} - f_{tail(e)}.
    d0 = (
        (Fraction(-1), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(-1), Fraction(1)),
        (Fraction(1), Fraction(0), Fraction(-1)),
    )
    # Row 4 scalar redistribution example: (3, 1, 0) -> (2, 2, 0) via flux j = (1, 0, 0).
    z_0 = (Fraction(3), Fraction(1), Fraction(0))
    flux = (Fraction(1), Fraction(0), Fraction(0))
    # (d0^T flux)_v = sum_e d0[e][v] * flux[e].
    d0_t_flux = tuple(sum(d0[e][v] * flux[e] for e in range(3)) for v in range(3))
    z_1 = tuple(z_0[v] + d0_t_flux[v] for v in range(3))
    if z_1 != (Fraction(2), Fraction(2), Fraction(0)):
        raise ValueError(f"unexpected redistributed state: {z_1}")
    if sum(z_0) != sum(z_1):
        raise ValueError("vertex sum not preserved by d0^T j_k")

    # Closed cycle gamma = (1, 1, 1) satisfies d0^T gamma = 0 (since sum over edges in cycle of d0 f = 0).
    gamma = (Fraction(1), Fraction(1), Fraction(1))
    a_field = (Fraction(2), Fraction(-1), Fraction(4))
    lam = (Fraction(5), Fraction(-3), Fraction(7))
    repaired = tuple(a_field[e] + sum(d0[e][v] * lam[v] for v in range(3)) for e in range(3))
    circ_before = sum(a_field[e] * gamma[e] for e in range(3))
    circ_after = sum(repaired[e] * gamma[e] for e in range(3))
    if circ_before != circ_after:
        raise ValueError("cycle pairing failed gauge/repair invariance")

    return {
        "z_0": z_0,
        "z_1": z_1,
        "total_vertex_charge": sum(z_1),
        "circulation_before": circ_before,
        "circulation_after": circ_after,
    }


def check_stationary_non_minimum_action_shift() -> dict[str, object]:
    """Verify DYN-07: K(a,b) = (b-a)^2 at (0,0,0) has zero first variation yet action shift 2s^2 = 2."""
    action = QuadraticEdgeAction.from_rationals([1, 1])
    base = (Fraction(0), Fraction(0), Fraction(0))
    var = (Fraction(0), Fraction(1), Fraction(0))
    first_var = action.first_variation(base, var)
    shifted = (Fraction(0), Fraction(1), Fraction(0))
    action_shift = action.total_action(shifted) - action.total_action(base)
    if first_var != 0 or action_shift != 2:
        raise ValueError("unexpected action shift witness")
    return {"first_variation": first_var, "shift_at_s_1": action_shift}


def check_restricted_variation_counterexample() -> dict[str, object]:
    """Verify DYN-07: residual (1, 0) vanishes on restricted variations (0, v) yet is nonzero."""
    residual = (Fraction(1), Fraction(0))
    restricted_dir = (Fraction(0), Fraction(5))
    restricted_dot = residual[0] * restricted_dir[0] + residual[1] * restricted_dir[1]
    full_dir = (Fraction(1), Fraction(0))
    full_dot = residual[0] * full_dir[0] + residual[1] * full_dir[1]
    if restricted_dot != 0 or full_dot == 0:
        raise ValueError("restricted variation witness failed")
    return {
        "residual": residual,
        "restricted_dot": restricted_dot,
        "unrestricted_dot": full_dot,
    }


@dataclass(frozen=True)
class SymplecticPlaneFlow:
    """Planar vector field X(q,p) = (a*q + b*p, c*q + d*p) checked against omega = dq ^ dp."""

    a: Fraction
    b: Fraction
    c: Fraction
    d: Fraction

    @classmethod
    def from_matrix(cls, a: int | Fraction, b: int | Fraction, c: int | Fraction, d: int | Fraction) -> "SymplecticPlaneFlow":
        return cls(
            a=_require_exact_rational(a, "a"),
            b=_require_exact_rational(b, "b"),
            c=_require_exact_rational(c, "c"),
            d=_require_exact_rational(d, "d"),
        )

    def divergence(self) -> Fraction:
        """Compute du/dq + dv/dp = a + d."""
        return self.a + self.d

    def is_area_preserving(self) -> bool:
        """For linear planar flow, du/dq + dv/dp = 0 iff alpha = u dp - v dq is closed."""
        return self.divergence() == 0

    def local_quadratic_hamiltonian(self, q: Fraction, p: Fraction) -> Fraction | None:
        """Return H(q,p) such that qdot = H_p = u, pdot = -H_q = v when closed; else None."""
        if not self.is_area_preserving():
            return None
        # u = a*q + b*p = H_p, v = c*q + d*p = -H_q (with d = -a):
        # H(q,p) = (b/2) p^2 + a q p - (c/2) q^2.
        return Fraction(1, 2) * self.b * p * p + self.a * q * p - Fraction(1, 2) * self.c * q * q

    def area_two_form(self, u_vec: Tuple[Fraction, Fraction], v_vec: Tuple[Fraction, Fraction]) -> Fraction:
        """Evaluate omega(u, v) = u_q v_p - u_p v_q."""
        return u_vec[0] * v_vec[1] - u_vec[1] * v_vec[0]


def check_euler_vs_symplectic_step() -> dict[str, object]:
    """Verify DYN-04: area-preserving harmonic oscillator & shears vs explicit Euler area/energy blow-up."""
    osc = SymplecticPlaneFlow.from_matrix(0, 1, -1, 0)
    if not osc.is_area_preserving():
        raise ValueError("harmonic oscillator must have zero divergence")
    # Math sheet v5 row 6 shear check: two triangles of area 5.4 under shear (q, p) -> (q + s*p, p).
    p1 = (Fraction(3), Fraction(0))
    p2 = (Fraction(0), Fraction(18, 5))
    area0 = osc.area_two_form(p1, p2)  # 3 * 3.6 = 10.8 (two triangles = 5.4 each -> parallelogram 10.8)
    shear_s = Fraction(2, 3)
    s_p1 = (p1[0] + shear_s * p1[1], p1[1])
    s_p2 = (p2[0] + shear_s * p2[1], p2[1])
    area_sheared = osc.area_two_form(s_p1, s_p2)
    if area0 != Fraction(54, 5) or area_sheared != area0:
        raise ValueError("shear failed to preserve area 10.8 (two 5.4 triangles)")

    # Exact midpoint / Cayley rational step for H = (q^2 + p^2)/2:
    # (I + (h/2) X) z_{n+1} = (I - (h/2) X) z_n -> with h = 1/2, rotation (15/17, 8/17) or h = 1 -> (3/5, 4/5)!
    # Note: for X = [[0, 1], [-1, 0]], (I - (h/2)X)^{-1} (I + (h/2)X) at h = 1 gives [[3/5, 4/5], [-4/5, 3/5]].
    q0, p0 = Fraction(21, 10), Fraction(12, 10)  # math_sheet_v5 row 7: (2.1, 1.2)
    h0 = osc.local_quadratic_hamiltonian(q0, p0)
    # Rational symplectic Cayley step (det = 1, preserves H exactly):
    q_cayley = Fraction(3, 5) * q0 + Fraction(4, 5) * p0
    p_cayley = Fraction(-4, 5) * q0 + Fraction(3, 5) * p0
    h_cayley = osc.local_quadratic_hamiltonian(q_cayley, p_cayley)
    if h_cayley != h0:
        raise ValueError("Cayley symplectic step failed exact energy preservation")

    # Explicit Euler step with h = 1: (q + p, p - q) has det = 2, scales area by 2 and H by 2.
    q_euler = q0 + p0
    p_euler = p0 - q0
    h_euler = osc.local_quadratic_hamiltonian(q_euler, p_euler)
    if h_euler == h0 or h_euler != 2 * h0:
        raise ValueError("explicit Euler negative control failed to inflate energy/area")

    # Continuous exact rotation check (from math_sheet_v5 row 7, t = 0.5 and t = 1.0):
    t = 0.5
    qt = float(q0) * math.cos(t) + float(p0) * math.sin(t)
    pt = float(p0) * math.cos(t) - float(q0) * math.sin(t)
    if abs((qt * qt + pt * pt) / 2.0 - float(h0)) > 1e-12:
        raise ValueError("continuous rotation failed energy check")

    # Non-skew (dissipative) linear vector field negative control:
    dissipative = SymplecticPlaneFlow.from_matrix(-1, 1, -1, 0)
    if dissipative.is_area_preserving() or dissipative.local_quadratic_hamiltonian(q0, p0) is not None:
        raise ValueError("dissipative vector field must not admit a local Hamiltonian")

    return {
        "parallelogram_area": area0,
        "triangle_area": area0 / 2,
        "h0": h0,
        "h_cayley": h_cayley,
        "h_euler": h_euler,
        "dissipative_divergence": dissipative.divergence(),
    }


def check_free_particle_noether(
    q0: Fraction = Fraction(2),
    p0: Fraction = Fraction(13, 20),
    shift_a: Fraction = Fraction(3, 2),
    dt: Fraction = Fraction(1),
) -> dict[str, object]:
    """Verify DYN-05 (math_sheet_v5 rows 8-9): Phi_t(q, p) = (q + t p, p) commutes with T_a."""
    # Start at (2, 0.65), a = 1.5, t = 1 -> (4.15, 0.65) in both orderings.
    def phi(state: Tuple[Fraction, Fraction], time: Fraction) -> Tuple[Fraction, Fraction]:
        return (state[0] + time * state[1], state[1])

    def translate(state: Tuple[Fraction, Fraction], a: Fraction) -> Tuple[Fraction, Fraction]:
        return (state[0] + a, state[1])

    q0_f = _require_exact_rational(q0, "q0")
    p0_f = _require_exact_rational(p0, "p0")
    shift_f = _require_exact_rational(shift_a, "shift_a")
    dt_f = _require_exact_rational(dt, "dt")
    start = (q0_f, p0_f)
    phi_then_t = translate(phi(start, dt_f), shift_f)
    t_then_phi = phi(translate(start, shift_f), dt_f)
    if phi_then_t != t_then_phi:
        raise ValueError("translation failed to commute with free-particle flow")
    expected_endpoint = (q0_f + shift_f + dt_f * p0_f, p0_f)
    if phi_then_t != expected_endpoint:
        raise ValueError(f"unexpected endpoint: got {phi_then_t}, expected {expected_endpoint}")
    # Conserved Noether charge along stationary flow is p:
    h_start = Fraction(1, 2) * start[1] ** 2
    h_end = Fraction(1, 2) * phi(start, dt_f)[1] ** 2
    if h_start != h_end or phi(start, dt_f)[1] != p0_f:
        raise ValueError("momentum or Hamiltonian not conserved along free-particle flow")
    return {
        "start": start,
        "phi_then_translate": phi_then_t,
        "translate_then_phi": t_then_phi,
        "conserved_momentum": p0_f,
        "hamiltonian": h_start,
    }


def check_mass_undetermined_control() -> dict[str, object]:
    """Verify DYN-07: L_m = m v^2 / 2 leaves m undetermined by position comparison alone."""
    # Stationary free path between x0 = 0 and x1 = 3 over dt = 1 is q(t) = 3t for every m > 0,
    # whereas canonical momentum p_m = m * v varies with m.
    velocity = Fraction(3)
    masses = (Fraction(1), Fraction(2), Fraction(5, 2))
    momenta = tuple(m * velocity for m in masses)
    energies = tuple(p * p / (2 * m) for m, p in zip(masses, momenta))
    if len(set(momenta)) != len(masses) or len(set(energies)) != len(masses):
        raise ValueError("expected distinct momenta/energies for distinct masses")
    return {
        "shared_stationary_velocity": velocity,
        "masses": masses,
        "distinct_momenta": momenta,
        "distinct_energies": energies,
    }
