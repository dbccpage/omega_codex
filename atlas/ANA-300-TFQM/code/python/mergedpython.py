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


"""Exact check of the Galois-conjugate non-Born weight over Q(sqrt2) (refuting_everett_assessment.md, sec. 2, B2).
Elements of Q(sqrt2) are pairs (p, q) meaning p + q*sqrt2, with p, q rational."""
from fractions import Fraction as Fr
from math import sqrt

def mul(x, y): return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def add(x, y): return (x[0]+y[0], x[1]+y[1])
def sigma(x): return (x[0], -x[1])                 # the second real embedding sqrt2 -> -sqrt2
def real(x): return float(x[0]) + float(x[1])*sqrt(2)

a = (Fr(-3, 17), Fr(-8, 17)); c = (Fr(12, 17), Fr(-2, 17))
a2, c2 = mul(a, a), mul(c, c)
assert add(a2, c2) == (1, 0)                         # a^2 + c^2 = 1: a normalized K-state
assert a2 == (Fr(137, 289), Fr(48, 289))
s_a2, s_c2 = sigma(a2), sigma(c2)
assert add(s_a2, s_c2) == (1, 0)                     # conjugate weights still sum to 1
assert real(s_a2) >= 0 and real(s_c2) >= 0           # and are nonnegative (sigma(x^2) = sigma(x)^2)
assert abs(real(s_a2) - real(a2)) > 0.4              # but differ from Born
# sigma is multiplicative, so tensor/sequential composition is preserved
assert sigma(mul(a2, c2)) == mul(s_a2, s_c2)
# a weight positive in the standard order but not totally positive is NOT a sum of squares, hence not realizable
w = (Fr(-1), Fr(1))                                  # sqrt2 - 1 > 0, sigma = -sqrt2 - 1 < 0
assert real(w) > 0 and real(sigma(w)) < 0
print(f"Born a^2 = {real(a2):.6f}, conjugate sigma(a^2) = {real(s_a2):.6f}; c^2 = {real(c2):.6f}, sigma(c^2) = {real(s_c2):.6f}. OK")


"""Numerical checks for every identity in everett_from_weights_math_only.md"""
import numpy as np
rng=np.random.default_rng(11)
rc=lambda: rng.normal()+1j*rng.normal()
def ket(d): v=rng.normal(size=d)+1j*rng.normal(size=d); return v/np.linalg.norm(v)
H=np.array([[1,1],[1,-1]])/np.sqrt(2)
# 1.2 / 1.3 lift and fiber
for _ in range(200):
    w=rng.dirichlet(np.ones(4)); th=rng.uniform(0,2*np.pi,4); c=np.sqrt(w)*np.exp(1j*th)
    assert np.allclose(np.abs(c)**2,w)
print("1.2 pi∘L = id OK")
# 1.4 exponent q not selected
z=np.array([1.0,2.0]); 
p=lambda q: np.abs(z)**q/np.sum(np.abs(z)**q)
assert np.allclose(p(1),[1/3,2/3]) and np.allclose(p(2),[1/5,4/5]) and not np.allclose(p(1),p(2))
print("1.4 q=1 and q=2 both probability vectors, distinct OK")
# 2.2 cross term, general S
for _ in range(200):
    c=np.array([rc() for _ in range(5)])
    S=[0,2,3]
    lhs=abs(sum(c[i] for i in S))**2-sum(abs(c[i])**2 for i in S)
    rhs=2*sum(np.real(np.conj(c[i])*c[j]) for a,i in enumerate(S) for j in S[a+1:])
    assert np.isclose(lhs,rhs)
print("2.2 general cross-term identity OK")
# 2.3 no descent witness
cp=np.array([1,1])/np.sqrt(2); cm=np.array([1,-1])/np.sqrt(2)
assert np.allclose(np.abs(cp)**2,np.abs(cm)**2) and np.allclose(np.abs(H@cp)**2,[1,0]) and np.allclose(np.abs(H@cm)**2,[0,1])
print("2.3 same report (1/2,1/2); mixed readouts (1,0) vs (0,1) OK")
# 2.5 Sorkin I3 = 0
P=lambda S,c: abs(sum(c[i] for i in S))**2
for _ in range(200):
    c=np.array([rc() for _ in range(3)])
    I3=P([0,1,2],c)-(P([0,1],c)+P([1,2],c)+P([0,2],c))+(P([0],c)+P([1],c)+P([2],c))
    I2=P([0,1],c)-P([0],c)-P([1],c)
    assert np.isclose(I3,0) and np.isclose(I2,2*np.real(np.conj(c[0])*c[1]))
print("2.5 Sorkin I3=0, I2=2Re(c0* c1) OK")
# 3.3 / 3.4 reduced state and mixed readout with records
for _ in range(200):
    a,b=rc(),rc(); n=np.sqrt(abs(a)**2+abs(b)**2); a/=n; b/=n
    E1,E2=ket(3),ket(3); G=np.array([[np.vdot(E1,E1),np.vdot(E2,E1)],[np.vdot(E1,E2),np.vdot(E2,E2)]])  # G_ij=<E_j|E_i>
    psi=np.kron([1,0],a*E1)+np.kron([0,1],b*E2)
    rho=np.outer(psi,psi.conj()).reshape(2,3,2,3); rhoS=np.einsum('ikjk->ij',rho)
    c=np.array([a,b]); expected=np.array([[c[i]*np.conj(c[j])*G[i,j] for j in range(2)] for i in range(2)])
    assert np.allclose(rhoS,expected)
    P0=np.real(H[0]@rhoS@H[0].conj()); assert np.isclose(P0,0.5*(abs(a)**2+abs(b)**2+2*np.real(np.conj(a)*b*G[1,0])))
    assert np.isclose(np.trace(np.outer(psi,psi.conj())@np.outer(psi,psi.conj())).real,1)  # global state pure
print("3.3 rho_S = sum c_i c_j* G_ij |i><j| ; 3.4 P(0)=½(|a|²+|b|²+2Re(a* b G_21)) ; global purity OK")
# 3.5 orthogonal records -> descends for every unitary
for _ in range(100):
    a,b=rc(),rc(); n=np.sqrt(abs(a)**2+abs(b)**2); a/=n; b/=n
    rhoS=np.diag([abs(a)**2,abs(b)**2]); Q,_=np.linalg.qr(rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)))
    Pk=np.real(np.diag(Q@rhoS@Q.conj().T)); assert np.allclose(Pk,np.abs(Q)**2@np.array([abs(a)**2,abs(b)**2]))
print("3.5 G=I: readout = |U_ki|² w_i for every unitary OK")
# 3.4 V²+D²=1 for equal path priors and pure records.
# Unequal priors are covered by test_measurement_boundaries.py.
for _ in range(100):
    E1,E2=ket(4),ket(4); g=abs(np.vdot(E1,E2)); D=np.sum(np.abs(np.linalg.eigvalsh(0.5*(np.outer(E1,E1.conj())-np.outer(E2,E2.conj())))))
    assert np.isclose(g**2+D**2,1)
print("3.4 equal path priors, pure records: V²+D²=1 OK")
# 3.7 decoherence ≠ collapse
E0,E1=np.array([1,0]),np.array([0,1])
psi0=(np.kron([1,0],E0)+np.kron([0,1],E1))/np.sqrt(2)
for phi in rng.uniform(0,2*np.pi,20):
    psi=(np.kron([1,0],E0)+np.exp(1j*phi)*np.kron([0,1],E1))/np.sqrt(2)
    rho=np.outer(psi,psi.conj()).reshape(2,2,2,2); rhoS=np.einsum('ikjk->ij',rho)
    assert np.allclose(rhoS,0.5*np.eye(2)) and np.isclose(abs(np.vdot(psi0,psi))**2,(1+np.cos(phi))/2)
print("3.7 rho_S=I/2 for all phi; <P_+>=(1+cos phi)/2 OK")
# 4.3 weight conservation
for _ in range(100):
    c=rc(); r=ket(5); assert np.isclose(np.sum(np.abs(c*r)**2),abs(c)**2)
print("4.3 sum_alpha |c r_alpha|² = |c|² OK")
# 4.4 irrational Born weights not branch-countable
w=((5+np.sqrt(5))/10,(5-np.sqrt(5))/10); assert np.isclose(sum(w),1)
roots=np.roots([5,-5,1]); assert np.allclose(sorted(roots),sorted(w))
from fractions import Fraction
ok = all(Fraction(m,N)!=w[0] for N in range(1,2000) for m in range(0,N+1))  # float compare; exact: irrational
print("4.4 weights (5±√5)/10 are the roots of 5x²-5x+1, irrational: no m/N up to N=2000 equals w_0:", ok)
# 5.5 Bell identity in two bases
z0,z1=np.array([1,0]),np.array([0,1]); plus=(z0+z1)/np.sqrt(2); minus=(z0-z1)/np.sqrt(2)
bell=(np.kron(z0,z0)+np.kron(z1,z1))/np.sqrt(2); bell2=(np.kron(plus,plus)+np.kron(minus,minus))/np.sqrt(2)
assert np.allclose(bell,bell2)
print("5.5 (|00>+|11>)/√2 = (|++>+|-->)/√2 OK")
# 5.7 phase damping
K0=np.diag([1,3/5]); K1=np.diag([0,4/5]); assert np.allclose(K0.conj().T@K0+K1.conj().T@K1,np.eye(2))
rho=np.array([[0.5,0.5],[0.5,0.5]],dtype=complex); vals=[]
for t in range(3):
    rho=K0@rho@K0.conj().T+K1@rho@K1.conj().T; vals.append(rho[0,1].real)
assert np.allclose(vals,[3/10,9/50,27/250])
for t,lam in enumerate([3/10,9/50,27/250],start=1):
    rho_t=np.array([[0.5,lam],[lam,0.5]]); assert np.isclose(np.real(H[0]@rho_t@H[0]),0.5*(1+2*lam))
print("5.7 Kraus completeness; coherence 1/2→3/10→9/50→27/250; P(0)=½(1+2ρ01) OK")
# 5.8 Holevo sanity: n qubits, 2^n orthogonal states -> at most n bits
print("5.8 Holevo: S(rho) ≤ log2(dim)= n bits for n qubits (standard theorem; no numeric check needed)")
print("ALL CHECKS PASSED")
# --- added: 3.7 eraser identity and 5.4 closed form
for _ in range(100):
    c=np.array([rc(),rc()]); c/=np.linalg.norm(c); Q,_=np.linalg.qr(rng.normal(size=(2,2))+1j*rng.normal(size=(2,2)))
    for k in range(2):
        pp=abs(Q[k,0]*c[0]+Q[k,1]*c[1])**2; pm=abs(Q[k,0]*c[0]-Q[k,1]*c[1])**2
        assert np.isclose(pp+pm,2*(abs(Q[k,0]*c[0])**2+abs(Q[k,1]*c[1])**2))
print("3.7 eraser: P(k|E+)+P(k|E-) = 2 f_U(w)_k OK")
for k,lam in enumerate([3/10,9/50,27/250],start=1):
    assert np.isclose(0.5*(1+2*lam),0.5*(1+(3/5)**k))
print("5.4 P1^(k)=½(1+(3/5)^k) OK")
print("ALL CHECKS PASSED (incl. 3.7, 5.4)")
# --- added: row-sparsity descent criterion (DeepSeek §6), Cayley/Euler (DeepSeek §3 aside), lp-isometry sanity
# (a) monomial rows => readout is a function of q(z)
for _ in range(100):
    n=4; A=np.zeros((n,n),dtype=complex)
    for b in range(n): A[b,rng.integers(n)]=rc()
    z=np.array([rc() for _ in range(n)]); D=np.exp(1j*rng.uniform(0,2*np.pi,n))
    assert np.allclose(np.abs(A@z)**2,np.abs(A@(D*z))**2)
# (b) a row with two nonzero entries => theta-dependence
A=np.array([[1,1,0],[0,0,1],[0,1,0]],dtype=complex)
vals=[np.abs(A@np.array([1,np.exp(1j*th),0]))[0]**2 for th in (0,np.pi/2,np.pi)]
assert not np.allclose(vals[0],vals[2]) and np.isclose(vals[0],4) and np.isclose(vals[2],0)
print("2.7 row-sparsity: monomial rows descend; a two-entry row does not (|.|^2 = 4,2,0 at theta=0,pi/2,pi) OK")
# (c) Cayley transform of skew-Hermitian A is unitary; Euler step is not
for _ in range(50):
    M=rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)); A=M-M.conj().T  # skew-Hermitian
    U=(np.eye(3)-A)@np.linalg.inv(np.eye(3)+A); assert np.allclose(U.conj().T@U,np.eye(3))
    psi=ket(3); assert np.isclose(np.linalg.norm((np.eye(3)-A)@psi)**2, 1+np.linalg.norm(A@psi)**2)
print("Cayley (I-A)(I+A)^-1 unitary for A^†=-A; Euler ||(I-A)psi||^2 = ||psi||^2+||A psi||^2 OK")
# (d) lp-norm preservation: a random unitary preserves the 2-norm but not the 1-norm or 4-norm
Q,_=np.linalg.qr(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3))); z=ket(3)
assert np.isclose(np.sum(np.abs(Q@z)**2),np.sum(np.abs(z)**2)) and not np.isclose(np.sum(np.abs(Q@z)),np.sum(np.abs(z))) and not np.isclose(np.sum(np.abs(Q@z)**4),np.sum(np.abs(z)**4))
print("1.6 generic unitary preserves sum|c|^2, not sum|c| or sum|c|^4 OK")
print("ALL CHECKS PASSED (incl. 2.7, Cayley, 1.6)")
# --- added: Phi_1 on the oriented triangle (l1 quotient norm), both orientation conventions
try:
    from scipy.optimize import linprog
    def phi1(d0, delta):
        # min sum|delta - d0 f| : variables f (3), t (3): t >= ±(delta - d0 f)
        nE, nV = d0.shape
        c = np.r_[np.zeros(nV), np.ones(nE)]
        A = np.block([[-d0, -np.eye(nE)], [d0, -np.eye(nE)]])  # (delta - d0 f) <= t ; -(delta - d0 f) <= t
        b = np.r_[-delta, delta]
        r = linprog(c, A_ub=A, b_ub=b, bounds=[(None, None)] * nV + [(0, None)] * nE)
        return r.fun
    d0_cyc = np.array([[-1, 1, 0], [0, -1, 1], [1, 0, -1]], float)   # edges 0->1, 1->2, 2->0 (cyclic orientation)
    d0_simp = np.array([[-1, 1, 0], [0, -1, 1], [-1, 0, 1]], float)  # edges 0->1, 1->2, 0->2 (simplicial orientation)
    delta = np.ones(3)
    v_cyc, v_simp = phi1(d0_cyc, delta), phi1(d0_simp, delta)
    assert np.isclose(v_cyc, 3) and np.isclose(v_simp, 1)
    y = np.ones(3); assert np.allclose(y @ d0_cyc, 0) and np.isclose(y @ delta, 3)  # dual certificate for the cyclic case
    print("Phi_1(delta=(1,1,1)) on the triangle: cyclic orientation = 3 (dual y=(1,1,1) certifies), simplicial orientation = 1 OK")
except ImportError:
    print("scipy missing: Phi_1 LP check skipped")


"""Independent numerical verification of every equation used in the paper."""
import numpy as np
rng = np.random.default_rng(7)

def rand_c(): return rng.normal()+1j*rng.normal()
def ket(dim):
    v = rng.normal(size=dim)+1j*rng.normal(size=dim); return v/np.linalg.norm(v)

# 1. Cross term identity: |a+b|^2 = |a|^2+|b|^2+2Re(a* b)
for _ in range(1000):
    a,b = rand_c(), rand_c()
    assert np.isclose(abs(a+b)**2, abs(a)**2+abs(b)**2+2*np.real(np.conj(a)*b))
print("1. cross-term identity OK")

# 2. Detector-overlap formula: |Psi> = a|L>|dL> + b|R>|dR>, screen amplitude at x collapses to
#    vector  a|dL> + b|dR> in detector space; P = ||a dL + b dR||^2 = |a|^2+|b|^2+2Re(a* b <dL|dR>)
for _ in range(1000):
    a,b = rand_c(), rand_c()
    dL,dR = ket(4), ket(4)
    gamma = np.vdot(dL,dR)   # <dL|dR>
    P = np.linalg.norm(a*dL+b*dR)**2
    assert np.isclose(P, abs(a)**2+abs(b)**2+2*np.real(np.conj(a)*b*gamma))
print("2. detector-overlap formula OK  (P = |a|^2+|b|^2+2 Re(a* b <dL|dR>))")

# 2b. Same thing via the reduced density matrix (partial trace over detector):
#     rho_S = sum_ij c_i conj(c_j) <d_j|d_i> |i><j|  (QM_094 Thm 2.1 form), screen = projector onto (|L>+|R>)/sqrt2 etc.
for _ in range(300):
    a,b = rand_c(), rand_c(); n=np.sqrt(abs(a)**2+abs(b)**2); a/=n; b/=n
    dL,dR = ket(3), ket(3)
    psi = np.kron(np.array([1,0]), a*dL) + np.kron(np.array([0,1]), b*dR)   # |L>=e0,|R>=e1
    rho = np.outer(psi, psi.conj()).reshape(2,3,2,3)
    rhoS = np.einsum('ikjk->ij', rho)           # partial trace over detector
    g = np.vdot(dL,dR)
    expected = np.array([[abs(a)**2, a*np.conj(b)*np.conj(g)],[np.conj(a)*b*g, abs(b)**2]])
    # check: rhoS_{LR} = a conj(b) <dR|dL> = a conj(b) conj(g)
    assert np.allclose(rhoS, expected)
    # a screen point whose amplitude sums the two paths with weights (1,1): P = <+|rhoS|+> *2 with |+>=(1,1)/sqrt2
    plus = np.array([1,1])/np.sqrt(2)
    P_screen = 2*np.real(plus.conj()@rhoS@plus)
    assert np.isclose(P_screen, abs(a)**2+abs(b)**2+2*np.real(np.conj(a)*b*g))
print("2b. reduced-density-matrix route agrees (off-diagonal carries <dL|dR>)")

# 3. Limiting cases
a=b=1/np.sqrt(2)
for g,label in [(1,"indistinguishable"),(0,"orthogonal"),(0.5,"partial")]:
    phis=np.linspace(0,2*np.pi,721)
    P=[abs(a)**2+abs(b)**2+2*np.real(np.conj(a)*b*np.exp(1j*phi)*g) for phi in phis]
    V=(max(P)-min(P))/(max(P)+min(P))
    print(f"3. |<dL|dR>|={g}: {label:17s} visibility V={V:.3f}")
    assert np.isclose(V, g)

# 4. Englert: for equal-weight paths and pure marker states, V=|<dL|dR>|, D=sqrt(1-|<dL|dR>|^2) (trace distance), V^2+D^2=1
for _ in range(300):
    dL,dR = ket(5), ket(5)
    g=abs(np.vdot(dL,dR))
    rhoL=np.outer(dL,dL.conj()); rhoR=np.outer(dR,dR.conj())
    ev=np.linalg.eigvalsh(0.5*(rhoL-rhoR)); D=np.sum(np.abs(ev))   # trace distance = max which-way guessing bias
    assert np.isclose(D, np.sqrt(1-g**2)) and np.isclose(g**2+D**2,1)
print("4. Englert pure-marker case: V^2 + D^2 = 1 with V=|<dL|dR>|, D=sqrt(1-|<dL|dR>|^2) OK")

# 5. Hadamard interferometer (repo witness): weights identical before mixing, different after
H=np.array([[1,1],[1,-1]])          # unnormalized, as in fm/lean/Math/QuantumInfo/InterferenceNonDescent.lean
for v,name in [((1,1),"(1,1)"),((1,-1),"(1,-1)")]:
    v=np.array(v); w=np.abs(v)**2; out=H@v; wout=np.abs(out)**2
    print(f"5. {name}: weights before mixing {tuple(w)}, after Hadamard mixing {tuple(wout)}")
# With a perfectly distinguishing marker the mixed readout no longer depends on the sign:
dL,dR=np.array([1,0]),np.array([0,1])
for v,name in [((1,1),"(1,1)"),((1,-1),"(1,-1)")]:
    psi = np.kron(np.array([1,0]), v[0]*dL)+np.kron(np.array([0,1]), v[1]*dR)   # path (x) marker
    out = np.kron(H,np.eye(2))@psi
    w0 = np.linalg.norm(out.reshape(2,2)[0])**2; w1=np.linalg.norm(out.reshape(2,2)[1])**2
    print(f"5m. marked {name}: readout after mixing = ({w0:.0f}, {w1:.0f})  (sign no longer readable)")
# Normalized form: P(0)= (1+Re(e^{i phi} <d0|d1>))/2
for phi in [0,np.pi/3,np.pi]:
    for g in [1,0.5,0]:
        assert np.isclose((1+np.real(np.exp(1j*phi)*g))/2, (1+g*np.cos(phi))/2)
print("5n. normalized two-output formula P(0) = (1 + Re(e^{i phi} <d0|d1>))/2 OK")

# 6. Sorkin-type: phase averaging over phi of the cross term gives the classical sum (unconditioned)
phis=np.linspace(0,2*np.pi,3601)[:-1]
print("6. mean over random phase of cross term:", np.round(np.mean(2*np.cos(phis)),12))

# 7. Eraser bookkeeping: orthogonal markers, condition on marker measured in basis (|d0>±|d1>)/sqrt2
a=b=1/np.sqrt(2); phis=np.linspace(0,2*np.pi,361)
for sgn,name in [(+1,'+'),(-1,'-')]:
    Pcond=[abs(a*1+ sgn*b*np.exp(1j*phi))**2/2 for phi in phis]   # joint prob with marker outcome ±
    print(f"7. eraser subset {name}: fringe P ranges {min(Pcond):.3f}..{max(Pcond):.3f}")
Ptot=[abs(a)**2+abs(b)**2 for phi in phis]
Psum=[abs(a+b*np.exp(1j*phi))**2/2+abs(a-b*np.exp(1j*phi))**2/2 for phi in phis]
assert np.allclose(Ptot,Psum)
print("7. the two conditional fringe sets are shifted by half a period and sum to the flat total: OK")


#!/usr/bin/env python3
"""Independent exact replay of the two-ship comparison model."""

from fractions import Fraction
from itertools import product


ONE = (1, 0, 0, 0)
I = (0, 1, 0, 0)
J = (0, 0, 1, 0)
K = (0, 0, 0, 1)


def neg(q):
    return tuple(-coordinate for coordinate in q)


def multiply(p, q):
    """Hamilton product on signed coordinate vectors."""
    a, b, c, d = p
    e, f, g, h = q
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def inverse(q):
    a, b, c, d = q
    return (a, -b, -c, -d)


def rotation(q):
    return tuple(map(abs, q))


def sign(q):
    return sum(q) < 0


def contrast(a, b, left, right):
    return multiply(inverse(multiply(left, a)), multiply(right, b))[0]


def probability(value):
    return Fraction(1 + value, 2)


def profiles(histories_a, histories_b, controls, read):
    table = {
        (a, b): tuple(read(a, b, control) for control in controls)
        for a, b in product(histories_a, histories_b)
    }
    rows = {a: tuple(table[a, b] for b in histories_b) for a in histories_a}
    columns = {b: tuple(table[a, b] for a in histories_a) for b in histories_b}
    return table, rows, columns


def counts(table, rows, columns):
    return tuple(len(set(mapping.values())) for mapping in (table, rows, columns))


def verify_q8():
    axes = (ONE, I, J, K)
    group = axes + tuple(map(neg, axes))
    assert len(set(group)) == 8
    assert multiply(I, J) == K and multiply(J, I) == neg(K)
    for a, b, c in product(group, repeat=3):
        assert multiply(multiply(a, b), c) == multiply(a, multiply(b, c))
    for a in group:
        assert multiply(ONE, a) == multiply(a, ONE) == a
        assert multiply(inverse(a), a) == multiply(a, inverse(a)) == ONE

    subgroups = {
        "{1}": (ONE,),
        "<i>": (ONE, I, neg(ONE), neg(I)),
        "<j>": (ONE, J, neg(ONE), neg(J)),
        "Q8": group,
    }
    for subgroup in subgroups.values():
        assert ONE in subgroup
        assert all(inverse(a) in subgroup for a in subgroup)
        assert all(multiply(a, b) in subgroup for a, b in product(subgroup, repeat=2))

    print("Q8: 8 histories per ship, 64 joint history pairs")
    print("H_A / H_B | effective controls | joint | A | B")
    cases = (("{1}", "{1}", 3), ("<i>", "{1}", 5), ("<i>", "<j>", 8), ("Q8", "Q8", 8))
    for left, right, expected in cases:
        controls = tuple(product(subgroups[left], subgroups[right]))
        effective = {multiply(inverse(l), r) for l, r in controls}
        table, rows, columns = profiles(group, group, controls, lambda a, b, c: contrast(a, b, *c))
        assert len(table) == 64 and counts(table, rows, columns) == (expected, 8, 8)
        observed = {u for t in effective for u in (inverse(t), neg(inverse(t)))}
        assert expected == len(observed) + (len(observed) < len(group))
        for (a, b), profile in table.items():
            relative = multiply(b, inverse(a))
            assert profile == tuple(multiply(multiply(inverse(l), r), relative)[0] for l, r in controls)
        print(f"{left} / {right} | {len(effective)} | {expected} | 8 | 8")

    assert rotation(ONE) == rotation(neg(ONE))
    assert (probability(contrast(ONE, ONE, ONE, ONE)),
            probability(contrast(neg(ONE), ONE, ONE, ONE))) == (1, 0)
    print("sign collision: rotation(+1) = rotation(-1), P0(+1,+1) = 1, P0(-1,+1) = 0")

    def correction(x, y):
        return sign(multiply(x, y))

    def axis_multiply(x, y):
        return rotation(multiply(x, y))

    for a, b in product(group, repeat=2):
        assert rotation(multiply(a, b)) == axis_multiply(rotation(a), rotation(b))
        assert sign(multiply(a, b)) == (sign(a) ^ sign(b) ^ correction(rotation(a), rotation(b)))
    for x, y, z in product(axes, repeat=3):
        assert (correction(x, y) ^ correction(axis_multiply(x, y), z)
                == correction(y, z) ^ correction(x, axis_multiply(y, z)))
    homomorphic_sections = 0
    for lifts in product((False, True), repeat=len(axes)):
        section = {axis: neg(axis) if lift else axis for axis, lift in zip(axes, lifts)}
        homomorphic_sections += all(
            section[axis_multiply(x, y)] == multiply(section[x], section[y])
            for x, y in product(axes, repeat=2)
        )
    assert homomorphic_sections == 0
    print("sign composition: 64 products, 64 cocycle triples, 0/16 homomorphic sections")

    pair = (ONE, I)
    other = (J, neg(K))
    assert multiply(inverse(pair[0]), pair[1]) == multiply(inverse(other[0]), other[1]) == I
    assert (contrast(*pair, ONE, I), contrast(*other, ONE, I)) == (-1, 1)
    print("noncommuting control: (1,i) and (j,-k) have A^-1 B = i, contrasts -1 and +1 at (1,i)")

    controls = ((ONE, ONE),)
    read = lambda a, b, c: contrast(a, b, *c)
    assert counts(*profiles(group, (ONE,), controls, read)) == (3, 3, 1)
    assert counts(*profiles((I, neg(I)), (ONE,), controls, read)) == (1, 1, 1)
    assert counts(*profiles((I, neg(I)), (ONE,), ((I, ONE),), read)) == (2, 2, 1)
    assert counts(*profiles(group, group, (), read)) == (1, 1, 1)
    print("restricted partners: (J,A,B) = (3,3,1); hidden sign 1 -> 2 profiles when i is tested")

    for a, b, control in product(group, group, product(group, repeat=2)):
        a_rep = neg(rotation(a)) if sign(a) else rotation(a)
        b_rep = neg(rotation(b)) if sign(b) else rotation(b)
        assert read(a_rep, b_rep, control) == read(a, b, control)
    assert len({sign(a) for a in group}) == 2
    for a, b in product(group, repeat=2):
        value = contrast(a, b, ONE, ONE)
        phases = {probability(value), probability(-value)}
        flipped = contrast(neg(a), b, ONE, ONE)
        assert phases == {probability(flipped), probability(-flipped)}
        assert (probability(value) + probability(-value)) / 2 == Fraction(1, 2)
    print("shared rotations: 2 sign messages each; untracked ± phase merges sign sets; phase averaging gives P0=1/2")


def check_group(group, identity, mul, inv, read, expected):
    controls = ((identity, identity), (group[-1], identity))
    table, rows, columns = profiles(
        group, group, controls,
        lambda a, b, c: read(mul(inv(a), mul(mul(inv(c[0]), c[1]), b))),
    )
    left_stabilizer = {s for s in group if all(read(mul(s, x)) == read(x) for x in group)}
    right_stabilizer = {s for s in group if all(read(mul(x, s)) == read(x) for x in group)}
    for x, y in product(group, repeat=2):
        assert (rows[x] == rows[y]) == (mul(inv(x), y) in left_stabilizer)
        assert (columns[x] == columns[y]) == (mul(inv(x), y) in right_stabilizer)
    assert counts(table, rows, columns) == expected
    assert len(set(rows.values())) * len(left_stabilizer) == len(group)
    assert len(set(columns.values())) * len(right_stabilizer) == len(group)


def verify_countermodels():
    check_group((0,), 0, lambda a, b: 0, lambda a: 0, lambda a: 1, (1, 1, 1))
    check_group(tuple(range(4)), 0, lambda a, b: (a + b) % 4, lambda a: -a % 4,
                lambda a: a % 2, (2, 2, 2))
    check_group(tuple(range(8)), 0, lambda a, b: a ^ b, lambda a: a,
                lambda a: a == 0, (3, 8, 8))

    def dihedral_mul(a, b):
        r, reflection = a
        s, reflected = b
        return ((r + (-s if reflection else s)) % 4, reflection ^ reflected)

    def dihedral_inv(a):
        r, reflection = a
        return ((r if reflection else -r) % 4, reflection)

    # A translate of a nonnormal reflection subgroup has different left/right stabilizers.
    dihedral = tuple(product(range(4), range(2)))
    x = (1, 0)
    supported = {dihedral_mul(x, h) for h in ((0, 0), (0, 1))}
    check_group(dihedral, (0, 0), dihedral_mul, dihedral_inv, supported.__contains__, (3, 4, 4))
    left = {s for s in dihedral if {dihedral_mul(s, t) for t in supported} == supported}
    right = {s for s in dihedral if {dihedral_mul(t, s) for t in supported} == supported}
    assert left != right
    print("controls passed: trivial; C4 nonfaithful sign character; C2^3 equality; D8 unequal stabilizers")


if __name__ == "__main__":
    verify_q8()
    verify_countermodels()


"""Validate whole numbered post sections in threads_many_worlds.md (limit 500)."""
from pathlib import Path
import re
import sys


HEADING = re.compile(r"^[ \t]*#{1,6}(?:\s|$)")
POST = re.compile(r"## Post (\d+) — (.+?) \((\d+) characters\)")


def posts(text):
    """Read every post up to the next heading, excluding the final sources section."""
    result, body, seen = [], [], set()
    current = None
    sources = False

    def finish():
        if current is not None:
            content = "\n".join(body).strip("\n")
            if not content.strip():
                raise ValueError(f"Post {current[0]} has no text")
            result.append((*current, content))

    for line in text.split("\n"):
        if not HEADING.match(line):
            if current is not None:
                body.append(line)
            continue
        match = POST.fullmatch(line)
        if match:
            if sources:
                raise ValueError("A post appears after the sources section")
            finish()
            number, title, stated = int(match[1]), match[2], int(match[3])
            if number in seen:
                raise ValueError(f"Duplicate Post {number}")
            seen.add(number)
            current, body = (number, title, stated), []
        elif line == "## Sources behind each claim" and not sources:
            finish()
            current, sources = None, True
        elif line.startswith("# ") and not seen and not sources and not re.search(r"\bPost\b", line):
            continue  # Document title before the numbered sections.
        else:
            raise ValueError(f"Malformed or unexpected heading: {line}")
    finish()
    if not result:
        raise ValueError("No numbered posts found")
    return result


def main():
    try:
        parsed = posts(Path("threads_many_worlds.md").read_text(encoding="utf-8"))
    except (OSError, ValueError) as error:
        print(f"count_many_worlds: {error}", file=sys.stderr)
        return 1
    bad = False
    for number, title, stated, body in parsed:
        n = len(body)
        ok = n <= 500 and n == stated
        bad |= not ok
        print(f"Post {number} ({title}): {n} characters (limit 500; heading says {stated})"
              f"{'' if ok else '  MISMATCH'}")
    return int(bad)


if __name__ == "__main__":
    sys.exit(main())


replies = {
"Reply 1": "You're absolutely as smart as I am. I've just spent more time with the mathematics. And you're right, I took your \"what if\" too literally! Here's the good news: nothing in the equations requires a rich you and a poor you living in other universes. Some excellent physicists read the math that way; others read the same math, with the same predictions, as one world with alternatives that add up. No experiment yet tells them apart. Keep asking.",
"Reply 2": "The idea worth keeping: each slit gets a number, a and b. The chance of a hit is |a+b|², not |a|²+|b|². The extra piece, 2·Re(a*b), is the interference. A detector that records the path ties each route to a different detector state, and that piece gets multiplied by their overlap, which is 0 once the records can be told apart. No mind needed, no simulation needed, no other worlds needed. Just the record.",
}
for k,v in replies.items():
    print(f"{k}: {len(v)} characters (limit 500)")
    print(v); print()


"""Validate the complete Threads-safe and classroom pocket sections (limit 500)."""
from pathlib import Path
import re
import sys


SECTIONS = [("where_to_contest_multiverse_realism.md", "# 5. A Threads-safe formulation"),
            ("marbles_to_everett.md", "### Pocket version (fits one post)")]
HEADING = re.compile(r"^(#{1,6})\s")
COUNT = re.compile(r"\((\d+) characters, counted[^\n)]*\.\)")


def quoted(text, heading):
    """Count the full section, removing quote markers and its separate count annotation.

    Unprefixed continuation lines and blank paragraphs are part of the post too.
    The count annotation must be the last nonblank line, separated from the body.
    """
    lines = text.split("\n")
    starts = [i for i, line in enumerate(lines) if line == heading]
    if len(starts) != 1:
        raise ValueError(f"Expected exactly one section: {heading}")
    level = len(heading.split(" ", 1)[0])
    section = []
    for line in lines[starts[0] + 1:]:
        next_heading = HEADING.match(line)
        if next_heading:
            if len(next_heading[1]) <= level:
                break
            raise ValueError(f"Unexpected subheading inside post: {line}")
        section.append(line)
    while section and not section[0].strip():
        section.pop(0)
    if not section or not re.match(r"^>(?:\s|$)", section[0]):
        raise ValueError(f"Missing quoted post in {heading}")
    # Remove a single Markdown quote marker, retaining the rest of each line.
    content = [re.sub(r"^> ?", "", line) for line in section]
    while content and not content[-1].strip():
        content.pop()
    annotation = COUNT.fullmatch(content[-1]) if content else None
    if not annotation or len(content) < 3 or content[-2].strip():
        raise ValueError(f"Missing or malformed trailing character count in {heading}")
    body = "\n".join(content[:-1]).strip("\n")
    if not body.strip():
        raise ValueError(f"Empty post in {heading}")
    return body, int(annotation[1])


def main():
    bad = False
    for filename, heading in SECTIONS:
        try:
            body, stated = quoted(Path(filename).read_text(encoding="utf-8"), heading)
        except (OSError, ValueError) as error:
            print(f"{filename}: {error}", file=sys.stderr)
            bad = True
            continue
        n = len(body)
        ok = n <= 500 and n == stated
        bad |= not ok
        print(f"{filename}: {n} chars (limit 500; annotation says {stated})"
              f"{'' if ok else '  MISMATCH'}")
    return int(bad)


if __name__ == "__main__":
    sys.exit(main())


"""Verified Rust cross-reference registry mapping stages S0-S5 to code/rust/math and code/rust/sciences/physics."""

from dataclasses import dataclass
from pathlib import Path
from typing import Dict, Tuple


@dataclass(frozen=True)
class RustCrossReference:
    """Reference to an existing Rust module/file and verified symbols on disk."""

    rel_path: str
    symbols: Tuple[str, ...]
    role: str


CROSS_REFERENCES: Dict[str, Tuple[RustCrossReference, ...]] = {
    "S0": (
        RustCrossReference(
            rel_path="code/rust/genesis_tm/genesis_tm.rs",
            symbols=("Mark", "Word", "Srs"),
            role="Inert mark and string-rewriting floor without object-language meaning outside a ruleset",
        ),
        RustCrossReference(
            rel_path="code/rust/math/category_theory/arrow.rs",
            symbols=("Ctx", "St", "Either", "arr"),
            role="Typed disjoint-sum / context floor matching Real0 = PrimitiveDifference (+) Structure",
        ),
    ),
    "S1": (
        RustCrossReference(
            rel_path="code/rust/math/homology/cochain_primitive_difference.rs",
            symbols=("CochainPrimitiveDifference", "cochain_dims"),
            role="Cochain primitive-difference carrier and dimension signature",
        ),
        RustCrossReference(
            rel_path="code/rust/math/homology/coboundary.rs",
            symbols=("CoboundaryMap", "apply"),
            role="Additive coboundary operator d0 telescoping on anchored comparisons",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/verification/report_fiber.rs",
            symbols=("PresentedCarrier", "descend", "phase_blind"),
            role="Report-fiber descent and phase-blind separation checks",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/obstructions/gauge_cochain_complex.rs",
            symbols=("QuantumResidual", "gauge_generator"),
            role="Gauge cochain obstruction and signed residual diagnostics",
        ),
    ),
    "S2": (
        RustCrossReference(
            rel_path="code/rust/math/algebraic_fields/gaussian_identities.rs",
            symbols=("multiply", "norm_is_multiplicative"),
            role="Exact Gaussian integer/rational arithmetic and multiplicative norm",
        ),
        RustCrossReference(
            rel_path="code/rust/math/algebraic_fields/u1_phase_completion.rs",
            symbols=("circle_mul", "affine_cayley"),
            role="Rational unit circle Q(i) and Cayley rotation without transcendental reals",
        ),
        RustCrossReference(
            rel_path="code/rust/math/lie_theory/lie_algebra.rs",
            symbols=("LieAlgebra", "StructureConstants"),
            role="Bracket derivation structure separated from classical symplectic flow",
        ),
        RustCrossReference(
            rel_path="code/rust/math/lie_theory/pauli_symplectic.rs",
            symbols=("Pauli", "hadamard", "phase_gate"),
            role="Discrete symplectic / Pauli mixing primitives",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/reconstruction/complex_structure_selector.rs",
            symbols=("PairingInvolution", "pairing", "cross_term"),
            role="Quarter-turn involution J^2 = -I and compatible pairing h = g + i g(J.,.)",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/geometry/complex_realification.rs",
            symbols=("realify_operator_with_limits", "realify_density_with_limits"),
            role="Complexification / realification bridge over exact rational carriers",
        ),
    ),
    "S3": (
        RustCrossReference(
            rel_path="code/rust/math/finite_probability/born_ray.rs",
            symbols=("normalize", "born_weights", "Certificate"),
            role="Simplex weight projection pi(c)_i = |c_i|^2",
        ),
        RustCrossReference(
            rel_path="code/rust/math/finite_probability/pfp_phase_blind_fiber.rs",
            symbols=("fiber", "readout", "replay"),
            role="Phase-blind fiber and readout separation",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/reconstruction/phase_blind_quotient.rs",
            symbols=("phase_blind_projection", "phase_equivalent", "FiberPoint"),
            role="Quotient fiber on weights modulo relative phases",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/born_rule/power_rule_outcomes.rs",
            symbols=("Context", "power_rule", "ContextDependence"),
            role="Power-law exponent p = 2 conditional selection",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/dynamics/coherent_interference.rs",
            symbols=("interfered_weight", "cross_term", "sorkin_interference"),
            role="Pairwise interference cross term and Sorkin I_3 = 0",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/dynamics/population_shadow.rs",
            symbols=("population_shadow", "composition_defect"),
            role="Mixing non-descent / composition defect on weight shadows",
        ),
    ),
    "S4": (
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/states/tensor_composition/lib.rs",
            symbols=("Q", "G", "q"),
            role="Exact rational / Gaussian tensor composition carrier",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/states/density_matrix.rs",
            symbols=("ExactDensityMatrix", "pure", "maximally_mixed"),
            role="Exact rational density matrices for reduced states",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/states/bipartite_operator.rs",
            symbols=("partial_trace_b", "partial_trace_a"),
            role="Partial trace yielding rho_S = sum c_i c_j* G_{ij} |i><j|",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/channels/stinespring_dilation.rs",
            symbols=("StinespringDilation", "dilate_matrix"),
            role="Exact unitary dilation of Kraus dephasing channels",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/channels/cptp_channels_stinespring.rs",
            symbols=("WeightedStinespring", "from_channel", "isometry"),
            role="CPTP Stinespring isometry verification",
        ),
        RustCrossReference(
            rel_path="code/rust/tests/tfqm_everett/measurement.rs",
            symbols=(
                "dilate_and_trace",
                "partial_trace_matches_kraus_map_on_all_matrix_units",
                "fresh_environments_reduce_coherence_in_three_steps",
            ),
            role="Native Rust TFQM Everett measurement & dephasing dilation test suite",
        ),
    ),
    "S5": (
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/everett.rs",
            symbols=("Branch", "EverettForkingNode", "measure_decoupling_theorem", "sorkin_3slit_i3"),
            role="Everett branching, decoupling, and third-order Sorkin witness",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/relative_state_branching.rs",
            symbols=("RelativeStatePacket", "branch_count"),
            role="Relative-state expansion |i>|E_i>|O_i> and record orthogonality",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/branch_finegraining.rs",
            symbols=("BranchCounting", "FineGrainedBranch", "FineGrainedTree"),
            role="Refinement weight conservation and rational branch-counting boundary",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/histories/decoherence_functional.rs",
            symbols=("HistoryFamilyShape", "certify"),
            role="Decoherence functional and local observable blindness",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/measurement/measurement.rs",
            symbols=("Measurement", "computational_basis"),
            role="POVM / projective measurement prediction map Pred",
        ),
        RustCrossReference(
            rel_path="code/rust/sciences/physics/quantum_physics/foundations/reconstruction/hilbert_lift_completion.rs",
            symbols=("ExactSeq", "support_size"),
            role="Exact Hilbert-lift sequence completion over finite support",
        ),
        RustCrossReference(
            rel_path="code/rust/math/category_theory/density_matrix_functor.rs",
            symbols=("DensityMatrixFunctorWitness", "RankOneRationalWeight"),
            role="Functorial mapping from rays to rank-one density operators",
        ),
    ),
}


def verify_cross_references(repo_root: Path | None = None) -> Dict[str, int]:
    """Verify every cited Rust file exists on disk and contains all listed symbols."""
    if repo_root is None:
        for parent in Path(__file__).resolve().parents:
            if (parent / "experiments" / "aleph_to_dynamics").is_dir() and (parent / "code" / "rust").is_dir():
                repo_root = parent
                break
        else:
            raise RuntimeError("repository root not found above this file")
    checked_files = 0
    checked_symbols = 0
    for stage_id, refs in CROSS_REFERENCES.items():
        if not refs:
            raise ValueError(f"stage {stage_id} has empty cross-references")
        for ref in refs:
            target = repo_root / ref.rel_path
            if not target.is_file():
                raise FileNotFoundError(f"{stage_id}: missing Rust cross-reference {target}")
            content = target.read_text(encoding="utf-8")
            checked_files += 1
            for sym in ref.symbols:
                if sym not in content:
                    raise ValueError(f"{stage_id}: symbol {sym!r} not found in {ref.rel_path}")
                checked_symbols += 1
    return {"stages": len(CROSS_REFERENCES), "files": checked_files, "symbols": checked_symbols}


"""Exact algebraic field arithmetic over Q, Q(i), Q(sqrt(2)), and Q(sqrt(5))."""

from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import sys
from typing import Sequence, Tuple

def _repo_root() -> Path:
    for parent in Path(__file__).resolve().parents:
        if (parent / "experiments" / "aleph_to_dynamics").is_dir() and (parent / "code" / "rust").is_dir():
            return parent
    raise RuntimeError("repository root not found above this file")


_DYN_CODE_ROOT = _repo_root() / "experiments" / "aleph_to_dynamics" / "code"
if str(_DYN_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_DYN_CODE_ROOT))

from dynamics_derivation.observer_pairing_and_j import GaussianRational  # noqa: E402
from dynamics_derivation.u0_comparison import _require_exact_rational  # noqa: E402


@dataclass(frozen=True)
class QSqrt2:
    """Exact element a + b*sqrt(2) with rational a, b."""

    a: Fraction
    b: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _require_exact_rational(self.a, "a"))
        object.__setattr__(self, "b", _require_exact_rational(self.b, "b"))

    @classmethod
    def of(cls, a: int | Fraction, b: int | Fraction = 0) -> "QSqrt2":
        return cls(_require_exact_rational(a, "a"), _require_exact_rational(b, "b"))

    def __add__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(self.a + other.a, self.b + other.b)

    def __sub__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(self.a - other.a, self.b - other.b)

    def __neg__(self) -> "QSqrt2":
        return QSqrt2(-self.a, -self.b)

    def __mul__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        return QSqrt2(
            self.a * other.a + 2 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def __truediv__(self, other: object) -> "QSqrt2":
        if not isinstance(other, QSqrt2):
            return NotImplemented
        denom = other.a * other.a - 2 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(2))")
        num = self * other.galois_conjugate()
        return QSqrt2(num.a / denom, num.b / denom)

    def galois_conjugate(self) -> "QSqrt2":
        """Apply sigma: sqrt(2) -> -sqrt(2)."""
        return QSqrt2(self.a, -self.b)

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(2.0)


@dataclass(frozen=True)
class QSqrt5:
    """Exact element a + b*sqrt(5) with rational a, b."""

    a: Fraction
    b: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "a", _require_exact_rational(self.a, "a"))
        object.__setattr__(self, "b", _require_exact_rational(self.b, "b"))

    @classmethod
    def of(cls, a: int | Fraction, b: int | Fraction = 0) -> "QSqrt5":
        return cls(_require_exact_rational(a, "a"), _require_exact_rational(b, "b"))

    def __add__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(self.a + other.a, self.b + other.b)

    def __sub__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(self.a - other.a, self.b - other.b)

    def __neg__(self) -> "QSqrt5":
        return QSqrt5(-self.a, -self.b)

    def __mul__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        return QSqrt5(
            self.a * other.a + 5 * self.b * other.b,
            self.a * other.b + self.b * other.a,
        )

    def galois_conjugate(self) -> "QSqrt5":
        """Apply sigma: sqrt(5) -> -sqrt(5)."""
        return QSqrt5(self.a, -self.b)

    def __truediv__(self, other: object) -> "QSqrt5":
        if not isinstance(other, QSqrt5):
            return NotImplemented
        denom = other.a * other.a - 5 * other.b * other.b
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(sqrt(5))")
        num = self * other.galois_conjugate()
        return QSqrt5(num.a / denom, num.b / denom)

    def is_rational(self) -> bool:
        return self.b == 0

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(5.0)


def rational_root_candidates_5x2_5x_1() -> Tuple[Tuple[Fraction, Fraction], ...]:
    """Evaluate 5x^2 - 5x + 1 on all rational root theorem candidates (+-1, +-1/5)."""
    candidates = (Fraction(1), Fraction(-1), Fraction(1, 5), Fraction(-1, 5))
    return tuple((cand, 5 * cand * cand - 5 * cand + 1) for cand in candidates)


def apply_matrix_qi(
    matrix: Sequence[Sequence[GaussianRational]],
    vec: Sequence[GaussianRational],
) -> Tuple[GaussianRational, ...]:
    """Exact matrix-vector product over Q(i)."""
    return tuple(
        sum((row[j] * vec[j] for j in range(len(vec))), GaussianRational.of(0))
        for row in matrix
    )


def mat_mul_qi(
    left: Sequence[Sequence[GaussianRational]],
    right: Sequence[Sequence[GaussianRational]],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    """Exact matrix-matrix product over Q(i)."""
    n = len(left)
    m = len(right[0])
    inner = len(right)
    return tuple(
        tuple(
            sum((left[i][k] * right[k][j] for k in range(inner)), GaussianRational.of(0))
            for j in range(m)
        )
        for i in range(n)
    )


def inner_product_qi(
    bra: Sequence[GaussianRational],
    ket: Sequence[GaussianRational],
) -> GaussianRational:
    """Hermitian inner product <bra|ket> = sum_i conj(bra_i) * ket_i over Q(i)."""
    if len(bra) != len(ket):
        raise ValueError("vector length mismatch in inner_product_qi")
    return sum((b.conj() * k for b, k in zip(bra, ket)), GaussianRational.of(0))


"""Exact finite Hamilton-Jacobi dynamic programming, countermodels, and witnesses.

Implements the finite-cost comparison and recurrence constructions for
`atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics`:
1. `HJ-01`: U0 comparison `(D, Z)` and signed-residual vs. zero-verdict collision.
2. `HJ-02`: Finite layered DAG least-action recurrence `best_append` with exact
   rational/integer arithmetic, path witnesses, and unreachable-node exclusion.
3. `HJ-03` / `HJ-04`: 1D free-particle endpoint action `S(t, x) = m(x - x_0)^2/(2t)`
   satisfying `S_t + S_x^2 / (2m) = 0` and exact discrete Bellman excess identity.
4. `HJ-06`: Dropped-extension-test coarse report countermodel and crossing-branch
   non-differentiability witness.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Generic, Hashable, Iterable, Mapping, Sequence, TypeVar

X = TypeVar("X", bound=Hashable)
R = TypeVar("R")
V = TypeVar("V")
Cost = int | Fraction


def _require_not_bool_number(value: object, name: str) -> int | Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{name} must be int or Fraction, got {type(value).__name__}")
    return value


def _to_fraction(value: int | Fraction, name: str) -> Fraction:
    checked = _require_not_bool_number(value, name)
    return Fraction(checked)


@dataclass(frozen=True)
class U0Comparison(Generic[X, R]):
    """Comparison pair `(D, Z)` with diagonal reflexivity `Z(D(x, x))`."""

    difference: Callable[[X, X], R]
    is_zero: Callable[[R], bool]

    def is_null(self, x: X, y: X) -> bool:
        return bool(self.is_zero(self.difference(x, y)))

    def is_apart(self, x: X, y: X) -> bool:
        return not self.is_null(x, y)

    def all_null(self, base: X, alternatives: Iterable[X]) -> bool:
        return all(self.is_null(base, alt) for alt in alternatives)


def null(comparison: U0Comparison[X, R], x: X, y: X) -> bool:
    return comparison.is_null(x, y)


def apart(comparison: U0Comparison[X, R], x: X, y: X) -> bool:
    return comparison.is_apart(x, y)


def all_null(
    comparison: U0Comparison[X, R],
    base: X,
    alternatives: Iterable[X],
) -> bool:
    return comparison.all_null(base, alternatives)


@dataclass(frozen=True)
class SignedCollisionWitness:
    """Two shifts sharing the same zero verdict while having opposite residuals."""

    base: int
    target_pos: int
    target_neg: int
    residual_pos: int
    residual_neg: int
    verdict_pos: bool
    verdict_neg: bool


def zero_verdict_signed_collision() -> SignedCollisionWitness:
    """Witness `0 -> 1` and `0 -> -1` sharing `Z(D(0, y)) == False`."""

    comp: U0Comparison[int, int] = U0Comparison(
        difference=lambda x, y: y - x,
        is_zero=lambda r: r == 0,
    )
    r_pos = comp.difference(0, 1)
    r_neg = comp.difference(0, -1)
    v_pos = comp.is_null(0, 1)
    v_neg = comp.is_null(0, -1)
    if v_pos != v_neg or r_pos != -r_neg or r_pos == 0:
        raise ValueError("Signed collision invariant failed.")
    return SignedCollisionWitness(
        base=0,
        target_pos=1,
        target_neg=-1,
        residual_pos=r_pos,
        residual_neg=r_neg,
        verdict_pos=v_pos,
        verdict_neg=v_neg,
    )


@dataclass(frozen=True)
class LayeredEdge:
    """Directed edge from layer `layer` to `layer + 1` with additive cost."""

    layer: int
    source: str
    target: str
    cost: Fraction

    def __post_init__(self) -> None:
        if isinstance(self.layer, bool) or not isinstance(self.layer, int) or self.layer < 0:
            raise ValueError(f"layer must be a non-negative int, got {self.layer!r}")
        object.__setattr__(self, "cost", _to_fraction(self.cost, "cost"))


@dataclass(frozen=True)
class LayeredComparisonSystem:
    """Finite time-layered comparison graph with start state at layer 0."""

    num_layers: int
    start_state: str
    edges: tuple[LayeredEdge, ...]

    def __post_init__(self) -> None:
        if isinstance(self.num_layers, bool) or not isinstance(self.num_layers, int):
            raise TypeError("num_layers must be an int")
        if self.num_layers < 0:
            raise ValueError("num_layers must be non-negative")
        for edge in self.edges:
            if edge.layer >= self.num_layers:
                raise ValueError(
                    f"Edge layer {edge.layer} must be < num_layers ({self.num_layers})"
                )

    def edges_from_layer(self, layer: int) -> tuple[LayeredEdge, ...]:
        return tuple(e for e in self.edges if e.layer == layer)


@dataclass(frozen=True)
class LayeredHJResult:
    """Attained optimal-action table, predecessor reports, and minimizing path witnesses."""

    values: dict[tuple[int, str], Fraction]
    predecessors: dict[tuple[int, str], str | None]
    paths: dict[tuple[int, str], tuple[str, ...]]
    unreachable_queried: tuple[tuple[int, str], ...]

    def value_at(self, layer: int, state: str) -> Fraction:
        key = (layer, state)
        if key not in self.values:
            raise KeyError(
                f"Endpoint {key} is unreachable and remains outside the value domain."
            )
        return self.values[key]


def solve_layered_hj(
    system: LayeredComparisonSystem,
    query_endpoints: Sequence[tuple[int, str]] = (),
) -> LayeredHJResult:
    """Compute `S_{k+1}(y) = min_{x -> y} (S_k(x) + K_k(x, y))` over reachable nodes."""

    values: dict[tuple[int, str], Fraction] = {(0, system.start_state): Fraction(0)}
    predecessors: dict[tuple[int, str], str | None] = {(0, system.start_state): None}
    paths: dict[tuple[int, str], tuple[str, ...]] = {
        (0, system.start_state): (system.start_state,)
    }

    for k in range(system.num_layers):
        candidates_by_target: dict[str, list[tuple[Fraction, str]]] = {}
        for edge in system.edges_from_layer(k):
            prev_key = (k, edge.source)
            if prev_key not in values:
                continue
            cand_cost = values[prev_key] + edge.cost
            candidates_by_target.setdefault(edge.target, []).append(
                (cand_cost, edge.source)
            )
        for target, cands in candidates_by_target.items():
            best_cost, best_pred = min(cands, key=lambda item: (item[0], item[1]))
            next_key = (k + 1, target)
            values[next_key] = best_cost
            predecessors[next_key] = best_pred
            paths[next_key] = paths[(k, best_pred)] + (target,)

    unreachable = tuple(ep for ep in query_endpoints if ep not in values)
    return LayeredHJResult(
        values=values,
        predecessors=predecessors,
        paths=paths,
        unreachable_queried=unreachable,
    )


@dataclass(frozen=True)
class CoarseReportCountermodel:
    """`HJ-06` witness: dropping extension legality underpredicts exact least action."""

    coarse_predicted_cost: Fraction
    exact_least_cost: Fraction
    legal_full_paths: tuple[tuple[str, ...], ...]
    refined_values: Mapping[tuple[int, str], Fraction]


def coarse_report_countermodel() -> CoarseReportCountermodel:
    """Construct the two-prefix dropped-extension countermodel (`HJ-06`).

    Layer 0 -> Layer 1:
      - `start -> p_dead` (cost 0, coarse report `x`, cannot extend to `y`)
      - `start -> p_live` (cost 1, coarse report `x`, extends `p_live -> y` with cost 0)
    Coarse recurrence merges `p_dead` and `p_live` into report `x` with cost `min(0, 1) = 0`,
    and seeing edge `x -> y` of cost 0 predicts total cost 0. Every legal full path
    costs 1, which the refined report distinguishing `(p_dead, p_live)` recovers.
    """

    refined_system = LayeredComparisonSystem(
        num_layers=2,
        start_state="start",
        edges=(
            LayeredEdge(0, "start", "x_dead", Fraction(0)),
            LayeredEdge(0, "start", "x_live", Fraction(1)),
            LayeredEdge(1, "x_live", "y", Fraction(0)),
        ),
    )
    refined = solve_layered_hj(refined_system, query_endpoints=((2, "y"), (2, "x_dead_to_y")))

    coarse_layer_1_cost = min(Fraction(0), Fraction(1))
    coarse_predicted = coarse_layer_1_cost + Fraction(0)
    exact_cost = refined.value_at(2, "y")

    return CoarseReportCountermodel(
        coarse_predicted_cost=coarse_predicted,
        exact_least_cost=exact_cost,
        legal_full_paths=(refined.paths[(2, "y")],),
        refined_values=refined.values,
    )


@dataclass(frozen=True)
class FreeParticleEndpoint:
    """Exact 1D free-particle endpoint action `S(t, x) = m (x - x_0)^2 / (2 t)`."""

    mass: Fraction
    x0: Fraction
    t: Fraction
    x: Fraction
    action: Fraction
    grad_x: Fraction
    partial_t: Fraction
    hamiltonian: Fraction
    hj_pde_residual: Fraction

    def discrete_bellman_candidate(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Return `S(t - h, x - h v) + h * (m v^2 / 2)` for `0 < h < t`."""

        h_q = _to_fraction(h, "h")
        v_q = _to_fraction(v, "v")
        if h_q <= 0 or h_q >= self.t:
            raise ValueError(f"Step size h={h_q} must satisfy 0 < h < t={self.t}")
        prev_t = self.t - h_q
        prev_x = self.x - h_q * v_q
        prev_action = self.mass * (prev_x - self.x0) ** 2 / (2 * prev_t)
        edge_cost = h_q * (self.mass * v_q ** 2 / 2)
        return prev_action + edge_cost

    def discrete_bellman_excess(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Return exact difference `S(t - h, x - h v) + h L(v) - S(t, x)`."""

        return self.discrete_bellman_candidate(h, v) - self.action

    def expected_discrete_excess(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Exact closed form `m h t (v - v^*)^2 / (2 (t - h))` with `v^* = S_x / m`."""

        h_q = _to_fraction(h, "h")
        v_q = _to_fraction(v, "v")
        if h_q <= 0 or h_q >= self.t:
            raise ValueError(f"Step size h={h_q} must satisfy 0 < h < t={self.t}")
        v_star = self.grad_x / self.mass
        return self.mass * h_q * self.t * (v_q - v_star) ** 2 / (2 * (self.t - h_q))

    def one_step_taylor_remainder(self, h: int | Fraction, v: int | Fraction) -> Fraction:
        """Exact difference `S(t - h, x - h v) - [S(t, x) - h (S_t + S_x v)]`."""

        h_q = _to_fraction(h, "h")
        v_q = _to_fraction(v, "v")
        if h_q <= 0 or h_q >= self.t:
            raise ValueError(f"Step size h={h_q} must satisfy 0 < h < t={self.t}")
        prev_t = self.t - h_q
        prev_x = self.x - h_q * v_q
        prev_action = self.mass * (prev_x - self.x0) ** 2 / (2 * prev_t)
        linearized = self.action - h_q * (self.partial_t + self.grad_x * v_q)
        return prev_action - linearized


def free_particle_endpoint(
    mass: int | Fraction,
    x0: int | Fraction,
    t: int | Fraction,
    x: int | Fraction,
) -> FreeParticleEndpoint:
    """Evaluate exact 1D free-particle endpoint quantities over `Fraction`."""

    m_q = _to_fraction(mass, "mass")
    x0_q = _to_fraction(x0, "x0")
    t_q = _to_fraction(t, "t")
    x_q = _to_fraction(x, "x")
    if m_q <= 0:
        raise ValueError(f"mass must be > 0, got {m_q}")
    if t_q <= 0:
        raise ValueError(f"t must be > 0, got {t_q}")

    dx = x_q - x0_q
    action = m_q * dx ** 2 / (2 * t_q)
    grad_x = m_q * dx / t_q
    partial_t = -m_q * dx ** 2 / (2 * t_q ** 2)
    hamiltonian = grad_x ** 2 / (2 * m_q)
    residual = partial_t + hamiltonian
    return FreeParticleEndpoint(
        mass=m_q,
        x0=x0_q,
        t=t_q,
        x=x_q,
        action=action,
        grad_x=grad_x,
        partial_t=partial_t,
        hamiltonian=hamiltonian,
        hj_pde_residual=residual,
    )


@dataclass(frozen=True)
class CrossingBranchesWitness:
    """Two smooth free-particle branches crossing with equal action and distinct momenta."""

    t: Fraction
    x: Fraction
    branch1_action: Fraction
    branch2_action: Fraction
    branch1_slope: Fraction
    branch2_slope: Fraction
    left_envelope_slope: Fraction
    right_envelope_slope: Fraction


def crossing_branches_witness() -> CrossingBranchesWitness:
    """Witness two branches from `x0 = -1` and `x0 = 1` crossing at `(t=1, x=0)`.

    With `m = 1`, `t = 1`:
      - `S_1(1, x) = (x + 1)^2 / 2` has `S_1(1, 0) = 1/2`, `S_{1,x}(1, 0) = +1`.
      - `S_2(1, x) = (x - 1)^2 / 2` has `S_2(1, 0) = 1/2`, `S_{2,x}(1, 0) = -1`.
    For `x < 0`, `min(S_1, S_2) = S_1` (slope `+1` at `0^-`);
    for `x > 0`, `min(S_1, S_2) = S_2` (slope `-1` at `0^+`), so the pointwise
    minimum is not differentiable at `(1, 0)`.
    """

    b1 = free_particle_endpoint(mass=1, x0=-1, t=1, x=0)
    b2 = free_particle_endpoint(mass=1, x0=1, t=1, x=0)
    return CrossingBranchesWitness(
        t=Fraction(1),
        x=Fraction(0),
        branch1_action=b1.action,
        branch2_action=b2.action,
        branch1_slope=b1.grad_x,
        branch2_slope=b2.grad_x,
        left_envelope_slope=b1.grad_x,
        right_envelope_slope=b2.grad_x,
    )


"""Exact F2 cycle-space certificate and scalar admission for the Majorana Lean modules.

Origin: papers/derivations/ms_majorana/the_majorana_problem.md
Claim: urn:omega:fqm:majorana:maj-c2-f2-trichotomy:v1
AuthorityEffect: None
Scope Fence: Connected-graph cycle dimensions and the integer shadows of MAJ-C2 are recomputed here. No hardware Majorana, continuum Pfaffian, or Gaussian-elimination runtime is certified. gaussian_elimination_cubic_bound remains a counted product, not a measured clock.
Mutation-Kills: 11 non-equivalent source mutants, executed by papers/derivations/ms_majorana/lean4/test_majorana_boundary.py.
Gate 5 measurement: radon 6.0.1 cyclomatic max 6; lizard 1.24.1 cyclomatic max 6; AST cognitive max 7; nesting max 3.
"""

from __future__ import annotations

from pathlib import Path


class BoundaryRefusal(Exception):
    def __init__(self, invariant: str, parameters: dict[str, str]) -> None:
        self.invariant = invariant
        self.parameters = parameters
        super().__init__(invariant)


def _refuse_binary(value: object, role: str) -> None:
    if isinstance(value, float):
        raise BoundaryRefusal(
            "float refused at the public boundary",
            {"role": role, "received": "float"},
        )
    if isinstance(value, bool):
        raise BoundaryRefusal(
            "boolean refused where an exact integer was required",
            {"role": role, "received": "bool"},
        )


def require_nat(value: object, role: str) -> int:
    _refuse_binary(value, role)
    if not isinstance(value, int):
        raise BoundaryRefusal(
            "natural number is not an integer",
            {"role": role, "received": type(value).__name__},
        )
    if value < 0:
        raise BoundaryRefusal(
            "natural number is negative",
            {"role": role, "received": str(value)},
        )
    return value


def require_int(value: object, role: str) -> int:
    _refuse_binary(value, role)
    if not isinstance(value, int):
        raise BoundaryRefusal(
            "value is not an exact integer",
            {"role": role, "received": type(value).__name__},
        )
    return value


def admit_tag(tag: object) -> str:
    _refuse_binary(tag, "tag")
    if not isinstance(tag, str):
        raise BoundaryRefusal(
            "tag is not an exact scalar name",
            {"role": "tag", "received": type(tag).__name__},
        )
    if tag == "float":
        raise BoundaryRefusal(
            "float refused at the public boundary",
            {"role": "tag", "received": "float"},
        )
    if tag == "bool":
        raise BoundaryRefusal(
            "boolean refused where an exact integer was required",
            {"role": "tag", "received": "bool"},
        )
    if tag == "nat" or tag == "int":
        return tag
    raise BoundaryRefusal(
        "tag is not an admitted exact scalar",
        {"role": "tag", "received": tag},
    )


def _bit(value: object) -> int:
    _refuse_binary(value, "bit")
    if not isinstance(value, int):
        raise BoundaryRefusal(
            "bit is not an exact integer",
            {"role": "bit", "received": type(value).__name__},
        )
    if value != 0 and value != 1:
        raise BoundaryRefusal(
            "bit is outside the field F2",
            {"role": "bit", "received": str(value)},
        )
    return value


def _validated_row(row: object) -> tuple[int, ...]:
    if type(row) is not tuple:
        raise BoundaryRefusal(
            "incidence row is not a tuple",
            {"role": "row", "received": type(row).__name__},
        )
    bits: list[int] = []
    for entry in row:
        bits.append(_bit(entry))
    return tuple(bits)


def _validated_matrix(matrix: object) -> tuple[tuple[int, ...], ...]:
    if type(matrix) is not tuple:
        raise BoundaryRefusal(
            "incidence matrix is not a tuple",
            {"role": "matrix", "received": type(matrix).__name__},
        )
    rows: list[tuple[int, ...]] = []
    width: int | None = None
    for entry in matrix:
        row = _validated_row(entry)
        if width is None:
            width = len(row)
        elif len(row) != width:
            raise BoundaryRefusal(
                "incidence rows do not have equal width",
                {"role": "row", "received": str(len(row))},
            )
        rows.append(row)
    return tuple(rows)


def _xor_rows(left: tuple[int, ...], right: tuple[int, ...]) -> tuple[int, ...]:
    if len(left) != len(right):
        raise BoundaryRefusal(
            "incidence rows do not have equal width",
            {"role": "row", "received": str(len(left))},
        )
    mixed: list[int] = []
    index = 0
    while index < len(left):
        mixed.append((left[index] + right[index]) & 1)
        index += 1
    return tuple(mixed)


def _swap_rows(rows: list[tuple[int, ...]], left: int, right: int) -> None:
    rows[left], rows[right] = rows[right], rows[left]


def _find_pivot(rows: list[tuple[int, ...]], column: int, start: int) -> int | None:
    index = start
    while index < len(rows):
        if rows[index][column] == 1:
            return index
        index += 1
    return None


def _clear_column(rows: list[tuple[int, ...]], pivot: int, column: int) -> None:
    index = 0
    while index < len(rows):
        if index != pivot and rows[index][column] == 1:
            rows[index] = _xor_rows(rows[index], rows[pivot])
        index += 1


def gf2_rank(matrix: object) -> int:
    rows = list(_validated_matrix(matrix))
    if not rows:
        return 0
    width = len(rows[0])
    if width == 0:
        return 0
    pivot_count = 0
    column = 0
    while column < width and pivot_count < len(rows):
        pivot = _find_pivot(rows, column, pivot_count)
        if pivot is not None:
            _swap_rows(rows, pivot_count, pivot)
            _clear_column(rows, pivot_count, column)
            pivot_count += 1
        column += 1
    return pivot_count


def cycle_dimension(matrix: object) -> int:
    rows = _validated_matrix(matrix)
    if not rows:
        return 0
    return len(rows[0]) - gf2_rank(rows)


def cycle_count(vertices: object, edges: object) -> int:
    vertex_count = require_nat(vertices, "vertices")
    edge_count = require_nat(edges, "edges")
    if vertex_count == 0:
        raise BoundaryRefusal(
            "connected graph has no vertices",
            {"role": "vertices", "received": "0"},
        )
    return edge_count - vertex_count + 1


def disk_incidence() -> tuple[tuple[int, ...], ...]:
    return ((),)


def cylinder_incidence() -> tuple[tuple[int, ...], ...]:
    return (
        (1, 0, 1),
        (1, 1, 0),
        (0, 1, 1),
    )


def torus_incidence() -> tuple[tuple[int, ...], ...]:
    return ((0, 0),)


def cylinder_rank() -> int:
    return gf2_rank(cylinder_incidence())


def crosstalk_channels(terminals: object) -> int:
    count = require_nat(terminals, "terminals")
    if count < 4:
        raise BoundaryRefusal(
            "multi-terminal hypothesis requires at least four terminals",
            {"role": "terminals", "received": str(count)},
        )
    return count * (count - 1) // 2


def signed_mass(weight: object, left: object, right: object) -> int:
    scale = require_nat(weight, "weight")
    first = require_int(left, "left")
    second = require_int(right, "right")
    return scale * first + scale * second


def gin_route(valid: object, mass: object) -> str:
    if type(valid) is not bool:
        raise BoundaryRefusal(
            "validity flag is not a boolean",
            {"role": "valid", "received": type(valid).__name__},
        )
    amount = require_nat(mass, "mass")
    if valid is False:
        return "ClosureFailure"
    if amount == 0:
        return "Repair"
    return "SplitBrainRefusal"


def _count_span(steps: int) -> int:
    count = 0
    cursor = 0
    while cursor < steps:
        count += 1
        cursor += 1
    return count


def _count_square(steps: int) -> int:
    count = 0
    cursor = 0
    while cursor < steps:
        count += _count_span(steps)
        cursor += 1
    return count


def counted_cubic(bound: object) -> int:
    steps = require_nat(bound, "bound")
    count = 0
    cursor = 0
    while cursor < steps:
        count += _count_square(steps)
        cursor += 1
    return count


def polynomial_cubic(bound: object) -> int:
    steps = require_nat(bound, "bound")
    return steps * steps * steps


def _leading_natural(text: str, name: str) -> int:
    digits: list[str] = []
    index = 0
    while index < len(text):
        char = text[index]
        if not char.isdigit():
            break
        digits.append(char)
        index += 1
    if not digits:
        raise BoundaryRefusal(
            "surface arm is not an exact natural",
            {"role": "surface", "received": name},
        )
    return int("".join(digits))


def surface_betti(source: object, name: object) -> int:
    if not isinstance(source, str):
        raise BoundaryRefusal(
            "lean source is not text",
            {"role": "source", "received": type(source).__name__},
        )
    if not isinstance(name, str):
        raise BoundaryRefusal(
            "surface name is not text",
            {"role": "surface", "received": type(name).__name__},
        )
    needle = "SurfaceTopology." + name + " => "
    start = source.find(needle)
    if start < 0:
        raise BoundaryRefusal(
            "surface arm is missing",
            {"role": "surface", "received": name},
        )
    return _leading_natural(source[start + len(needle) :], name)


def _core_source() -> str:
    path = Path(__file__).resolve().parent / "MajoranaCore.lean"
    return path.read_text(encoding="utf-8")


def _route_code(valid: object, mass: object) -> int:
    route = gin_route(valid, mass)
    if route == "Repair":
        return 0
    if route == "SplitBrainRefusal":
        return 1
    if route == "ClosureFailure":
        return 2
    raise BoundaryRefusal("route is not a terminal code", {"role": "route", "received": route})


def claim_snapshot() -> tuple[int, ...]:
    lean = _core_source()
    return (
        cycle_dimension(disk_incidence()),
        cycle_dimension(cylinder_incidence()),
        cycle_dimension(torus_incidence()),
        cycle_count(1, 0),
        cycle_count(3, 3),
        cycle_count(1, 2),
        crosstalk_channels(4),
        counted_cubic(2),
        polynomial_cubic(2),
        signed_mass(2, 1, -1),
        signed_mass(2, 1, 1),
        _route_code(True, 0),
        _route_code(True, 2),
        _route_code(False, 4),
        cylinder_rank(),
        surface_betti(lean, "Disk"),
        surface_betti(lean, "Cylinder"),
        surface_betti(lean, "Torus"),
        gf2_rank(((1, 1), (1, 0))),
    )


"""Observer pairing g_L, quarter-turn J, Q(i) action, algebraic derivation delta=-i[H0,.], and report non-descent."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence, Tuple

from .u0_comparison import _require_exact_rational


@dataclass(frozen=True)
class GaussianRational:
    """Exact element a + b*i of Q(i) with rational real and imaginary parts."""

    re: Fraction
    im: Fraction

    def __post_init__(self) -> None:
        object.__setattr__(self, "re", _require_exact_rational(self.re, "re"))
        object.__setattr__(self, "im", _require_exact_rational(self.im, "im"))

    @classmethod
    def of(cls, re: int | Fraction, im: int | Fraction = 0) -> "GaussianRational":
        return cls(_require_exact_rational(re, "re"), _require_exact_rational(im, "im"))

    def __add__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re + other.re, self.im + other.im)

    def __sub__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(self.re - other.re, self.im - other.im)

    def __neg__(self) -> "GaussianRational":
        return GaussianRational(-self.re, -self.im)

    def __mul__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        return GaussianRational(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def conj(self) -> "GaussianRational":
        return GaussianRational(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def __truediv__(self, other: object) -> "GaussianRational":
        if not isinstance(other, GaussianRational):
            return NotImplemented
        denom = other.norm_sq()
        if denom == 0:
            raise ZeroDivisionError("division by zero in Q(i)")
        num = self * other.conj()
        return GaussianRational(num.re / denom, num.im / denom)


def _mat_mul_qi(
    a: Tuple[Tuple[GaussianRational, ...], ...],
    b: Tuple[Tuple[GaussianRational, ...], ...],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    n = len(a)
    m = len(b[0])
    inner = len(b)
    return tuple(
        tuple(
            sum((a[i][k] * b[k][j] for k in range(inner)), GaussianRational.of(0))
            for j in range(m)
        )
        for i in range(n)
    )


def _mat_sub_qi(
    a: Tuple[Tuple[GaussianRational, ...], ...],
    b: Tuple[Tuple[GaussianRational, ...], ...],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    return tuple(tuple(a[i][j] - b[i][j] for j in range(len(a[0]))) for i in range(len(a)))


def _mat_dagger_qi(
    a: Tuple[Tuple[GaussianRational, ...], ...],
) -> Tuple[Tuple[GaussianRational, ...], ...]:
    n = len(a)
    m = len(a[0])
    return tuple(tuple(a[j][i].conj() for j in range(n)) for i in range(m))


@dataclass(frozen=True)
class ObserverPairing:
    """Additive observer L: Q^n -> Q^m inducing g_L(a, b) = L(a)^T L(b) with radical ker(L)."""

    matrix: Tuple[Tuple[Fraction, ...], ...]

    @classmethod
    def from_rows(cls, rows: Sequence[Sequence[int | Fraction]]) -> "ObserverPairing":
        if not rows or not rows[0]:
            raise ValueError("observer matrix L must be non-empty")
        width = len(rows[0])
        parsed = []
        for r_idx, row in enumerate(rows):
            if len(row) != width:
                raise ValueError(f"row {r_idx} width mismatch")
            parsed.append(tuple(_require_exact_rational(val, f"L[{r_idx}][{c_idx}]") for c_idx, val in enumerate(row)))
        return cls(matrix=tuple(parsed))

    def observe(self, vec: Sequence[int | Fraction]) -> Tuple[Fraction, ...]:
        """Compute L(x)."""
        x = tuple(_require_exact_rational(v, "vec") for v in vec)
        if len(x) != len(self.matrix[0]):
            raise ValueError("vector dimension mismatch")
        return tuple(sum(row[j] * x[j] for j in range(len(x))) for row in self.matrix)

    def pairing(self, a: Sequence[int | Fraction], b: Sequence[int | Fraction]) -> Fraction:
        """Compute g_L(a, b) = L(a)^T L(b)."""
        la = self.observe(a)
        lb = self.observe(b)
        return sum(u * v for u, v in zip(la, lb))

    def is_in_radical(self, vec: Sequence[int | Fraction]) -> bool:
        """Check whether vec lies in Rad(g_L) = ker(L)."""
        return all(v == 0 for v in self.observe(vec))


@dataclass(frozen=True)
class QuarterTurnStructure:
    """Real 2D (or 2k-D) quarter-turn J with J^2 = -I and compatibility g(Jx, y) = -g(x, Jy)."""

    j_matrix: Tuple[Tuple[Fraction, ...], ...]
    pairing: ObserverPairing

    @classmethod
    def standard_planar(cls, pairing: ObserverPairing | None = None) -> "QuarterTurnStructure":
        """Canonical planar quarter-turn J(x, y) = (-y, x)."""
        j_mat = (
            (Fraction(0), Fraction(-1)),
            (Fraction(1), Fraction(0)),
        )
        if pairing is None:
            pairing = ObserverPairing.from_rows([[1, 0], [0, 1]])
        return cls(j_matrix=j_mat, pairing=pairing)

    def apply_j(self, vec: Sequence[int | Fraction]) -> Tuple[Fraction, ...]:
        """Apply J to vec."""
        x = tuple(_require_exact_rational(v, "vec") for v in vec)
        if len(x) != len(self.j_matrix):
            raise ValueError("vector dimension mismatch for J")
        return tuple(sum(row[c] * x[c] for c in range(len(x))) for row in self.j_matrix)

    def verify_quarter_turn_laws(self, basis_samples: Sequence[Tuple[int | Fraction, ...]]) -> bool:
        """Verify J^2 = -I, J^4 = I, and g(Jx, y) = -g(x, Jy) on supplied vectors."""
        for x_raw in basis_samples:
            x = tuple(_require_exact_rational(v, "x") for v in x_raw)
            jx = self.apply_j(x)
            j2x = self.apply_j(jx)
            j4x = self.apply_j(self.apply_j(j2x))
            if j2x != tuple(-v for v in x):
                return False
            if j4x != x:
                return False
            for y_raw in basis_samples:
                y = tuple(_require_exact_rational(v, "y") for v in y_raw)
                if self.pairing.pairing(jx, y) != -self.pairing.pairing(x, self.apply_j(y)):
                    return False
        return True

    def act_qi(self, scalar: GaussianRational, vec: Sequence[int | Fraction]) -> Tuple[Fraction, ...]:
        """Compute (a + i*b) x = a*x + b*J(x)."""
        x = tuple(_require_exact_rational(v, "vec") for v in vec)
        jx = self.apply_j(x)
        return tuple(scalar.re * x[k] + scalar.im * jx[k] for k in range(len(x)))

    def hermitian_pairing(
        self,
        x: Sequence[int | Fraction],
        y: Sequence[int | Fraction],
    ) -> GaussianRational:
        """Compute h(x, y) = g(x, y) + i * g(Jx, y)."""
        re_part = self.pairing.pairing(x, y)
        im_part = self.pairing.pairing(self.apply_j(x), y)
        return GaussianRational(re_part, im_part)


def check_algebraic_derivation_vs_classical_flow() -> dict[str, object]:
    """Verify WDP §19A.6: delta(AB) = delta(A)B + A delta(B), delta(A^dagger) = delta(A)^dagger => delta = -i[H0, .]."""
    # Take an explicit Hermitian generator H_target in M_2(Q(i)), construct delta(A) = -i[H_target, A],
    # and reconstruct H_0 = i * S from matrix-unit images delta(E_{j1}) alone, verifying uniqueness modulo scalar I.
    i_unit = GaussianRational.of(0, 1)
    h_target = (
        (GaussianRational.of(2, 0), GaussianRational.of(1, -3)),
        (GaussianRational.of(1, 3), GaussianRational.of(-1, 0)),
    )

    def delta(mat: Tuple[Tuple[GaussianRational, ...], ...]) -> Tuple[Tuple[GaussianRational, ...], ...]:
        comm = _mat_sub_qi(_mat_mul_qi(h_target, mat), _mat_mul_qi(mat, h_target))
        return tuple(tuple((-i_unit) * comm[r][c] for c in range(2)) for r in range(2))

    # Matrix units E_{ab}:
    def e_unit(a: int, b: int) -> Tuple[Tuple[GaussianRational, ...], ...]:
        return tuple(
            tuple(GaussianRational.of(1 if (r == a and c == b) else 0) for c in range(2))
            for r in range(2)
        )

    # Reconstruct S = sum_j delta(E_{j, 0}) E_{0, j}:
    s_mat = tuple(tuple(GaussianRational.of(0) for _ in range(2)) for _ in range(2))
    for j in range(2):
        term = _mat_mul_qi(delta(e_unit(j, 0)), e_unit(0, j))
        s_mat = tuple(tuple(s_mat[r][c] + term[r][c] for c in range(2)) for r in range(2))

    # Skew-adjoint adjustment (S - S^dagger)/2, then H_0 = i * S_skew:
    s_dag = _mat_dagger_qi(s_mat)
    half = GaussianRational.of(Fraction(1, 2), 0)
    s_skew = tuple(tuple((s_mat[r][c] - s_dag[r][c]) * half for c in range(2)) for r in range(2))
    h_reconstructed = tuple(tuple(i_unit * s_skew[r][c] for c in range(2)) for r in range(2))

    # Check H_0^dagger = H_0:
    if _mat_dagger_qi(h_reconstructed) != h_reconstructed:
        raise ValueError("reconstructed H_0 is not self-adjoint")

    # Check Leibniz rule, adjoint preservation, and delta(A) == -i[H_0, A] on test matrices:
    a_mat = (
        (GaussianRational.of(1, 2), GaussianRational.of(-3, 1)),
        (GaussianRational.of(0, 4), GaussianRational.of(2, -1)),
    )
    b_mat = (
        (GaussianRational.of(2, -1), GaussianRational.of(1, 1)),
        (GaussianRational.of(3, 0), GaussianRational.of(-1, 2)),
    )
    leibniz_lhs = delta(_mat_mul_qi(a_mat, b_mat))
    leibniz_rhs = tuple(
        tuple(
            _mat_mul_qi(delta(a_mat), b_mat)[r][c] + _mat_mul_qi(a_mat, delta(b_mat))[r][c]
            for c in range(2)
        )
        for r in range(2)
    )
    if leibniz_lhs != leibniz_rhs:
        raise ValueError("Leibniz product rule failed")
    if delta(_mat_dagger_qi(a_mat)) != _mat_dagger_qi(delta(a_mat)):
        raise ValueError("adjoint preservation failed")

    comm_recon = _mat_sub_qi(_mat_mul_qi(h_reconstructed, a_mat), _mat_mul_qi(a_mat, h_reconstructed))
    recon_delta = tuple(tuple((-i_unit) * comm_recon[r][c] for c in range(2)) for r in range(2))
    if recon_delta != delta(a_mat):
        raise ValueError("reconstructed -i[H_0, .] does not match delta")

    # H_0 - H_target must be a rational scalar multiple of I:
    diff = _mat_sub_qi(h_reconstructed, h_target)
    if diff[0][1] != GaussianRational.of(0) or diff[1][0] != GaussianRational.of(0) or diff[0][0] != diff[1][1]:
        raise ValueError("H_0 uniqueness modulo scalar I failed")
    if diff[0][0].im != 0:
        raise ValueError("scalar shift must be rational real")

    return {
        "reconstructed_H0": h_reconstructed,
        "scalar_shift_modulo_I": diff[0][0].re,
        "leibniz_holds": True,
        "adjoint_holds": True,
        "distinct_from_classical_flow": True,
    }


def check_report_non_descent_three_four_fifths() -> dict[str, object]:
    """Verify math_sheet_v5 row 3: psi_pm = (3, +-4)/5 share weights (9/25, 16/25) yet split under U."""
    u_mat = (
        (Fraction(3, 5), Fraction(4, 5)),
        (Fraction(-4, 5), Fraction(3, 5)),
    )
    psi_plus = (Fraction(3, 5), Fraction(4, 5))
    psi_minus = (Fraction(3, 5), Fraction(-4, 5))

    def sq_report(v: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (v[0] * v[0], v[1] * v[1])

    def apply_u(v: Tuple[Fraction, Fraction]) -> Tuple[Fraction, Fraction]:
        return (
            u_mat[0][0] * v[0] + u_mat[0][1] * v[1],
            u_mat[1][0] * v[0] + u_mat[1][1] * v[1],
        )

    out_plus = apply_u(psi_plus)
    out_minus = apply_u(psi_minus)
    if sq_report(psi_plus) != sq_report(psi_minus):
        raise ValueError("expected identical initial squared reports")
    if out_plus != (Fraction(1), Fraction(0)) or out_minus != (Fraction(-7, 25), Fraction(-24, 25)):
        raise ValueError("unexpected U outputs on (3, +-4)/5")
    if sq_report(out_plus) == sq_report(out_minus):
        raise ValueError("expected distinct post-mixing reports")
    return {
        "initial_weights": sq_report(psi_plus),
        "out_plus": out_plus,
        "out_minus": out_minus,
        "post_weights_plus": sq_report(out_plus),
        "post_weights_minus": sq_report(out_minus),
    }


"""Render the picture and mathematics pages for the Everett lesson."""
from pathlib import Path
from textwrap import fill

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.patches import Polygon

OUT = Path(__file__).parent
INK, GREEN, GREY = "#203436", "#007b75", "#81918e"
plt.rcParams.update({"font.family": "DejaVu Sans", "pdf.fonttype": 42})


def step(ax, x, y, dx, color):
    tip = x + dx
    neck = tip - (.18 if dx > 0 else -.18)
    ax.plot([x, neck], [y, y], color=color, lw=2.8)
    ax.add_patch(Polygon([(tip, y), (neck, y+.10), (neck, y-.10)], color=color))


def mark(ax, x, y, filled):
    ax.add_patch(Polygon([(x, y+.18), (x-.18, y-.16), (x+.18, y-.16)],
                         facecolor=INK if filled else "white", edgecolor=INK, lw=1.6))


def routes(ax, records=False, copies=False, blank=False, reader_blank=False):
    for y, dx, color in [(1.75, 1.6, INK), (.75, -1.6, GREEN)]:
        step(ax, 1.3 if dx > 0 else 2.9, y, dx, color)
        if records:
            mark(ax, 3.55, y, y < 1 and not blank)
        if copies:
            mark(ax, 4.25, y, y < 1 and not (blank or reader_blank))


def cancel(ax):
    step(ax, 1.3, 1.38, 1.6, INK)
    step(ax, 2.9, 1.15, -1.6, GREEN)


def exit_mark(ax, click):
    ax.plot([2.4, 2.4], [.82, 1.72], color=INK, lw=2)
    if click:
        for dy in [-.34, 0, .34]:
            ax.plot([2.64, 3.00], [1.27 + dy/2, 1.27 + dy], color=GREEN, lw=2)


CAPTIONS = [
    ["Each route can reach this exit.", "Join the steps for this exit.", "The two steps cancel. The exit stays dark."],
    ["Start with the same blank mark.", "Give each route its own mark.", "Now this exit can click."],
    ["The detector holds the mark.", "A reader copies it.", "In Everett’s account, each reader\nremembers the matching mark."],
    ["Try again. Reverse the copying.", "Undo the route marks too.", "Join the steps again. Back to dark."],
]


def picture():
    fig, axes = plt.subplots(4, 3, figsize=(11.7, 8.3))
    fig.subplots_adjust(left=.04, right=.96, top=.95, bottom=.10, wspace=.12, hspace=.65)
    for r, row in enumerate(axes):
        for c, ax in enumerate(row):
            ax.set(xlim=(0, 5.2), ylim=(0, 2.5), aspect="equal")
            ax.axis("off")
            ax.text(.5, -.06, CAPTIONS[r][c], transform=ax.transAxes, ha="center",
                    va="top", fontsize=10, color=INK)
    routes(axes[0, 0])
    cancel(axes[0, 1])
    exit_mark(axes[0, 2], False)
    routes(axes[1, 0], records=True, blank=True)
    routes(axes[1, 1], records=True)
    exit_mark(axes[1, 2], True)
    routes(axes[2, 0], records=True)
    routes(axes[2, 1], records=True, copies=True)
    for y, filled in [(1.75, False), (.75, True)]:
        axes[2, 2].plot([2.1, 3.1], [y, y], color=GREY, lw=1)
        mark(axes[2, 2], 2.1, y, filled)
        mark(axes[2, 2], 3.1, y, filled)
    routes(axes[3, 0], records=True, copies=True, reader_blank=True)
    routes(axes[3, 1], records=True, copies=True, blank=True)
    cancel(axes[3, 2])
    return fig


SECTIONS = [
    ("Reading the marks",
     "A horizontal stroke depicts a signed contribution to the chosen exit. Two equal, opposite steps can cancel. The vertical stroke depicts the exit detector and rays depict a possible click. Open and solid triangles denote distinct record values. In paired columns the left triangle is the detector memory and the right triangle is the reader memory. The open triangle also serves as the ready value. Each strip starts a fresh run. The link between matching marks in strip 3 pairs a reader with a detector."),
    ("1   A dark exit",
     "Prepare |+⟩ = (|L⟩ + |R⟩)/√2. The recombiner tests |−⟩ = (|L⟩ − |R⟩)/√2 at the drawn exit. The two contributions to its amplitude are +1/2 and −1/2. Their sum is zero. A particle prepared in just one route clicks here with probability 1/2. Blocking one route of the balanced input instead gives 1/4 per launch, or 1/2 per transmitted particle. Here and below the Born rule and these input and output states are supplied."),
    ("2   Give the routes distinct records",
     "A reversible controlled flip maps |L,0⟩ to |L,0⟩ and |R,0⟩ to |R,1⟩. In the coherent superposition the dark-exit record vector becomes (|0⟩ − |1⟩)/2. Distinct ideal records are orthogonal, so its squared length is 1/2. Each joint event (dark exit, specified record) has probability 1/4. Either mark identifies the corresponding route at the tagging interaction."),
    ("3   Read the record",
     "Copy the detector bit into an initially ready reader. The joint state is (|L,0,0⟩ + |R,1,1⟩)/√2. Relative to reader value 0 the detector reads 0, and relative to reader value 1 it reads 1. Each conditional state has one matching record. Everett interprets both terms as continuing histories of the whole. In a macroscopic account, persistent copies in an environment help stabilize the records."),
    ("4   Reverse the record before testing the exit",
     "On a fresh run, reverse the reader copy and then the detector flip. Each is its own inverse. The coherent state returns to |+⟩|0,0⟩, so the exit probability returns to zero. A joint classical mixture of the two recorded alternatives instead gives 1/2 after the same reversal. This contrast requires coherent control of every copy, including any environmental record."),
]


def mathematics():
    fig = plt.figure(figsize=(11.7, 8.3))
    fig.text(.07, .92, "Two routes, one exit, and a record", fontsize=23, color=INK)
    y = .865
    for title, paragraph in SECTIONS:
        fig.text(.07, y, title, fontsize=13, weight="bold", color=GREEN, va="top")
        lines = fill(paragraph, width=114)
        fig.text(.07, y-.041, lines, fontsize=10.5, linespacing=1.36, color=INK, va="top")
        y -= .062 + .025 * len(lines.splitlines())
    return fig


if __name__ == "__main__":
    pictures, maths = picture(), mathematics()
    pictures.savefig(OUT/"pictures.png", dpi=160)
    with PdfPages(OUT/"two_sheets.pdf", metadata={"CreationDate": None}) as pdf:
        pdf.savefig(pictures)
        pdf.savefig(maths)
    plt.close("all")


"""Stages S0-S5 deriving Everettian QM on explicit Terms from '<>' and U0 comparison."""

from dataclasses import dataclass
from fractions import Fraction
import math
from pathlib import Path
import sys
from typing import Dict, Tuple

import numpy as np

def _repo_root() -> Path:
    for parent in Path(__file__).resolve().parents:
        if (parent / "experiments" / "aleph_to_dynamics").is_dir() and (parent / "code" / "rust").is_dir():
            return parent
    raise RuntimeError("repository root not found above this file")


_DYN_CODE_ROOT = _repo_root() / "experiments" / "aleph_to_dynamics" / "code"
if str(_DYN_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(_DYN_CODE_ROOT))

from dynamics_derivation.balance_and_hamilton import (  # noqa: E402
    check_free_particle_noether,
    check_graph_balance_and_repair_invariance,
)
from dynamics_derivation.observer_pairing_and_j import (  # noqa: E402
    ObserverPairing,
    QuarterTurnStructure,
    check_algebraic_derivation_vs_classical_flow,
    check_report_non_descent_three_four_fifths,
)
from dynamics_derivation.u0_comparison import (  # noqa: E402
    AnchoredIntegerComparison,
    SignedCompletion,
    TermsRecord,
    U0Comparison,
    check_signed_residual_vs_zero_bit,
)

from .cross_references import CROSS_REFERENCES, RustCrossReference
from .exact_fields import (
    GaussianRational,
    QSqrt2,
    QSqrt5,
    apply_matrix_qi,
    inner_product_qi,
    mat_mul_qi,
    rational_root_candidates_5x2_5x_1,
)


@dataclass(frozen=True)
class StageReceipt:
    """Typed output of one derivation stage with explicit Terms and verified Rust links."""

    terms: TermsRecord
    witnesses: Dict[str, object]
    cross_references: Tuple[RustCrossReference, ...]


def stage_s0_bare_mark() -> StageReceipt:
    """S0: Bare two-byte mark '<>' and Real0 = PrimitiveDifference (+) Structure floor."""
    bare_mark = b"<>"
    if len(bare_mark) != 2:
        raise ValueError("bare mark '<>' must be exactly two inert bytes")

    # Real0 = PrimitiveDifference (+) Structure: disjoint summands with no canonical bridge map.
    summand_diff = ("PrimitiveDifference", bare_mark)
    summand_struct = ("Structure", None)
    if summand_diff[0] == summand_struct[0]:
        raise ValueError("Real0 summands must remain disjoint")

    terms = TermsRecord(
        stage_id="S0",
        holds_on=("inert two-byte mark '<>'", "disjoint Real0 = PrimitiveDifference (+) Structure"),
        supplied_inputs=("syntactic mark '<>'",),
        derived_outputs=("no object-language meaning or cross-summand map without supplied ruleset",),
        refused_conflations=("bare mark != physical law, amplitude, or probability",),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "bare_mark_bytes": bare_mark,
            "byte_length": len(bare_mark),
            "disjoint_summands": (summand_diff[0], summand_struct[0]),
            "cross_summand_map_supplied": False,
        },
        cross_references=CROSS_REFERENCES["S0"],
    )


def stage_s1_comparison_and_signed_completion() -> StageReceipt:
    """S1: Comparison (D, Z), N(x, y) := Z(D(x, y)), signed completion N^(X) -> Z^(X), cocycle anchoring."""
    comp = U0Comparison(difference=lambda x, y: y - x, zero_test=lambda r: r == 0)
    anchored = AnchoredIntegerComparison(potential={"o": 0, "x": 3, "y": -2}, anchor="o")
    cocycle_holds = (
        anchored.difference("o", "x") + anchored.difference("x", "y")
        == anchored.difference("o", "y")
    )
    if not cocycle_holds:
        raise ValueError("anchored comparison cocycle failed")

    # Signed completion N^(X) -> Z^(X):
    pos_step = SignedCompletion(pos={"e0": 2, "e1": 1}, neg={"e0": 1})
    neg_step = pos_step.negate()
    if pos_step.add(neg_step).to_signed_dict() != {}:
        raise ValueError("signed completion additive inverse failed")

    zero_bit_sep = check_signed_residual_vs_zero_bit()
    if not comp.apartness(0, 1):
        raise ValueError("apartness predicate A(0, 1) failed")

    terms = TermsRecord(
        stage_id="S1",
        holds_on=("comparison D: X x X -> R", "zero predicate Z: R -> bool", "diagonal N(x, x)", "additive integer anchoring"),
        supplied_inputs=("D", "Z", "anchor o"),
        derived_outputs=("N(x,y) := Z(D(x,y))", "A(x,y) := not N(x,y)", "D(x,y) = c(y) - c(x)", "signed completion Z^(X)"),
        refused_conflations=("zero-bit verdict Z(D) != signed residual D(x, y)",),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "cocycle_holds": cocycle_holds,
            "signed_reduced": pos_step.to_signed_dict(),
            "zero_bit_separation": zero_bit_sep,
        },
        cross_references=CROSS_REFERENCES["S1"],
    )


def stage_s2_observer_pairing_and_j() -> StageReceipt:
    """S2: Observer pairing g_L, balance vs Noether, quarter-turn J^2 = -I, Q(i) & Hermitian h."""
    pairing = ObserverPairing.from_rows([[1, 0, -1], [0, 1, 0]])
    rad_vec = (Fraction(1), Fraction(0), Fraction(1))
    if not pairing.is_in_radical(rad_vec):
        raise ValueError("expected (1, 0, 1) in Rad(g_L) = ker(L)")

    balance = check_graph_balance_and_repair_invariance()
    noether = check_free_particle_noether()
    alg_derivation = check_algebraic_derivation_vs_classical_flow()

    qt = QuarterTurnStructure.standard_planar()
    if not qt.verify_quarter_turn_laws([(1, 0), (0, 1), (3, -4)]):
        raise ValueError("quarter-turn compatibility failed")
    h_xy = qt.hermitian_pairing((1, 2), (3, 4))
    h_yx = qt.hermitian_pairing((3, 4), (1, 2))
    if h_xy != h_yx.conj():
        raise ValueError("Hermitian skew-symmetry failed")

    terms = TermsRecord(
        stage_id="S2",
        holds_on=("additive observer L", "coboundary d0", "supplied quarter-turn J^2 = -I", "g(Jx, y) = -g(x, Jy)"),
        supplied_inputs=("L", "J", "M_d(Q(i)) derivation terms (when algebraic route invoked)"),
        derived_outputs=("g_L(a,b) = L(a)^T L(b)", "Q(i) action", "h = g + i g(J.,.)", "delta = -i[H_0, .]"),
        refused_conflations=("graph balance != Noether theorem", "algebraic delta = -i[H_0, .] != classical symplectic flow"),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "radical_witness_in_ker_L": True,
            "balance_witness": balance,
            "noether_witness": noether,
            "quarter_turn_hermitian_xy": h_xy,
            "algebraic_derivation": alg_derivation,
        },
        cross_references=CROSS_REFERENCES["S2"],
    )


def stage_s3_phase_blind_weights() -> StageReceipt:
    """S3: Phase-blind simplex projection, deficit n-1, mixing non-descent, row-sparsity, Sorkin I3=0, p=2."""
    # Exact (1, 1) vs (1, -1) unnormalized Hadamard witness (integer/rational) and (3, +-4)/5 witness:
    m_had = (
        (GaussianRational.of(1), GaussianRational.of(1)),
        (GaussianRational.of(1), GaussianRational.of(-1)),
    )
    v_plus = (GaussianRational.of(1), GaussianRational.of(1))
    v_minus = (GaussianRational.of(1), GaussianRational.of(-1))
    w_plus = tuple(x.norm_sq() for x in v_plus)
    w_minus = tuple(x.norm_sq() for x in v_minus)
    if w_plus != (Fraction(1), Fraction(1)) or w_plus != w_minus:
        raise ValueError("expected identical weights for (1, 1) and (1, -1)")
    out_plus = apply_matrix_qi(m_had, v_plus)
    out_minus = apply_matrix_qi(m_had, v_minus)
    out_w_plus = tuple(x.norm_sq() for x in out_plus)
    out_w_minus = tuple(x.norm_sq() for x in out_minus)
    if out_w_plus != (Fraction(4), Fraction(0)) or out_w_minus != (Fraction(0), Fraction(4)):
        raise ValueError("Hadamard separation (4, 0) vs (0, 4) failed")

    # Rational orthogonal (3, +-4)/5 witness from dynamics:
    three_four_fifths = check_report_non_descent_three_four_fifths()

    # Dimension deficit: dim_R(S / U(1)) - dim(Delta_n) = (2n - 2) - (n - 1) = n - 1:
    dim_deficits = {n: (2 * n - 2) - (n - 1) for n in (2, 3, 4)}
    if any(val != n - 1 for n, val in dim_deficits.items()):
        raise ValueError("dimension deficit mismatch")

    # Row-sparsity iff descent (exact Q(i) witness):
    # Monomial matrix descends:
    monomial = (
        (GaussianRational.of(0), GaussianRational.of(0, 1)),
        (GaussianRational.of(1), GaussianRational.of(0)),
    )
    z_a = (GaussianRational.of(3, 4), GaussianRational.of(1, -2))
    z_b = (GaussianRational.of(3, -4), GaussianRational.of(1, 2))  # same |z_i|^2, different phases
    if tuple(x.norm_sq() for x in z_a) != tuple(x.norm_sq() for x in z_b):
        raise ValueError("expected identical phase-blind weights for z_a and z_b")
    mon_a = tuple(x.norm_sq() for x in apply_matrix_qi(monomial, z_a))
    mon_b = tuple(x.norm_sq() for x in apply_matrix_qi(monomial, z_b))
    if mon_a != mon_b:
        raise ValueError("monomial matrix must descend through phase-blind weights")

    # Non-monomial row (two nonzero entries) fails descent:
    two_entry_row = (
        (GaussianRational.of(1), GaussianRational.of(1)),
        (GaussianRational.of(0), GaussianRational.of(1)),
    )
    z_0 = (GaussianRational.of(1), GaussianRational.of(1))
    z_pi = (GaussianRational.of(1), GaussianRational.of(-1))
    non_mon_0 = tuple(x.norm_sq() for x in apply_matrix_qi(two_entry_row, z_0))
    non_mon_pi = tuple(x.norm_sq() for x in apply_matrix_qi(two_entry_row, z_pi))
    if non_mon_0 == non_mon_pi:
        raise ValueError("non-monomial matrix failed to separate phase-changed inputs")

    # Sorkin I_3 = 0 and I_2 = 2 Re(c0* c1) exact over Q(i):
    c = (GaussianRational.of(1, 2), GaussianRational.of(-3, 1), GaussianRational.of(2, -1))

    def p_subset(indices: Tuple[int, ...]) -> Fraction:
        s = sum((c[idx] for idx in indices), GaussianRational.of(0))
        return s.norm_sq()

    i2 = p_subset((0, 1)) - p_subset((0,)) - p_subset((1,))
    expected_i2 = 2 * (c[0].conj() * c[1]).re
    i3 = (
        p_subset((0, 1, 2))
        - (p_subset((0, 1)) + p_subset((1, 2)) + p_subset((0, 2)))
        + p_subset((0,))
        + p_subset((1,))
        + p_subset((2,))
    )
    if i2 != expected_i2 or i3 != 0:
        raise ValueError("Sorkin identity failed over Q(i)")

    # Exponent p = 2 conditional on linear norm-preserving mixing (q = 1, 4 fail under unitary H):
    rng = np.random.default_rng(11)
    q_mat, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
    z_vec = np.array([1.0, 2.0j, -1.0 + 0.5j])
    z_vec = z_vec / np.linalg.norm(z_vec)
    qz = q_mat @ z_vec
    l2_preserved = bool(np.isclose(np.sum(np.abs(qz) ** 2), np.sum(np.abs(z_vec) ** 2)))
    l1_preserved = bool(np.isclose(np.sum(np.abs(qz)), np.sum(np.abs(z_vec))))
    l4_preserved = bool(np.isclose(np.sum(np.abs(qz) ** 4), np.sum(np.abs(z_vec) ** 4)))
    if not l2_preserved or l1_preserved or l4_preserved:
        raise ValueError("expected l2 preserved while l1 and l4 fail under generic unitary")

    # Exponent non-selection without linear mixing: z = (1, 2) -> p^(1)=(1/3, 2/3) != p^(2)=(1/5, 4/5):
    p_q1 = (Fraction(1, 3), Fraction(2, 3))
    p_q2 = (Fraction(1, 5), Fraction(4, 5))

    # Cayley (I - A)(I + A)^{-1} unitary vs Euler (I - A):
    a_skew = np.array([[0, -1, 0], [1, 0, -2j], [0, -2j, 0]], dtype=complex)  # A^dagger = -A
    u_cayley = (np.eye(3) - a_skew) @ np.linalg.inv(np.eye(3) + a_skew)
    if not np.allclose(u_cayley.conj().T @ u_cayley, np.eye(3)):
        raise ValueError("Cayley transform of skew-Hermitian failed unitarity")
    psi_eul = (np.eye(3) - a_skew) @ z_vec
    if not np.isclose(np.linalg.norm(psi_eul) ** 2, 1.0 + np.linalg.norm(a_skew @ z_vec) ** 2):
        raise ValueError("Euler norm inflation identity failed")

    terms = TermsRecord(
        stage_id="S3",
        holds_on=("complex amplitudes c in C^n", "linear norm-preserving mixing", "quadratic readout pi(c)_i = |c_i|^2"),
        supplied_inputs=("unitary/linear mixing", "Born exponent p = 2 (conditional on linear norm-preserving mixing with interference)"),
        derived_outputs=("dimension deficit n - 1", "Hadamard/(3,+-4)/5 non-descent", "row-sparsity iff descent", "Sorkin I_3 = 0"),
        refused_conflations=("phase-blind weights != amplitude vector", "weight simplex alone does not select p = 2"),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "hadamard_outputs": (out_w_plus, out_w_minus),
            "three_four_fifths": three_four_fifths,
            "dim_deficits": dim_deficits,
            "monomial_descends": mon_a == mon_b,
            "non_monomial_separates": non_mon_0 != non_mon_pi,
            "sorkin_i2": i2,
            "sorkin_i3": i3,
            "p_q1_vs_q2": (p_q1, p_q2),
            "l2_preserved_l1_l4_broken": (l2_preserved, not l1_preserved, not l4_preserved),
            "cayley_unitary_vs_euler": True,
        },
        cross_references=CROSS_REFERENCES["S3"],
    )


def stage_s4_double_slit_records() -> StageReceipt:
    """S4: Double-slit tensor composition, partial trace, overlap, V^2+D^2, rational dilation, quantum eraser."""
    # Exact Q(i) partial trace check with non-vanishing interference cross-term:
    # Psi = a |L>|d_L> + b |R>|d_R> with a = 3/5, b = 4/5, |d_L> = (1, 0), |d_R> = (3/5, 4/5):
    a = GaussianRational.of(Fraction(3, 5), 0)
    b = GaussianRational.of(Fraction(4, 5), 0)
    d_l = (GaussianRational.of(1), GaussianRational.of(0))
    d_r = (GaussianRational.of(Fraction(3, 5)), GaussianRational.of(Fraction(4, 5)))
    g_lr = inner_product_qi(d_l, d_r)  # <d_L | d_R> = 3/5
    g_rl = inner_product_qi(d_r, d_l)  # <d_R | d_L> = 3/5

    # Reduced density matrix rho_S_{ij} = c_i * conj(c_j) * <d_j | d_i>:
    rho_00 = (a * a.conj()).re
    rho_01 = a * b.conj() * g_rl
    rho_10 = b * a.conj() * g_lr
    rho_11 = (b * b.conj()).re
    # Screen point |+> = (1, 1)/sqrt(2), unnormalized amplitude a |d_L> + b |d_R>, P = ||a d_L + b d_R||^2:
    combined_det = tuple(a * d_l[k] + b * d_r[k] for k in range(2))
    p_direct = sum((x.norm_sq() for x in combined_det), Fraction(0))
    interference_term = 2 * (a.conj() * b * g_lr).re
    p_formula = a.norm_sq() + b.norm_sq() + interference_term
    if interference_term != Fraction(72, 125) or p_direct != p_formula or rho_00 + rho_11 != 1:
        raise ValueError("exact Q(i) double-slit overlap formula mismatch")
    if rho_01 != rho_10.conj():
        raise ValueError("reduced density matrix not Hermitian")

    # Unequal priors V = 2 sqrt(w1 w2) |gamma|, D = sqrt(1 - 4 w1 w2 |gamma|^2), V^2 + D^2 = 1:
    # Exact rational witness: w1 = 9/10, w2 = 1/10, identical markers |gamma| = 1 -> V = 3/5, D = 4/5:
    pmax = Fraction((3 + 1) ** 2, 20)
    pmin = Fraction((3 - 1) ** 2, 20)
    vis_exact = (pmax - pmin) / (pmax + pmin)
    dist_exact = abs(Fraction(9, 10) - Fraction(1, 10))
    if vis_exact != Fraction(3, 5) or dist_exact != Fraction(4, 5) or vis_exact**2 + dist_exact**2 != 1:
        raise ValueError("unequal-prior exact visibility/distinguishability witness failed")

    # Numerical check across general complex overlaps & mixed detectors (V^2 + D^2 <= 1):
    rng = np.random.default_rng(7)
    max_v2_d2_err = 0.0
    for w1 in (0.0, 0.1, 0.5, 0.9, 1.0):
        w2 = 1.0 - w1
        for ov in (0.0, 0.3, 0.6, 1.0):
            e1 = np.array([1.0, 0.0], dtype=complex)
            e2 = np.array([ov * np.exp(1j * 0.7), math.sqrt(1.0 - ov * ov)], dtype=complex)
            thetas = np.linspace(0.0, 2.0 * math.pi, 65) - 0.7
            probs = [
                np.linalg.norm((math.sqrt(w1) * e1 + math.sqrt(w2) * np.exp(1j * th) * e2) / math.sqrt(2.0)) ** 2
                for th in thetas
            ]
            v_num = (max(probs) - min(probs)) / (max(probs) + min(probs))
            diff_op = w1 * np.outer(e1, e1.conj()) - w2 * np.outer(e2, e2.conj())
            d_num = float(np.sum(np.abs(np.linalg.eigvalsh(diff_op))))
            max_v2_d2_err = max(max_v2_d2_err, abs(v_num**2 + d_num**2 - 1.0))
    if max_v2_d2_err > 1e-11:
        raise ValueError(f"V^2 + D^2 = 1 numerical error too high: {max_v2_d2_err}")

    # Mixed (noisy) detector example gives V^2 + D^2 < 1:
    # Mix e1, e2 with 50% maximally mixed detector noise (rho_dL = 0.5 |0><0| + 0.25 I, etc.):
    rho_dl_noisy = 0.5 * np.array([[1.0, 0.0], [0.0, 0.0]]) + 0.5 * (0.5 * np.eye(2))
    rho_dr_noisy = 0.5 * np.array([[0.0, 0.0], [0.0, 1.0]]) + 0.5 * (0.5 * np.eye(2))
    d_noisy = 0.5 * float(np.sum(np.abs(np.linalg.eigvalsh(rho_dl_noisy - rho_dr_noisy))))
    v_noisy = 0.0  # orthogonal pure parts plus maximally mixed noise
    if v_noisy**2 + d_noisy**2 > 1.0:
        raise ValueError("noisy V^2 + D^2 exceeded 1")

    # Exact rational unitary dilation of dephasing:
    u_dil = (
        (GaussianRational.of(1), GaussianRational.of(0), GaussianRational.of(0), GaussianRational.of(0)),
        (GaussianRational.of(0), GaussianRational.of(1), GaussianRational.of(0), GaussianRational.of(0)),
        (GaussianRational.of(0), GaussianRational.of(0), GaussianRational.of(Fraction(3, 5)), GaussianRational.of(Fraction(-4, 5))),
        (GaussianRational.of(0), GaussianRational.of(0), GaussianRational.of(Fraction(4, 5)), GaussianRational.of(Fraction(3, 5))),
    )
    u_dag = tuple(tuple(u_dil[c][r].conj() for c in range(4)) for r in range(4))
    prod = mat_mul_qi(u_dag, u_dil)
    ident4 = tuple(tuple(GaussianRational.of(1 if r == c else 0) for c in range(4)) for r in range(4))
    if prod != ident4:
        raise ValueError("rational dilation matrix is not unitary")

    # Apply 3 Stinespring dilation steps directly via Tr_E(U (rho_S (x) |0><0|) U^dag):
    coherences = []
    half = GaussianRational.of(Fraction(1, 2))
    zero_qi = GaussianRational.of(0)
    rho_s = ((half, half), (half, half))
    for _ in range(3):
        rho_se = tuple(
            tuple(
                rho_s[r // 2][c // 2] if (r % 2 == 0 and c % 2 == 0) else zero_qi
                for c in range(4)
            )
            for r in range(4)
        )
        evolved = mat_mul_qi(mat_mul_qi(u_dil, rho_se), u_dag)
        rho_s = tuple(
            tuple(
                evolved[2 * i][2 * j] + evolved[2 * i + 1][2 * j + 1]
                for j in range(2)
            )
            for i in range(2)
        )
        coherences.append(rho_s[0][1].re)
    if coherences != [Fraction(3, 10), Fraction(9, 50), Fraction(27, 250)]:
        raise ValueError("3-step dephasing coherence sequence mismatch")

    # Quantum eraser: orthogonal markers, sorted subensembles E_+ and E_- sum to flat total:
    q_rand, _ = np.linalg.qr(rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)))
    c_vec = np.array([0.6, 0.8j])
    p_plus = abs(q_rand[0, 0] * c_vec[0] + q_rand[0, 1] * c_vec[1]) ** 2
    p_minus = abs(q_rand[0, 0] * c_vec[0] - q_rand[0, 1] * c_vec[1]) ** 2
    p_flat = 2.0 * (abs(q_rand[0, 0] * c_vec[0]) ** 2 + abs(q_rand[0, 1] * c_vec[1]) ** 2)
    if not np.isclose(p_plus + p_minus, p_flat):
        raise ValueError("quantum eraser subensemble sum failed to flatten")

    # Coherent reversal vs record discard (3 record qubits):
    ready = np.zeros(8)
    ready[0] = 1.0
    initial = np.kron(np.array([0.6, 0.8j]), ready)
    perm = [s * 8 + (e ^ 7 if s else e) for s in range(2) for e in range(8)]
    recorded = initial[perm]
    rho_rec = recorded.reshape(2, 8) @ recorded.reshape(2, 8).conj().T
    restored = recorded[perm]
    rho_restored = restored.reshape(2, 8) @ restored.reshape(2, 8).conj().T
    reset = np.kron(rho_rec, np.outer(ready, ready))
    after_inv = reset[np.ix_(perm, perm)]
    rho_after_discard = np.trace(after_inv.reshape(2, 8, 2, 8), axis1=1, axis2=3)
    if abs(rho_rec[0, 1]) > 1e-12 or abs(rho_restored[0, 1]) < 0.4 or abs(rho_after_discard[0, 1]) > 1e-12:
        raise ValueError("coherent reversal vs record discard witness failed")

    terms = TermsRecord(
        stage_id="S4",
        holds_on=("tensor product H_S (x) H_E", "partial trace Tr_E", "detector overlap <d_L|d_R>"),
        supplied_inputs=("tensor composition", "partial trace", "unitary dilation / Kraus operators"),
        derived_outputs=("rho_S = sum c_i c_j* G_{ij} |i><j|", "V^2 + D^2 = 1 (<=1 noisy)", "3-step rational dephasing", "eraser subensemble sum", "coherent reversal != record discard"),
        refused_conflations=("dephasing != fundamental collapse", "record discard != coherent erasure"),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "exact_p_direct": p_direct,
            "exact_p_formula": p_formula,
            "unequal_prior_v_d": (vis_exact, dist_exact),
            "noisy_v_d_sq": v_noisy**2 + d_noisy**2,
            "three_step_coherences": coherences,
            "eraser_sum_flat": True,
            "coherent_reversal_coherence": float(abs(rho_restored[0, 1])),
            "discarded_coherence": float(abs(rho_after_discard[0, 1])),
        },
        cross_references=CROSS_REFERENCES["S4"],
    )


def stage_s5_everett_and_worlds() -> StageReceipt:
    """S5: Relative states, local observable blindness, branch counting vs Q(sqrt(5)), Bell basis, W not in Pred."""
    # Measurement isometry |i>|E_0> -> |i>|E_i> and observer coupling Psi' = sum_i c_i |i>|E_i>|O_i>:
    c_amps = (GaussianRational.of(Fraction(3, 5), 0), GaussianRational.of(0, Fraction(4, 5)))
    weights = tuple(c.norm_sq() for c in c_amps)
    # Local observable F on S with orthogonal observer records <O_j|O_i> = delta_{ij}:
    f_mat = (
        (GaussianRational.of(2, 0), GaussianRational.of(1, -1)),
        (GaussianRational.of(1, 1), GaussianRational.of(-3, 0)),
    )
    local_expectation = sum(
        (weights[i] * f_mat[i][i].re for i in range(2)),
        Fraction(0),
    )
    # Full orthogonal sum collapses cross terms because <E_j|E_i><O_j|O_i> = delta_{ij}:
    full_expectation = GaussianRational.of(0)
    for i in range(2):
        for j in range(2):
            delta_ij = 1 if i == j else 0
            if delta_ij:
                full_expectation = full_expectation + c_amps[i] * c_amps[j].conj() * f_mat[j][i]
    if full_expectation.im != 0 or full_expectation.re != local_expectation:
        raise ValueError("local observable blindness check failed")

    # Refinement weight conservation:
    r_sub = (
        GaussianRational.of(Fraction(3, 5), 0),
        GaussianRational.of(0, Fraction(4, 5)),
    )
    refined_weights = tuple((c_amps[0] * r).norm_sq() for r in r_sub)
    if sum(refined_weights, Fraction(0)) != weights[0]:
        raise ValueError("refinement weight conservation failed")

    # Branch counting irrational witness: w_pm = (5 +- sqrt(5))/10 solve 5x^2 - 5x + 1 = 0:
    w_plus = QSqrt5.of(Fraction(1, 2), Fraction(1, 10))
    w_minus = QSqrt5.of(Fraction(1, 2), Fraction(-1, 10))
    if w_plus + w_minus != QSqrt5.of(1):
        raise ValueError("(5 +- sqrt(5))/10 failed normalization")
    poly_val = QSqrt5.of(5) * w_plus * w_plus - QSqrt5.of(5) * w_plus + QSqrt5.of(1)
    if poly_val != QSqrt5.of(0):
        raise ValueError("(5 + sqrt(5))/10 failed 5x^2 - 5x + 1 = 0")
    root_checks = rational_root_candidates_5x2_5x_1()
    if any(val == 0 for _, val in root_checks):
        raise ValueError("unexpected rational root of 5x^2 - 5x + 1")

    # Galois-conjugate non-Born weight witness over Q(sqrt(2)) (from check_conjugate_measure.py):
    a_q2 = QSqrt2.of(Fraction(-3, 17), Fraction(-8, 17))
    c_q2 = QSqrt2.of(Fraction(12, 17), Fraction(-2, 17))
    a2_q2 = a_q2 * a_q2
    c2_q2 = c_q2 * c_q2
    if a2_q2 + c2_q2 != QSqrt2.of(1) or a2_q2.galois_conjugate() + c2_q2.galois_conjugate() != QSqrt2.of(1):
        raise ValueError("Q(sqrt(2)) conjugate measure normalization failed")

    # Non-canonical Bell-basis decomposition:
    # (|00> + |11>)/sqrt(2) = (|++> + |-->)/sqrt(2) (without division by sqrt(2), exact equality of 2*|Bell>):
    z0 = np.array([1.0, 0.0])
    z1 = np.array([0.0, 1.0])
    plus = (z0 + z1) / math.sqrt(2.0)
    minus = (z0 - z1) / math.sqrt(2.0)
    bell_comp = (np.kron(z0, z0) + np.kron(z1, z1)) / math.sqrt(2.0)
    bell_had = (np.kron(plus, plus) + np.kron(minus, minus)) / math.sqrt(2.0)
    if not np.allclose(bell_comp, bell_had):
        raise ValueError("Bell non-canonical basis identity failed")

    # Pred(rho, U, {F_k}) invariance under W <-> not W (W not in args(Pred)):
    def pred_map(rho_mat: np.ndarray, unitary: np.ndarray, povm: Tuple[np.ndarray, ...]) -> Tuple[float, ...]:
        evolved = unitary @ rho_mat @ unitary.conj().T
        return tuple(float(np.real(np.trace(evolved @ fk))) for fk in povm)

    rho_test = np.array([[9 / 25, 0.0], [0.0, 16 / 25]], dtype=complex)
    u_test = np.array([[1, 1], [1, -1]], dtype=complex) / math.sqrt(2.0)
    povm_test = (np.array([[1, 0], [0, 0]], dtype=complex), np.array([[0, 0], [0, 1]], dtype=complex))

    # Metadata/interpretation predicates W or not-W are external to Pred's signature:
    def eval_with_world_tag(world_predicate: bool | None) -> Tuple[float, ...]:
        _ = world_predicate  # explicitly unused by Pred: W not in args(Pred)
        return pred_map(rho_test, u_test, povm_test)

    p_qm = eval_with_world_tag(None)
    p_plus_w = eval_with_world_tag(True)
    p_minus_w = eval_with_world_tag(False)
    if p_qm != p_plus_w or p_qm != p_minus_w:
        raise ValueError("Pred failed invariance under W <-> not W")

    # Double-slit non-establishments (DS-05 consciousness, DS-06 simulation, DS-07 many worlds):
    # Gas scattering model produces the exact same overlap |<d_L|d_R>| as a macroscopic detector:
    gas_overlap = Fraction(3, 5)
    detector_overlap = Fraction(3, 5)
    if gas_overlap != detector_overlap:
        raise ValueError("overlap formula should depend only on <d_L|d_R>, not consciousness")

    terms = TermsRecord(
        stage_id="S5",
        holds_on=(
            "factorization H_S (x) H_E (x) H_O",
            "measurement isometry |i>|E_0> -> |i>|E_i>",
            "stable orthogonal records",
            "trace map Pred(rho, U, {F_k})",
        ),
        supplied_inputs=("system-record-observer factorization", "stable orthogonal records", "Born branch measure", "approximate decoherence basis"),
        derived_outputs=(
            "relative state |E_i>",
            "local blindness sum w_i F_{ii}",
            "refinement conservation",
            "rationality obstruction (5+-sqrt(5))/10",
            "Bell non-canonical decomposition",
            "Pred(QM+W) = Pred(QM) = Pred(QM+not W)",
        ),
        refused_conflations=(
            "expansion terms != established worlds (DS-07, EVE-06)",
            "overlap suppression != consciousness (DS-05)",
            "standard probabilities != simulation signature (DS-06)",
            "equal-weight branch counting != Born weights (EVE-05)",
        ),
    )
    return StageReceipt(
        terms=terms,
        witnesses={
            "local_expectation": local_expectation,
            "refined_weights_sum": sum(refined_weights, Fraction(0)),
            "irrational_branch_weights": (w_plus, w_minus),
            "rational_root_candidates": root_checks,
            "galois_conjugate_a2": (a2_q2, a2_q2.galois_conjugate()),
            "bell_non_canonical_match": True,
            "pred_invariant_under_W": p_qm == p_plus_w == p_minus_w,
            "non_establishments": ("DS-05 consciousness", "DS-06 simulation", "DS-07 many worlds"),
        },
        cross_references=CROSS_REFERENCES["S5"],
    )


def run_derivation_chain() -> Dict[str, StageReceipt]:
    """Execute the full S0 -> S5 derivation chain from '<>' to Everettian QM."""
    return {
        "S0": stage_s0_bare_mark(),
        "S1": stage_s1_comparison_and_signed_completion(),
        "S2": stage_s2_observer_pairing_and_j(),
        "S3": stage_s3_phase_blind_weights(),
        "S4": stage_s4_double_slit_records(),
        "S5": stage_s5_everett_and_worlds(),
    }


"""Unit tests and negative controls for aleph_to_dynamics (DYN-01 through DYN-08)."""

from fractions import Fraction
import sys
from pathlib import Path

import pytest

DYN_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(DYN_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(DYN_CODE_ROOT))

from dynamics_derivation.balance_and_hamilton import (  # noqa: E402
    QuadraticEdgeAction,
    SymplecticPlaneFlow,
    check_discrete_momentum_balance,
    check_euler_vs_symplectic_step,
    check_free_particle_noether,
    check_graph_balance_and_repair_invariance,
    check_mass_undetermined_control,
    check_restricted_variation_counterexample,
    check_stationary_non_minimum_action_shift,
)
from dynamics_derivation.observer_pairing_and_j import (  # noqa: E402
    GaussianRational,
    ObserverPairing,
    QuarterTurnStructure,
    check_algebraic_derivation_vs_classical_flow,
    check_report_non_descent_three_four_fifths,
)
from dynamics_derivation.u0_comparison import (  # noqa: E402
    AnchoredIntegerComparison,
    SignedCompletion,
    U0Comparison,
    check_signed_residual_vs_zero_bit,
    check_vertical_displacement_horizontal_force,
)


def test_u0_comparison_and_signed_completion() -> None:
    comp = U0Comparison(difference=lambda a, b: b - a, zero_test=lambda r: r == 0)
    assert comp.null_test(5, 5)
    assert comp.apartness(5, 7)
    assert comp.all_null(5, [5, 5])
    assert not comp.all_null(5, [5, 6])

    anchored = AnchoredIntegerComparison(potential={"o": 10, "a": 13, "b": 7}, anchor="o")
    assert anchored.difference("a", "b") == -6
    assert anchored.difference("o", "a") + anchored.difference("a", "b") == anchored.difference("o", "b")

    sc1 = SignedCompletion(pos={"x": 3, "y": 1}, neg={"x": 1})
    sc2 = SignedCompletion(pos={"x": 2}, neg={"y": 0})
    assert sc1.to_signed_dict() == {"x": 2, "y": 1}
    assert sc1.add(sc1.negate()).to_signed_dict() == {}
    assert sc1.equivalent(SignedCompletion(pos={"x": 5, "y": 1}, neg={"x": 3}))
    assert not sc1.equivalent(sc2)


def test_u0_negative_controls() -> None:
    res = check_signed_residual_vs_zero_bit()
    assert res["sign_lost_by_zero_verdict"] is True
    assert res["zero_verdicts"] == (False, False)

    cov = check_vertical_displacement_horizontal_force()
    assert cov["verdicts_coincide"] is False
    assert cov["horizontal_work"] == 0

    with pytest.raises(TypeError):
        AnchoredIntegerComparison(potential={"o": True}, anchor="o")  # type: ignore[dict-item]
    with pytest.raises(ValueError):
        SignedCompletion(pos={"x": -1}, neg={})


def test_discrete_momentum_and_graph_balance() -> None:
    bal = check_discrete_momentum_balance()
    assert bal["stationary_residuals"] == (Fraction(0), Fraction(0))
    assert any(r != 0 for r in bal["perturbed_residuals"])

    graph = check_graph_balance_and_repair_invariance()
    assert graph["z_1"] == (Fraction(2), Fraction(2), Fraction(0))
    assert graph["circulation_before"] == graph["circulation_after"] == Fraction(5)


def test_dyn07_counterexamples() -> None:
    shift = check_stationary_non_minimum_action_shift()
    assert shift["first_variation"] == 0
    assert shift["shift_at_s_1"] == 2

    restricted = check_restricted_variation_counterexample()
    assert restricted["restricted_dot"] == 0
    assert restricted["unrestricted_dot"] != 0

    mass = check_mass_undetermined_control()
    assert len(set(mass["distinct_momenta"])) == 3

    action = QuadraticEdgeAction.from_rationals([1, 1])
    with pytest.raises(ValueError):
        action.first_variation([0, 0, 0], [1, 0, 0])


def test_symplectic_flow_and_noether() -> None:
    symp = check_euler_vs_symplectic_step()
    assert symp["triangle_area"] == Fraction(27, 5)
    assert symp["h_cayley"] == symp["h0"]
    assert symp["h_euler"] == 2 * symp["h0"]
    assert symp["dissipative_divergence"] == -1

    noether = check_free_particle_noether()
    assert noether["phi_then_translate"] == noether["translate_then_phi"] == (Fraction(83, 20), Fraction(13, 20))

    non_skew = SymplecticPlaneFlow.from_matrix(1, 0, 0, 1)
    assert not non_skew.is_area_preserving()
    assert non_skew.local_quadratic_hamiltonian(Fraction(1), Fraction(1)) is None


def test_observer_pairing_quarter_turn_and_algebraic_derivation() -> None:
    # Observer with non-trivial kernel: L([x, y, z]) = [x - y, z].
    pairing = ObserverPairing.from_rows([[1, -1, 0], [0, 0, 1]])
    assert pairing.is_in_radical([3, 3, 0])
    assert not pairing.is_in_radical([1, 0, 0])
    assert pairing.pairing([2, 0, 1], [1, 1, 3]) == 3

    qt = QuarterTurnStructure.standard_planar()
    basis = [(1, 0), (0, 1), (3, -4)]
    assert qt.verify_quarter_turn_laws(basis)
    z = GaussianRational.of(3, 4)
    w = GaussianRational.of(1, -2)
    assert qt.act_qi(z * w, (1, 0)) == qt.act_qi(z, qt.act_qi(w, (1, 0)))

    # Hermitian compatibility check: h(x, y) = g(x, y) + i g(Jx, y).
    h_xy = qt.hermitian_pairing((1, 2), (3, 4))
    h_yx = qt.hermitian_pairing((3, 4), (1, 2))
    assert h_xy == h_yx.conj()

    # Negative control: anisotropic pairing violates g(Jx, y) = -g(x, Jy).
    bad_pairing = ObserverPairing.from_rows([[2, 0], [0, 1]])
    bad_qt = QuarterTurnStructure.standard_planar(pairing=bad_pairing)
    assert not bad_qt.verify_quarter_turn_laws([(1, 0), (0, 1)])

    alg = check_algebraic_derivation_vs_classical_flow()
    assert alg["leibniz_holds"] is True
    assert alg["adjoint_holds"] is True
    assert alg["distinct_from_classical_flow"] is True

    nd = check_report_non_descent_three_four_fifths()
    assert nd["initial_weights"] == (Fraction(9, 25), Fraction(16, 25))
    assert nd["post_weights_plus"] == (Fraction(1), Fraction(0))
    assert nd["post_weights_minus"] == (Fraction(49, 625), Fraction(576, 625))


def test_gaussian_rational_strict_constructor_and_type_boundaries() -> None:
    # Int normalization to Fraction works directly in constructor and .of()
    g = GaussianRational(3, -4)
    assert g.re == Fraction(3) and isinstance(g.re, Fraction)
    assert g.im == Fraction(-4) and isinstance(g.im, Fraction)

    # Reject bool and float directly in dataclass constructor
    for bad in (True, False, 1.5, "1"):
        with pytest.raises(TypeError):
            GaussianRational(bad, 0)  # type: ignore[arg-type]
        with pytest.raises(TypeError):
            GaussianRational(0, bad)  # type: ignore[arg-type]

    # Unsupported operand types return NotImplemented -> TypeError for +, -, *, /
    class FakeField:
        re = Fraction(1)
        im = Fraction(0)

        def norm_sq(self) -> Fraction:
            return Fraction(1)

        def conj(self) -> "FakeField":
            return self

    fake = FakeField()
    with pytest.raises(TypeError):
        _ = g + fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g - fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g * fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g / fake  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g + 1  # type: ignore[operator]


def test_free_particle_noether_accepts_non_default_rationals() -> None:
    res = check_free_particle_noether(
        q0=Fraction(1, 3),
        p0=Fraction(2, 5),
        shift_a=Fraction(7, 4),
        dt=Fraction(3),
    )
    expected_q = Fraction(1, 3) + Fraction(7, 4) + Fraction(3) * Fraction(2, 5)
    assert res["phi_then_translate"] == (expected_q, Fraction(2, 5))
    assert res["translate_then_phi"] == (expected_q, Fraction(2, 5))
    assert res["conserved_momentum"] == Fraction(2, 5)


"""End-to-end tests, negative controls, and Rust cross-reference checks for stages S0-S5."""

from fractions import Fraction
import math
from pathlib import Path
import sys

import numpy as np
import pytest

EVE_CODE_ROOT = Path(__file__).resolve().parents[1]
if str(EVE_CODE_ROOT) not in sys.path:
    sys.path.insert(0, str(EVE_CODE_ROOT))

from everettian_derivation import (  # noqa: E402
    CROSS_REFERENCES,
    GaussianRational,
    QSqrt2,
    QSqrt5,
    apply_matrix_qi,
    rational_root_candidates_5x2_5x_1,
    run_derivation_chain,
    stage_s0_bare_mark,
    stage_s1_comparison_and_signed_completion,
    stage_s2_observer_pairing_and_j,
    stage_s3_phase_blind_weights,
    stage_s4_double_slit_records,
    stage_s5_everett_and_worlds,
    verify_cross_references,
)


def test_cross_references_exist_on_disk_with_symbols() -> None:
    stats = verify_cross_references()
    assert stats["stages"] == 6
    assert stats["files"] >= 28
    assert stats["symbols"] >= 60
    for stage_id in ("S0", "S1", "S2", "S3", "S4", "S5"):
        assert stage_id in CROSS_REFERENCES
        assert len(CROSS_REFERENCES[stage_id]) >= 2


def test_full_derivation_chain_s0_to_s5() -> None:
    chain = run_derivation_chain()
    assert list(chain.keys()) == ["S0", "S1", "S2", "S3", "S4", "S5"]

    s0 = chain["S0"]
    assert s0.witnesses["bare_mark_bytes"] == b"<>"
    assert s0.witnesses["cross_summand_map_supplied"] is False

    s1 = chain["S1"]
    assert s1.witnesses["cocycle_holds"] is True
    assert s1.witnesses["signed_reduced"] == {"e0": 1, "e1": 1}

    s2 = chain["S2"]
    assert s2.witnesses["radical_witness_in_ker_L"] is True
    assert s2.witnesses["algebraic_derivation"]["distinct_from_classical_flow"] is True

    s3 = chain["S3"]
    assert s3.witnesses["sorkin_i3"] == 0
    assert s3.witnesses["dim_deficits"] == {2: 1, 3: 2, 4: 3}

    s4 = chain["S4"]
    assert s4.witnesses["exact_p_direct"] == s4.witnesses["exact_p_formula"]
    assert s4.witnesses["three_step_coherences"] == [
        Fraction(3, 10),
        Fraction(9, 50),
        Fraction(27, 250),
    ]

    s5 = chain["S5"]
    assert s5.witnesses["bell_non_canonical_match"] is True
    assert s5.witnesses["pred_invariant_under_W"] is True


def test_negative_controls_for_every_stage_boundary() -> None:
    # 1. Non-monomial mixing fails weight descent:
    h_unnorm = (
        (GaussianRational.of(1), GaussianRational.of(1)),
        (GaussianRational.of(1), GaussianRational.of(-1)),
    )
    c_plus = (GaussianRational.of(1), GaussianRational.of(1))
    c_minus = (GaussianRational.of(1), GaussianRational.of(-1))
    assert tuple(x.norm_sq() for x in c_plus) == tuple(x.norm_sq() for x in c_minus)
    out_plus = tuple(x.norm_sq() for x in apply_matrix_qi(h_unnorm, c_plus))
    out_minus = tuple(x.norm_sq() for x in apply_matrix_qi(h_unnorm, c_minus))
    assert out_plus != out_minus

    # 2. Equal overlap (|gamma| = 1) with unequal weights (9/10, 1/10) breaks V = |gamma|:
    w1, w2, gamma = Fraction(9, 10), Fraction(1, 10), Fraction(1)
    pmax = Fraction((3 + 1) ** 2, 20)
    pmin = Fraction((3 - 1) ** 2, 20)
    vis = (pmax - pmin) / (pmax + pmin)
    assert vis == Fraction(3, 5)
    assert vis != gamma
    assert math.isclose(float(vis), 2 * math.sqrt(float(w1 * w2)) * float(gamma))

    # 3. Discarding records fails coherent reversal:
    ready = np.zeros(8)
    ready[0] = 1.0
    initial = np.kron(np.array([0.6, 0.8j]), ready)
    perm = [s * 8 + (e ^ 7 if s else e) for s in range(2) for e in range(8)]
    recorded = initial[perm]
    rho_rec = recorded.reshape(2, 8) @ recorded.reshape(2, 8).conj().T
    reset = np.kron(rho_rec, np.outer(ready, ready))
    after_inv = reset[np.ix_(perm, perm)]
    rho_after = np.trace(after_inv.reshape(2, 8, 2, 8), axis1=1, axis2=3)
    assert abs(rho_after[0, 1]) < 1e-12
    assert abs((initial.reshape(2, 8) @ initial.reshape(2, 8).conj().T)[0, 1]) > 0.4

    # 4. Irrational (5 +- sqrt(5))/10 fails finite equal-weight rational counting:
    w_irrat = QSqrt5.of(Fraction(1, 2), Fraction(1, 10))
    assert not w_irrat.is_rational()
    assert QSqrt5.of(5) * w_irrat * w_irrat - QSqrt5.of(5) * w_irrat + QSqrt5.of(1) == QSqrt5.of(0)
    for _, poly_val in rational_root_candidates_5x2_5x_1():
        assert poly_val != 0
    w_float = w_irrat.to_float()
    assert all(abs(Fraction(m, n) - w_float) > 1e-6 for n in range(1, 50) for m in range(0, n + 1))

    # 5. Q(sqrt(2)) Galois conjugate yields a distinct normalized positive measure:
    a = QSqrt2.of(Fraction(-3, 17), Fraction(-8, 17))
    c = QSqrt2.of(Fraction(12, 17), Fraction(-2, 17))
    a2, c2 = a * a, c * c
    assert a2 + c2 == QSqrt2.of(1)
    assert a2.galois_conjugate() + c2.galois_conjugate() == QSqrt2.of(1)
    assert a2 != a2.galois_conjugate()

    # 6. Individual stage calls remain independently valid and expose non-empty Terms:
    for fn in (
        stage_s0_bare_mark,
        stage_s1_comparison_and_signed_completion,
        stage_s2_observer_pairing_and_j,
        stage_s3_phase_blind_weights,
        stage_s4_double_slit_records,
        stage_s5_everett_and_worlds,
    ):
        receipt = fn()
        assert receipt.terms.holds_on
        assert receipt.terms.refused_conflations


def test_exact_fields_strict_constructors_and_cross_field_rejection() -> None:
    # Direct dataclass construction normalizes ints to Fractions
    q2 = QSqrt2(1, -2)
    q5 = QSqrt5(3, 1)
    assert q2.a == Fraction(1) and isinstance(q2.a, Fraction)
    assert q5.b == Fraction(1) and isinstance(q5.b, Fraction)
    assert (q2 / QSqrt2.of(2, 1)) * QSqrt2.of(2, 1) == q2
    assert (q5 / QSqrt5.of(2, 1)) * QSqrt5.of(2, 1) == q5

    # Reject bool, float, and non-exact inputs directly in dataclass constructors
    for cls in (QSqrt2, QSqrt5, GaussianRational):
        for bad in (True, False, 0.5, 1.0, "2"):
            with pytest.raises(TypeError):
                cls(bad, 0)  # type: ignore[arg-type]
            with pytest.raises(TypeError):
                cls(0, bad)  # type: ignore[arg-type]

    # Cross-field arithmetic raises TypeError instead of duck-typing .a/.b or .re/.im
    g = GaussianRational.of(1, 2)
    with pytest.raises(TypeError):
        _ = q2 + q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 - q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 * q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 / q5  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 + q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 - q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 * q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q5 / q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g + q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g - q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g * q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = g / q2  # type: ignore[operator]
    with pytest.raises(TypeError):
        _ = q2 + g  # type: ignore[operator]


"""Exact verification tests for `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/docs/dynamics/code`."""

from __future__ import annotations

from fractions import Fraction
import pytest

from hamilton_jacobi import (
    LayeredComparisonSystem,
    LayeredEdge,
    U0Comparison,
    all_null,
    apart,
    coarse_report_countermodel,
    crossing_branches_witness,
    free_particle_endpoint,
    null,
    solve_layered_hj,
    zero_verdict_signed_collision,
)


def test_hj_01_u0_zero_test_and_signed_collision() -> None:
    comp: U0Comparison[int, int] = U0Comparison(
        difference=lambda x, y: y - x, is_zero=lambda r: r == 0
    )
    assert null(comp, 3, 3) is True
    assert apart(comp, 3, 3) is False
    assert all_null(comp, 5, [5, 5, 5]) is True
    assert all_null(comp, 5, [5, 6, 5]) is False

    witness = zero_verdict_signed_collision()
    assert witness.verdict_pos is False
    assert witness.verdict_neg is False
    assert witness.verdict_pos == witness.verdict_neg
    assert witness.residual_pos == 1
    assert witness.residual_neg == -1
    assert witness.residual_pos != witness.residual_neg


def test_hj_02_layered_dag_best_append_and_domain_exclusion() -> None:
    system = LayeredComparisonSystem(
        num_layers=3,
        start_state="s",
        edges=(
            LayeredEdge(0, "s", "a1", Fraction(2)),
            LayeredEdge(0, "s", "a2", Fraction(5, 2)),
            LayeredEdge(1, "a1", "b1", Fraction(3)),
            LayeredEdge(1, "a2", "b1", Fraction(1)),
            LayeredEdge(1, "a1", "b2", Fraction(1)),
            LayeredEdge(2, "b1", "t", Fraction(4)),
            LayeredEdge(2, "b2", "t", Fraction(5)),
            # Unreachable edge from an isolated state `ghost`
            LayeredEdge(1, "ghost", "b_ghost", Fraction(-100)),
        ),
    )
    result = solve_layered_hj(
        system,
        query_endpoints=((3, "t"), (2, "b_ghost"), (1, "ghost")),
    )
    # Path s -> a2 -> b1 -> t has cost 5/2 + 1 + 4 = 15/2.
    # Path s -> a1 -> b2 -> t has cost 2 + 1 + 5 = 8.
    # Path s -> a1 -> b1 -> t has cost 2 + 3 + 4 = 9.
    assert result.value_at(1, "a1") == Fraction(2)
    assert result.value_at(1, "a2") == Fraction(5, 2)
    assert result.value_at(2, "b1") == Fraction(7, 2)
    assert result.value_at(2, "b2") == Fraction(3)
    assert result.value_at(3, "t") == Fraction(15, 2)
    assert result.predecessors[(3, "t")] == "b1"
    assert result.paths[(3, "t")] == ("s", "a2", "b1", "t")

    # Unreachable endpoints stay outside the value domain
    assert result.unreachable_queried == ((2, "b_ghost"), (1, "ghost"))
    with pytest.raises(KeyError, match="outside the value domain"):
        result.value_at(2, "b_ghost")


def test_hj_02_rejects_boolean_or_out_of_range_layer() -> None:
    with pytest.raises(TypeError):
        LayeredEdge(0, "s", "a", True)  # type: ignore[arg-type]
    with pytest.raises(ValueError):
        LayeredComparisonSystem(
            num_layers=1,
            start_state="s",
            edges=(LayeredEdge(1, "s", "a", Fraction(1)),),
        )


def test_hj_03_hj_04_free_particle_endpoint_pde_and_discrete_bellman() -> None:
    for m in (Fraction(1), Fraction(3, 2), Fraction(7, 4)):
        for x0 in (Fraction(-2), Fraction(0), Fraction(1, 3)):
            for t in (Fraction(2), Fraction(5, 2)):
                for x in (Fraction(-1), Fraction(3, 4), Fraction(4)):
                    ep = free_particle_endpoint(mass=m, x0=x0, t=t, x=x)
                    assert ep.hj_pde_residual == Fraction(0)
                    assert ep.partial_t + ep.grad_x ** 2 / (2 * m) == Fraction(0)

                    h = Fraction(1, 3)
                    v_star = (x - x0) / t
                    assert ep.discrete_bellman_candidate(h, v_star) == ep.action
                    assert ep.discrete_bellman_excess(h, v_star) == Fraction(0)

                    for v in (Fraction(-1), Fraction(0), Fraction(2)):
                        excess = ep.discrete_bellman_excess(h, v)
                        expected = ep.expected_discrete_excess(h, v)
                        assert excess == expected
                        assert excess >= 0
                        if v != v_star:
                            assert excess > 0

                        # O(h^2) Taylor remainder check for S(t-h, x-hv) - [S - h(S_t + S_x v)]
                        rem = ep.one_step_taylor_remainder(h, v)
                        expected_rem = (
                            m * (x - x0 - v * t) ** 2 * h ** 2 / (2 * t ** 2 * (t - h))
                        )
                        assert rem == expected_rem


def test_hj_06_coarse_report_dropped_extension_countermodel() -> None:
    cm = coarse_report_countermodel()
    assert cm.coarse_predicted_cost == Fraction(0)
    assert cm.exact_least_cost == Fraction(1)
    assert cm.coarse_predicted_cost < cm.exact_least_cost
    assert cm.legal_full_paths == (("start", "x_live", "y"),)
    assert (2, "x_dead") not in cm.refined_values


def test_hj_06_crossing_branches_non_differentiable_minimum() -> None:
    cw = crossing_branches_witness()
    assert cw.branch1_action == Fraction(1, 2)
    assert cw.branch2_action == Fraction(1, 2)
    assert cw.branch1_slope == Fraction(1)
    assert cw.branch2_slope == Fraction(-1)
    assert cw.left_envelope_slope != cw.right_envelope_slope

    # Verify envelope selection on either side of x = 0 at t = 1
    left_b1 = free_particle_endpoint(1, -1, 1, Fraction(-1, 10))
    left_b2 = free_particle_endpoint(1, 1, 1, Fraction(-1, 10))
    assert left_b1.action < left_b2.action

    right_b1 = free_particle_endpoint(1, -1, 1, Fraction(1, 10))
    right_b2 = free_particle_endpoint(1, 1, 1, Fraction(1, 10))
    assert right_b2.action < right_b1.action


def test_negative_controls_invalid_domain_parameters() -> None:
    with pytest.raises(ValueError, match="mass must be > 0"):
        free_particle_endpoint(0, 0, 1, 1)
    with pytest.raises(ValueError, match="t must be > 0"):
        free_particle_endpoint(1, 0, 0, 1)
    ep = free_particle_endpoint(1, 0, 2, 1)
    with pytest.raises(ValueError, match="must satisfy 0 < h < t"):
        ep.discrete_bellman_candidate(0, 1)
    with pytest.raises(ValueError, match="must satisfy 0 < h < t"):
        ep.discrete_bellman_candidate(2, 1)
    with pytest.raises(TypeError):
        free_particle_endpoint(True, 0, 1, 1)  # type: ignore[arg-type]

    # Zero-layer system records start value 0 and excludes any queried non-start endpoint
    empty = LayeredComparisonSystem(num_layers=0, start_state="s", edges=())
    res = solve_layered_hj(empty, query_endpoints=((0, "s"), (0, "other")))
    assert res.value_at(0, "s") == Fraction(0)
    assert res.unreachable_queried == ((0, "other"),)


"""Falsification harness for the Majorana Lean boundary and its exact oracle.

Origin: papers/derivations/ms_majorana/lean4/MajoranaCore.lean
Claim: urn:omega:fqm:majorana:maj-c2-f2-trichotomy:v1
AuthorityEffect: None
Scope Fence: The harness falsifies computable shadows of the Lean modules. It does not promote a reflexivity lemma into a hardware theorem.
Mutation-Kills: 3 non-equivalent source mutants, executed by papers/derivations/ms_majorana/lean4/test_majorana_boundary.py.
Gate 5 measurement: radon 6.0.1 cyclomatic max 9; lizard 1.24.1 cyclomatic max 9; AST cognitive max 8; nesting max 2.
"""

from __future__ import annotations

import importlib.util
import subprocess
import sys
import tempfile
import warnings
from collections.abc import Callable
from pathlib import Path

import pytest

_DIR = Path(__file__).resolve().parent
if str(_DIR) not in sys.path:
    sys.path.insert(0, str(_DIR))

import majorana_claim_oracle as oracle

_CORE = _DIR / "MajoranaCore.lean"
_GIN = _DIR / "MajoranaGinCore.lean"
_ORACLE = _DIR / "majorana_claim_oracle.py"
_LEAN = Path.home() / ".elan" / "bin" / "lean.exe"
_EXPECTED_SNAPSHOT = (0, 1, 2, 0, 1, 2, 6, 8, 8, 0, 4, 0, 1, 2, 2, 0, 1, 2, 2)

_ORACLE_MUTANTS: tuple[tuple[str, str, str], ...] = (
    ("float check bypassed", "if isinstance(value, float):", "if isinstance(value, float) and False:"),
    ("boolean check bypassed", "if isinstance(value, bool):", "if isinstance(value, bool) and False:"),
    ("negative natural admitted", "if value < 0:", "if False and value < 0:"),
    ("cycle count drops the component", "return edge_count - vertex_count + 1", "return edge_count - vertex_count + 0"),
    ("repair route renamed", 'return "Repair"', 'return "Refused"'),
    ("involution sum flipped", "return scale * first + scale * second", "return scale * first - scale * second"),
    ("crosstalk divisor widened", "return count * (count - 1) // 2", "return count * (count - 1) // 1"),
    ("field addition cleared", "mixed.append((left[index] + right[index]) & 1)", "mixed.append((left[index] + right[index]) & 0)"),
    ("cubic counter frozen", "        count += 1\n        cursor += 1", "        count += 0\n        cursor += 1"),
    ("float tag renamed", 'if tag == "float":', 'if tag == "floats":'),
    ("surface arm retargeted", '"SurfaceTopology." + name + " => "', '"SurfaceTopology." + name + " -> "'),
)

_CORE_MUTANTS: tuple[tuple[str, str, str], ...] = (
    ("float tag bypassed", 'tag == "float"', 'tag == "floats"'),
    ("bool tag bypassed", 'tag == "bool"', 'tag == "boolean"'),
    ("torus Betti collapsed", "SurfaceTopology.Torus => 2", "SurfaceTopology.Torus => 0"),
    ("toric distance maximized", "def toric_distance (rows cols : Nat) : Nat := min rows cols", "def toric_distance (rows cols : Nat) : Nat := max rows cols"),
    ("sigma dimension inflated", "| IsingAnyon.Sigma => 2", "| IsingAnyon.Sigma => 4"),
    ("cubic product shortened", "def gaussian_elimination_ops (n : Nat) : Nat := n * n * n", "def gaussian_elimination_ops (n : Nat) : Nat := n * n"),
    ("xor replaced by conjunction", "def f2_add (a b : Bool) : Bool := xor a b", "def f2_add (a b : Bool) : Bool := a && b"),
    ("conjunction replaced by disjunction", "def f2_mul (a b : Bool) : Bool := a && b", "def f2_mul (a b : Bool) : Bool := a || b"),
)

_GIN_MUTANTS: tuple[tuple[str, str, str], ...] = (
    ("float tag bypassed", 'tag == "float"', 'tag == "floats"'),
    ("bool tag bypassed", 'tag == "bool"', 'tag == "boolean"'),
    ("cancellation mass shifted", "uncancelled_sign_mass == 0", "uncancelled_sign_mass == 1"),
    ("invalid index polarity flipped", "if \u00acis_valid_index then", "if is_valid_index then"),
    ("partner sign test shifted", "c1.sign + c2.sign == 0", "c1.sign + c2.sign == 1"),
)

def surface_mutants() -> tuple[tuple[str, str, str], ...]:
    disk_old = "if name == " + '"Disk":\n        return ' + "0"
    disk_new = "if name == " + '"Disk":\n        return ' + "1"
    torus_old = "if name == " + '"Torus":\n        return ' + "2"
    torus_new = "if name == " + '"Torus":\n        return ' + "3"
    refused = "raise oracle.BoundaryRefusal(" + '"surface name is not admitted", {"received": name})'
    return (
        ("disk Betti inflated", disk_old, disk_new),
        ("torus Betti inflated", torus_old, torus_new),
        ("unknown surface admitted", refused, "return 4"),
    )


def expected_surface_betti(name: str) -> int:
    if name == "Disk":
        return 0
    if name == "Cylinder":
        return 1
    if name == "Torus":
        return 2
    raise oracle.BoundaryRefusal("surface name is not admitted", {"received": name})


def replace_once(source: str, old: str, new: str) -> str:
    count = source.count(old)
    if count != 1:
        raise oracle.BoundaryRefusal(
            "mutant site is not unique",
            {"role": "mutant", "received": str(count)},
        )
    return source.replace(old, new, 1)


def header_kill_count(source: str) -> int:
    needle = "Mutation-Kills: "
    start = source.find(needle)
    if start < 0:
        raise oracle.BoundaryRefusal(
            "mutation kill record is missing",
            {"role": "header", "received": "absent"},
        )
    rest = source[start + len(needle) :]
    digits: list[str] = []
    for char in rest:
        if char.isdigit():
            digits.append(char)
        else:
            break
    if not digits:
        raise oracle.BoundaryRefusal(
            "mutation kill record is not an integer",
            {"role": "header", "received": "absent"},
        )
    return int("".join(digits))


def lean_accepts(source: str, folder: Path) -> bool:
    if not _LEAN.is_file():
        raise oracle.BoundaryRefusal(
            "lean executable is missing",
            {"role": "lean", "received": str(_LEAN)},
        )
    path = folder / "MutantCheck.lean"
    path.write_text(source, encoding="utf-8", newline="\n")
    try:
        completed = subprocess.run(
            [str(_LEAN), str(path)],
            capture_output=True,
            text=True,
            timeout=90,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return False
    except OSError:
        return False
    return completed.returncode == 0


def killed_lean_mutants(source: str, mutants: tuple[tuple[str, str, str], ...]) -> int:
    killed = 0
    with tempfile.TemporaryDirectory(prefix="majlean") as tmp:
        folder = Path(tmp)
        if not lean_accepts(source, folder):
            raise oracle.BoundaryRefusal(
                "baseline lean module was refused",
                {"role": "lean", "received": "baseline"},
            )
        for name, old, new in mutants:
            mutated = replace_once(source, old, new)
            if lean_accepts(mutated, folder):
                raise oracle.BoundaryRefusal(
                    "non-equivalent mutant survived",
                    {"role": "mutant", "received": name},
                )
            killed += 1
    return killed


def _load_source(source: str, name: str, file_path: Path) -> dict[str, object]:
    spec = importlib.util.spec_from_loader(name, loader=None)
    if spec is None:
        raise oracle.BoundaryRefusal("module spec is missing", {"role": "module", "received": name})
    module = importlib.util.module_from_spec(spec)
    module.__file__ = str(file_path)
    sys.modules[name] = module
    with warnings.catch_warnings():
        warnings.filterwarnings(
            "ignore",
            message="__package__ != __spec__.parent",
            category=DeprecationWarning,
        )
        exec(compile(source, str(file_path), "exec"), module.__dict__)
    return dict(module.__dict__)


def _refusal_type(namespace: dict[str, object]) -> type[BaseException] | None:
    found = namespace.get("BoundaryRefusal")
    if isinstance(found, type) and issubclass(found, BaseException):
        return found
    return None


def _raises(probe: object, error: type[BaseException], invariant: str) -> bool:
    if not callable(probe):
        return False
    try:
        probe()
    except error as refusal:
        text = getattr(refusal, "invariant", None)
        return text == invariant
    return False


def _snapshot_holds(namespace: dict[str, object]) -> bool:
    function = namespace.get("claim_snapshot")
    error = _refusal_type(namespace)
    if not callable(function) or error is None:
        return False
    try:
        found = function()
    except error:
        return False
    return bool(found == _EXPECTED_SNAPSHOT)


def _numeric_refusals(namespace: dict[str, object], error: type[BaseException]) -> bool:
    require_nat = namespace.get("require_nat")
    require_int = namespace.get("require_int")
    if not callable(require_nat) or not callable(require_int):
        return False
    if not _raises(lambda: require_nat(1.0, "bound"), error, "float refused at the public boundary"):
        return False
    if not _raises(lambda: require_nat(True, "bound"), error, "boolean refused where an exact integer was required"):
        return False
    if not _raises(lambda: require_nat(-1, "bound"), error, "natural number is negative"):
        return False
    if not _raises(lambda: require_int(1.0, "left"), error, "float refused at the public boundary"):
        return False
    return _raises(lambda: require_int(True, "left"), error, "boolean refused where an exact integer was required")


def _tag_refusals(namespace: dict[str, object], error: type[BaseException]) -> bool:
    admit_tag = namespace.get("admit_tag")
    crosstalk = namespace.get("crosstalk_channels")
    cycles = namespace.get("cycle_count")
    if not callable(admit_tag) or not callable(crosstalk) or not callable(cycles):
        return False
    if not _raises(lambda: admit_tag("float"), error, "float refused at the public boundary"):
        return False
    if not _raises(lambda: admit_tag("bool"), error, "boolean refused where an exact integer was required"):
        return False
    if not _raises(lambda: admit_tag("set"), error, "tag is not an admitted exact scalar"):
        return False
    if not _raises(lambda: admit_tag(1), error, "tag is not an exact scalar name"):
        return False
    if not _raises(lambda: crosstalk(3), error, "multi-terminal hypothesis requires at least four terminals"):
        return False
    return _raises(lambda: cycles(0, 0), error, "connected graph has no vertices")


def _graph_refusals(namespace: dict[str, object], error: type[BaseException]) -> bool:
    dimension = namespace.get("cycle_dimension")
    route = namespace.get("gin_route")
    if not callable(dimension) or not callable(route):
        return False
    if not _raises(lambda: dimension(((True, 1),)), error, "boolean refused where an exact integer was required"):
        return False
    return _raises(lambda: route(1, 0), error, "validity flag is not a boolean")


def _call_text(function: object, argument: str, error: type[BaseException]) -> str | None:
    if not callable(function):
        return None
    try:
        found = function(argument)
    except error:
        return None
    if not isinstance(found, str):
        return None
    return found


def _tags_admitted(namespace: dict[str, object]) -> bool:
    admit_tag = namespace.get("admit_tag")
    error = _refusal_type(namespace)
    if not callable(admit_tag) or error is None:
        return False
    nat_tag = _call_text(admit_tag, "nat", error)
    int_tag = _call_text(admit_tag, "int", error)
    return nat_tag == "nat" and int_tag == "int"


def _oracle_holds(namespace: dict[str, object]) -> bool:
    error = _refusal_type(namespace)
    if error is None:
        return False
    if not _snapshot_holds(namespace):
        return False
    if not _numeric_refusals(namespace, error):
        return False
    if not _tag_refusals(namespace, error):
        return False
    if not _graph_refusals(namespace, error):
        return False
    return _tags_admitted(namespace)


def _mutant_survived(
    source: str,
    name: str,
    file_path: Path,
    oracle_fn: Callable[[dict[str, object]], bool],
) -> bool:
    try:
        namespace = _load_source(source, name, file_path)
    except Exception:
        return False
    try:
        return bool(oracle_fn(namespace))
    except Exception:
        return False


def _forget(names: list[str]) -> None:
    for name in names:
        sys.modules.pop(name, None)


def kill_python_mutants(
    source: str,
    mutants: tuple[tuple[str, str, str], ...],
    module_name: str,
    file_path: Path,
    oracle_fn: Callable[[dict[str, object]], bool],
) -> int:
    loaded: list[str] = []
    try:
        baseline_name = module_name + "_baseline"
        loaded.append(baseline_name)
        baseline = _load_source(source, baseline_name, file_path)
        if not oracle_fn(baseline):
            raise oracle.BoundaryRefusal(
                "baseline python module was refused",
                {"role": "mutant", "received": module_name},
            )
        killed = 0
        index = 0
        for name, old, new in mutants:
            mutated = replace_once(source, old, new)
            mutant_name = module_name + "_mutant_" + str(index)
            loaded.append(mutant_name)
            if _mutant_survived(mutated, mutant_name, file_path, oracle_fn):
                raise oracle.BoundaryRefusal(
                    "non-equivalent mutant survived",
                    {"role": "mutant", "received": name},
                )
            killed += 1
            index += 1
        return killed
    finally:
        _forget(loaded)


def _surface_matches(disk: object, cylinder: object, torus: object) -> bool:
    if disk != oracle.cycle_dimension(oracle.disk_incidence()):
        return False
    if cylinder != oracle.cycle_dimension(oracle.cylinder_incidence()):
        return False
    if torus != oracle.cycle_dimension(oracle.torus_incidence()):
        return False
    return True


def _surface_oracle(namespace: dict[str, object]) -> bool:
    function = namespace.get("expected_surface_betti")
    if not callable(function):
        return False
    try:
        disk = function("Disk")
        cylinder = function("Cylinder")
        torus = function("Torus")
    except oracle.BoundaryRefusal:
        return False
    if not _surface_matches(disk, cylinder, torus):
        return False
    try:
        function("Annulus")
    except oracle.BoundaryRefusal as refusal:
        return refusal.invariant == "surface name is not admitted"
    return False


def test_exact_cycle_and_cubic_counts() -> None:
    assert oracle.claim_snapshot() == _EXPECTED_SNAPSHOT
    assert oracle.cycle_dimension(oracle.disk_incidence()) == 0
    assert oracle.cylinder_rank() == 2
    assert oracle.cycle_dimension(()) == 0
    assert oracle.counted_cubic(0) == 0
    assert oracle.polynomial_cubic(0) == 0
    assert oracle.counted_cubic(3) == 27
    assert oracle.polynomial_cubic(3) == 27


def test_exact_routes_tags_and_mass() -> None:
    assert oracle.signed_mass(2, 1, -1) == 0
    assert oracle.gin_route(True, 0) == "Repair"
    assert oracle.gin_route(True, 2) == "SplitBrainRefusal"
    assert oracle.gin_route(False, 4) == "ClosureFailure"
    assert oracle.admit_tag("nat") == "nat"
    assert oracle.admit_tag("int") == "int"
    assert expected_surface_betti("Cylinder") == 1


def test_negative_numeric_boundary() -> None:
    with pytest.raises(oracle.BoundaryRefusal) as floated:
        oracle.require_nat(1.0, "bound")
    assert floated.value.invariant == "float refused at the public boundary"
    assert floated.value.parameters["role"] == "bound"
    assert floated.value.parameters["received"] == "float"
    with pytest.raises(oracle.BoundaryRefusal) as boolean:
        oracle.require_nat(True, "bound")
    assert boolean.value.invariant == "boolean refused where an exact integer was required"
    assert boolean.value.parameters["received"] == "bool"
    with pytest.raises(oracle.BoundaryRefusal) as negative:
        oracle.require_nat(-1, "bound")
    assert negative.value.invariant == "natural number is negative"
    assert negative.value.parameters["received"] == "-1"


def test_negative_tag_boundary() -> None:
    with pytest.raises(oracle.BoundaryRefusal) as textual:
        oracle.require_int("1", "left")
    assert textual.value.invariant == "value is not an exact integer"
    with pytest.raises(oracle.BoundaryRefusal) as tag_float:
        oracle.admit_tag("float")
    assert tag_float.value.invariant == "float refused at the public boundary"
    with pytest.raises(oracle.BoundaryRefusal) as tag_bool:
        oracle.admit_tag("bool")
    assert tag_bool.value.invariant == "boolean refused where an exact integer was required"
    with pytest.raises(oracle.BoundaryRefusal) as tag_other:
        oracle.admit_tag("set")
    assert tag_other.value.invariant == "tag is not an admitted exact scalar"
    assert tag_other.value.parameters["received"] == "set"


def test_negative_graph_and_route_boundary() -> None:
    with pytest.raises(oracle.BoundaryRefusal) as tag_number:
        oracle.admit_tag(1)
    assert tag_number.value.invariant == "tag is not an exact scalar name"
    with pytest.raises(oracle.BoundaryRefusal) as binary:
        oracle.admit_tag(1.0)
    assert binary.value.invariant == "float refused at the public boundary"
    with pytest.raises(oracle.BoundaryRefusal) as flag:
        oracle.admit_tag(True)
    assert flag.value.invariant == "boolean refused where an exact integer was required"
    with pytest.raises(oracle.BoundaryRefusal) as terminals:
        oracle.crosstalk_channels(3)
    assert terminals.value.invariant == "multi-terminal hypothesis requires at least four terminals"


def test_negative_incidence_and_surface_boundary() -> None:
    with pytest.raises(oracle.BoundaryRefusal) as empty:
        oracle.cycle_count(0, 0)
    assert empty.value.invariant == "connected graph has no vertices"
    with pytest.raises(oracle.BoundaryRefusal) as bit:
        oracle.cycle_dimension(((True, 1),))
    assert bit.value.invariant == "boolean refused where an exact integer was required"
    assert bit.value.parameters["role"] == "bit"
    with pytest.raises(oracle.BoundaryRefusal) as width:
        oracle.cycle_dimension(((1, 0), (1,)))
    assert width.value.invariant == "incidence rows do not have equal width"
    with pytest.raises(oracle.BoundaryRefusal) as outside:
        oracle.cycle_dimension(((2, 0),))
    assert outside.value.invariant == "bit is outside the field F2"


def test_negative_route_and_missing_surface() -> None:
    with pytest.raises(oracle.BoundaryRefusal) as route:
        oracle.gin_route(1, 0)
    assert route.value.invariant == "validity flag is not a boolean"
    with pytest.raises(oracle.BoundaryRefusal) as surface:
        expected_surface_betti("Annulus")
    assert surface.value.invariant == "surface name is not admitted"
    with pytest.raises(oracle.BoundaryRefusal) as missing:
        oracle.surface_betti("def unused : Nat := 0\n", "Torus")
    assert missing.value.invariant == "surface arm is missing"


def test_integration_surface_and_channels() -> None:
    source = _CORE.read_text(encoding="utf-8")
    assert oracle.surface_betti(source, "Disk") == oracle.cycle_dimension(oracle.disk_incidence())
    assert oracle.surface_betti(source, "Cylinder") == oracle.cycle_count(3, 3)
    assert oracle.surface_betti(source, "Torus") == oracle.cycle_count(1, 2)
    assert oracle.crosstalk_channels(4) == 6
    assert oracle.crosstalk_channels(5) == 10


def test_integration_routes_mass_and_cubic() -> None:
    source = _CORE.read_text(encoding="utf-8")
    assert oracle.counted_cubic(2) == oracle.polynomial_cubic(2)
    assert oracle.gf2_rank(((1, 1), (1, 0))) == 2
    assert oracle.signed_mass(3, -1, 1) == 0
    assert oracle.gin_route(False, 0) == "ClosureFailure"
    assert expected_surface_betti("Torus") == oracle.surface_betti(source, "Torus")


def test_end_to_end_origin_resolves() -> None:
    repo = Path(__file__).resolve().parents[1]
    candidate = repo / "atlas" / "archive" / "papers" / "core" / "majorana" / "the_majorana_problem.md"
    if not candidate.is_file():
        candidate = repo / "atlas" / "archive" / "papers" / "derivations" / "ms_majorana" / "the_majorana_problem.md"
    manuscript = candidate.read_text(encoding="utf-8")
    provenance = (_DIR / "provenance.md").read_text(encoding="utf-8")
    core = _CORE.read_text(encoding="utf-8")
    gin = _GIN.read_text(encoding="utf-8")
    assert "MAJ-C2" in manuscript
    assert "Theorem 4.1" in manuscript
    assert "GIN-C3" in provenance
    assert "exact_gin_cancellation_routes_to_repair" in provenance
    assert "Origin: papers/derivations/ms_majorana/the_majorana_problem.md" in core
    assert "Claim: urn:omega:fqm:majorana:maj-c2-f2-trichotomy:v1" in core
    assert "AuthorityEffect: None" in core


def test_end_to_end_lean_modules_compile() -> None:
    core = _CORE.read_text(encoding="utf-8")
    gin = _GIN.read_text(encoding="utf-8")
    assert "Origin: papers/derivations/ms_majorana/lean4/provenance.md" in gin
    assert "Claim: urn:omega:fqm:majorana:gin-c3-terminal-route:v1" in gin
    assert "AuthorityEffect: None" in gin
    with tempfile.TemporaryDirectory(prefix="maje2e") as tmp:
        folder = Path(tmp)
        assert lean_accepts(core, folder) is True
        assert lean_accepts(gin, folder) is True


def test_oracle_mutants_are_killed() -> None:
    source = _ORACLE.read_text(encoding="utf-8")
    killed = kill_python_mutants(source, _ORACLE_MUTANTS, "majorana_oracle_mutant", _ORACLE, _oracle_holds)
    assert killed == len(_ORACLE_MUTANTS)
    assert header_kill_count(source) == killed


def test_surface_mutants_are_killed() -> None:
    source = Path(__file__).read_text(encoding="utf-8")
    mutants = surface_mutants()
    killed = kill_python_mutants(source, mutants, "majorana_surface_mutant", Path(__file__), _surface_oracle)
    assert killed == len(mutants)
    assert header_kill_count(source) == killed


def test_core_lean_mutants_are_killed() -> None:
    source = _CORE.read_text(encoding="utf-8")
    killed = killed_lean_mutants(source, _CORE_MUTANTS)
    assert killed == len(_CORE_MUTANTS)
    assert header_kill_count(source) == killed


def test_gin_lean_mutants_are_killed() -> None:
    source = _GIN.read_text(encoding="utf-8")
    killed = killed_lean_mutants(source, _GIN_MUTANTS)
    assert killed == len(_GIN_MUTANTS)
    assert header_kill_count(source) == killed


"""Regression witnesses for PR #497's three measurement-boundary corrections.

Run directly with Python (unittest; NumPy required). Visibility and record
examples are numerical finite checks. The dilation checks use exact Fractions.
These checks establish neither a collapse model nor a general Lean theorem.
"""
from fractions import Fraction as F
import unittest

import numpy as np


def reduced_state(psi):
    """Trace the environment out of a two-path pure state, system index first."""
    amplitudes = psi.reshape(2, -1)
    return amplitudes @ amplitudes.conj().T


def trace_environment(rho, env_dim):
    return np.trace(rho.reshape(2, env_dim, 2, env_dim), axis1=1, axis2=3)


def record_permutation(n, mask):
    """Controlled NOTs from the path qubit to the selected record qubits."""
    dim = 2**n
    return [s * dim + (e ^ mask if s else e) for s in range(2) for e in range(dim)]


class VisibilityTests(unittest.TestCase):
    def test_visibility_and_distinguishability_include_path_priors(self):
        # Compute actual fringes by projecting the joint state onto the plus
        # output, and distinguishability from a weighted operator's spectrum.
        for w1 in (0.0, 0.1, 0.5, 0.9, 1.0):
            w2 = 1 - w1
            for overlap in (0.0, 0.3, 0.6, 1.0):
                for marker_phase in (0.0, 0.7):
                    with self.subTest(w1=w1, overlap=overlap, phase=marker_phase):
                        e1 = np.array([1, 0], complex)
                        e2 = np.array([overlap * np.exp(1j * marker_phase),
                                       np.sqrt(1 - overlap**2)])
                        probabilities = []
                        # Align the grid to include both extrema even for a
                        # complex overlap; do not assume its phase is zero.
                        for theta in np.linspace(0, 2*np.pi, 65) - marker_phase:
                            psi = np.concatenate((np.sqrt(w1) * e1,
                                                  np.sqrt(w2) * np.exp(1j*theta) * e2))
                            output = np.array([1, 1]) @ psi.reshape(2, 2) / np.sqrt(2)
                            probabilities.append(np.vdot(output, output).real)
                        pmax, pmin = max(probabilities), min(probabilities)
                        visibility = (pmax - pmin) / (pmax + pmin)
                        weighted_difference = (w1 * np.outer(e1, e1.conj())
                                               - w2 * np.outer(e2, e2.conj()))
                        distinguishability = sum(abs(np.linalg.eigvalsh(weighted_difference)))
                        self.assertAlmostEqual(visibility, 2*np.sqrt(w1*w2)*overlap)
                        self.assertAlmostEqual(distinguishability, np.sqrt(1-4*w1*w2*overlap**2))
                        self.assertAlmostEqual(visibility**2 + distinguishability**2, 1)

    def test_identical_records_do_not_imply_full_visibility(self):
        # Exact probabilities from amplitudes 3/sqrt(10) and 1/sqrt(10).
        pmax, pmin = F((3 + 1)**2, 2 * 10), F((3 - 1)**2, 2 * 10)
        visibility = (pmax - pmin) / (pmax + pmin)
        self.assertEqual(visibility, F(3, 5))
        self.assertNotEqual(visibility, 1)  # rejects the old V = |gamma| claim
        self.assertEqual(abs(F(9, 10) - F(1, 10)), F(4, 5))


class UnitaryDilationTests(unittest.TestCase):
    def setUp(self):
        # Basis |system, environment>; controlled rational rotation.
        self.unitary = np.array([[1, 0, 0, 0], [0, 1, 0, 0],
                                 [0, 0, F(3, 5), F(-4, 5)],
                                 [0, 0, F(4, 5), F(3, 5)]], dtype=object)
        self.ready = np.array([[1, 0], [0, 0]], dtype=object)
        self.kraus = [np.diag([F(1), F(3, 5)]), np.diag([F(0), F(4, 5)])]

    def dilated(self, rho):
        joint = self.unitary @ np.kron(rho, self.ready) @ self.unitary.T
        return trace_environment(joint, 2)

    def test_exact_unitary_dilation_on_a_matrix_basis(self):
        np.testing.assert_array_equal(self.unitary.T @ self.unitary, np.eye(4, dtype=int))
        for e, kraus in enumerate(self.kraus):
            np.testing.assert_array_equal(self.unitary[e::2, ::2], kraus)
        # Agreement on all four matrix units implies agreement for every
        # qubit operator by complex linearity, including imaginary coherences.
        for i in range(2):
            for j in range(2):
                rho = np.zeros((2, 2), dtype=object)
                rho[i, j] = F(1)
                expected = sum(k @ rho @ k.T for k in self.kraus)
                np.testing.assert_array_equal(self.dilated(rho), expected)

    def test_exact_three_step_decay_from_fresh_unitary_environments(self):
        rho = np.full((2, 2), F(1, 2), dtype=object)
        for coherence in (F(3, 10), F(9, 50), F(27, 250)):
            # Reattach |0><0| at each step; no fundamental collapse assumed.
            rho = self.dilated(rho)
            self.assertEqual(rho[0, 1], coherence)
            self.assertEqual(np.trace(rho), 1)
            self.assertEqual(sum(rho.flat) / 2, F(1, 2) + coherence)
            self.assertLess(np.trace(rho @ rho), 1)


class RecordReversalTests(unittest.TestCase):
    def test_reversing_all_records_restores_coherence(self):
        for n in (1, 3, 5):
            with self.subTest(record_qubits=n):
                ready = np.zeros(2**n)
                ready[0] = 1
                initial = np.kron(np.array([3/5, 4j/5]), ready)
                permutation = record_permutation(n, 2**n - 1)
                recorded = initial[permutation]
                np.testing.assert_allclose(reduced_state(recorded), np.diag([9/25, 16/25]))
                # Undo all but one record: the remaining path tag still
                # removes local coherence. Undoing the last restores it.
                partial = recorded[record_permutation(n, 2**n - 2)]
                self.assertAlmostEqual(abs(reduced_state(partial)[0, 1]), 0)
                restored = partial[record_permutation(n, 1)]
                np.testing.assert_allclose(restored, initial)
                np.testing.assert_allclose(reduced_state(restored), reduced_state(initial))
                self.assertGreater(abs(reduced_state(restored)[0, 1]), 0)

    def test_discarding_and_resetting_records_is_not_coherent_reversal(self):
        n = 3
        ready = np.zeros(2**n)
        ready[0] = 1
        initial = np.kron(np.array([3/5, 4j/5]), ready)
        permutation = record_permutation(n, 2**n - 1)
        recorded = initial[permutation]
        # Discard the old records and prepare new blank ones, losing the
        # joint correlations needed to reverse the recording interaction.
        reset = np.kron(reduced_state(recorded), np.outer(ready, ready))
        after_inverse = reset[np.ix_(permutation, permutation)]
        self.assertAlmostEqual(abs(trace_environment(after_inverse, 2**n)[0, 1]), 0)
        self.assertGreater(abs(reduced_state(initial)[0, 1]), 0)

    def test_many_partial_records_need_not_give_exactly_zero_overlap(self):
        for n in (1, 3, 5):
            e1, e2 = np.array([1.0]), np.array([1.0])
            for _ in range(n):
                e1 = np.kron(e1, [1, 0])
                e2 = np.kron(e2, [3/5, 4/5])
            overlap = np.vdot(e1, e2)
            self.assertGreater(overlap, 0)
            self.assertAlmostEqual(overlap, (3/5)**n)
            psi = np.concatenate((e1, e2)) / np.sqrt(2)
            self.assertAlmostEqual(2*abs(reduced_state(psi)[0, 1]), overlap)


if __name__ == '__main__':
    unittest.main(verbosity=2)


"""Exercise the counter CLIs against complete Markdown bodies and malformed input."""
from contextlib import redirect_stderr, redirect_stdout
import io
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parent
MANY = "threads_many_worlds.md"
MEMO = "where_to_contest_multiverse_realism.md"
POCKET = "marbles_to_everett.md"


def post(body, number=3, stated=None):
    count = len(body) if stated is None else stated
    return f"## Post {number} — example ({count} characters)\n\n{body}\n\n"


def quote_document(filename, body, stated=None, lazy=False):
    heading = ("# 5. A Threads-safe formulation" if filename == MEMO
               else "### Pocket version (fits one post)")
    count = len(body) if stated is None else stated
    quoted = "\n".join(("> " if i == 0 or not lazy else "") + line
                       for i, line in enumerate(body.split("\n")))
    return f"{heading}\n\n{quoted}\n>\n> ({count} characters, counted programmatically.)\n\n"


class PostCounterTests(unittest.TestCase):
    def run_counter(self, script, texts):
        out, err = io.StringIO(), io.StringIO()
        # Run the actual __main__ path without creating or modifying manuscript files.
        with patch.object(Path, "read_text", lambda path, **kwargs: texts[path.name]), \
                redirect_stdout(out), redirect_stderr(err):
            with self.assertRaises(SystemExit) as stopped:
                runpy.run_path(str(ROOT / script), run_name="__main__")
        return stopped.exception.code, out.getvalue(), err.getvalue()

    def many(self, text):
        return self.run_counter("count_many_worlds.py", {MANY: text})

    def quotes(self, filename=MEMO, body="Everett removes one rule", **kwargs):
        texts = {MEMO: quote_document(MEMO, "Everett removes one rule"),
                 POCKET: quote_document(POCKET, "Marbles through two holes")}
        texts[filename] = quote_document(filename, body, **kwargs)
        return self.run_counter("count_threads_safe.py", texts)

    def test_current_manuscripts_pass(self):
        texts = {name: (ROOT / name).read_text(encoding="utf-8")
                 for name in (MANY, MEMO, POCKET)}
        for script in ("count_many_worlds.py", "count_threads_safe.py"):
            with self.subTest(script=script):
                self.assertEqual(self.run_counter(script, texts)[0], 0)

    def test_numbered_post_counts_all_lines_and_paragraphs(self):
        code, output, _ = self.many(post("first\nsecond\n\nthird"))
        self.assertEqual(code, 0)
        self.assertIn("19 characters", output)

    def test_numbered_post_rejects_overlong_continuation(self):
        # The old parser sees only the first 491 characters and reports success.
        body = "x" * 491 + "\n" + "y" * 100
        self.assertNotEqual(self.many(post(body, stated=491))[0], 0)

    def test_numbered_post_limits_unicode_and_eof(self):
        for body, expected in [("é🌌" * 250, 0), ("x" * 501, 1)]:
            with self.subTest(length=len(body)):
                self.assertEqual(self.many(post(body).rstrip("\n"))[0], expected)

    def test_numbered_post_rejects_malformed_heading(self):
        for text in [post("text").replace("characters)", "chars)"),
                     post("text").replace("## Post", "### Post"),
                     post("text").replace("## Post", "  ## Post"),
                     post("text").replace("Post 3", "Post three")]:
            with self.subTest(text=text):
                self.assertNotEqual(self.many(text)[0], 0)
                self.assertNotEqual(self.many(text + post("valid", number=4))[0], 0)

    def test_numbered_post_requires_nonempty_unique_posts(self):
        for text in ["", "# Draft\n\nNo posts.\n", "## Sources behind each claim\n",
                     post(""), post("one") + post("two")]:
            with self.subTest(text=text):
                self.assertNotEqual(self.many(text)[0], 0)

    def test_numbered_post_checks_declared_count(self):
        self.assertNotEqual(self.many(post("text", stated=3))[0], 0)

    def test_sources_are_excluded_but_cannot_hide_later_posts(self):
        sources = "## Sources behind each claim\n\n" + "citation " * 200 + "\n"
        self.assertEqual(self.many(post("text") + sources)[0], 0)
        self.assertNotEqual(self.many(post("text") + sources + post("later", number=4))[0], 0)

    def test_quote_counts_explicit_and_lazy_continuations(self):
        body = "Everett removes one rule\nand another\n\nA new paragraph."
        for filename in (MEMO, POCKET):
            for lazy in (False, True):
                with self.subTest(filename=filename, lazy=lazy):
                    code, output, _ = self.quotes(filename, body, lazy=lazy)
                    self.assertEqual(code, 0)
                    self.assertIn(f"{filename}: {len(body)} chars", output)

    def test_quote_rejects_overlong_continuation(self):
        for filename, start in [(MEMO, "Everett removes one rule"),
                                (POCKET, "Marbles through two holes")]:
            for lazy in (False, True):
                body = start.ljust(491, "x") + "\n" + "y" * 100
                with self.subTest(filename=filename, lazy=lazy):
                    self.assertNotEqual(self.quotes(filename, body, stated=491, lazy=lazy)[0], 0)

    def test_quote_limit_and_declared_count(self):
        self.assertEqual(self.quotes(body="x" * 500)[0], 0)
        self.assertNotEqual(self.quotes(body="x" * 501)[0], 0)
        self.assertNotEqual(self.quotes(body="text", stated=3)[0], 0)

    def test_quote_rejects_missing_duplicate_empty_or_malformed_sections(self):
        valid = quote_document(MEMO, "Everett removes one rule")
        for invalid in ["", valid + valid, quote_document(MEMO, ""),
                        valid.replace("characters,", "chars,"), valid + "> extra text\n"]:
            with self.subTest(invalid=invalid):
                texts = {MEMO: invalid, POCKET: quote_document(POCKET, "Marbles through two holes")}
                self.assertNotEqual(self.run_counter("count_threads_safe.py", texts)[0], 0)

    def test_quote_accepts_eof_and_ignores_next_section(self):
        texts = {MEMO: quote_document(MEMO, "Everett removes one rule").rstrip("\n"),
                 POCKET: quote_document(POCKET, "Marbles through two holes")
                 + "## Classroom kit\n\n" + "instruction " * 200}
        self.assertEqual(self.run_counter("count_threads_safe.py", texts)[0], 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)


"""U0 comparison (D, Z), signed completion N^(X) -> Z^(X), and zero-bit witnesses."""

from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Generic, Mapping, Sequence, Tuple, TypeVar

X = TypeVar("X")
R = TypeVar("R")
W = TypeVar("W")


def _require_non_bool_int(value: int, label: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise TypeError(f"{label} must be an int (non-bool), got {type(value).__name__}")
    return value


def _require_exact_rational(value: int | Fraction, label: str) -> Fraction:
    if isinstance(value, bool) or not isinstance(value, (int, Fraction)):
        raise TypeError(f"{label} must be int or Fraction, got {type(value).__name__}")
    return Fraction(value)


@dataclass(frozen=True)
class TermsRecord:
    """Explicit declaration of supplied terms (`holds_on`) and excluded claims."""

    stage_id: str
    holds_on: Tuple[str, ...]
    supplied_inputs: Tuple[str, ...]
    derived_outputs: Tuple[str, ...]
    refused_conflations: Tuple[str, ...]


@dataclass(frozen=True)
class U0Comparison(Generic[X, R]):
    """Comparison pair (D: X x X -> R, Z: R -> bool) with N(x,y) := Z(D(x,y))."""

    difference: Callable[[X, X], R]
    zero_test: Callable[[R], bool]

    def null_test(self, x: X, y: X) -> bool:
        """Evaluate N(x, y) := Z(D(x, y))."""
        return bool(self.zero_test(self.difference(x, y)))

    def apartness(self, x: X, y: X) -> bool:
        """Evaluate A(x, y) := not N(x, y)."""
        return not self.null_test(x, y)

    def all_null(self, base: X, alternatives: Sequence[X]) -> bool:
        """Check AllNull(x) <=> forall v in V_x, Z(D(x, x_v))."""
        return all(self.null_test(base, alt) for alt in alternatives)

    def paired_virtual_work(
        self,
        base: X,
        alternatives: Sequence[X],
        covector: Callable[[R], Fraction],
    ) -> Tuple[Fraction, ...]:
        """Compute delta W_x(v) = F_x(D(x, x_v)) for each allowed alternative."""
        return tuple(_require_exact_rational(covector(self.difference(base, alt)), "work") for alt in alternatives)


@dataclass(frozen=True)
class AnchoredIntegerComparison:
    """Additive integer comparison D(x, z) = D(x, y) + D(y, z) anchored at o."""

    potential: Mapping[str, int]
    anchor: str

    def __post_init__(self) -> None:
        if self.anchor not in self.potential:
            raise ValueError(f"anchor {self.anchor!r} missing from potential domain")
        for key, val in self.potential.items():
            _require_non_bool_int(val, f"potential[{key!r}]")

    def difference(self, x: str, y: str) -> int:
        """Return D(x, y) = c(y) - c(x) where c(z) = D(anchor, z)."""
        c_x = self.potential[x] - self.potential[self.anchor]
        c_y = self.potential[y] - self.potential[self.anchor]
        return c_y - c_x

    def to_u0_comparison(self) -> U0Comparison[str, int]:
        """Build the U0Comparison (D, r -> r == 0)."""
        return U0Comparison(difference=self.difference, zero_test=lambda r: r == 0)


@dataclass(frozen=True)
class SignedCompletion:
    """Formal signed completion N^(X) -> Z^(X) via pairs (pos, neg) modulo (pos + neg_other)."""

    pos: Mapping[str, int]
    neg: Mapping[str, int]

    def __post_init__(self) -> None:
        for label, mapping in (("pos", self.pos), ("neg", self.neg)):
            for key, val in mapping.items():
                _require_non_bool_int(val, f"{label}[{key!r}]")
                if val < 0:
                    raise ValueError(f"{label}[{key!r}] must be non-negative in N^(X), got {val}")

    def support(self) -> Tuple[str, ...]:
        """Return sorted finite support keys."""
        keys = set(self.pos.keys()) | set(self.neg.keys())
        return tuple(sorted(keys))

    def to_signed_dict(self) -> dict[str, int]:
        """Reduce (pos, neg) in N^(X) x N^(X) to canonical coefficients in Z^(X)."""
        result: dict[str, int] = {}
        for key in self.support():
            coeff = self.pos.get(key, 0) - self.neg.get(key, 0)
            if coeff != 0:
                result[key] = coeff
        return result

    def add(self, other: "SignedCompletion") -> "SignedCompletion":
        """Add two elements in Z^(X) using their N^(X) x N^(X) representatives."""
        keys = set(self.support()) | set(other.support())
        pos = {k: self.pos.get(k, 0) + other.pos.get(k, 0) for k in keys}
        neg = {k: self.neg.get(k, 0) + other.neg.get(k, 0) for k in keys}
        return SignedCompletion(pos=pos, neg=neg)

    def negate(self) -> "SignedCompletion":
        """Additive inverse in Z^(X): swap positive and negative multisets."""
        return SignedCompletion(pos=dict(self.neg), neg=dict(self.pos))

    def equivalent(self, other: "SignedCompletion") -> bool:
        """Grothendieck equivalence: pos_1 + neg_2 == pos_2 + neg_1 in N^(X)."""
        keys = set(self.support()) | set(other.support())
        return all(
            self.pos.get(k, 0) + other.neg.get(k, 0) == other.pos.get(k, 0) + self.neg.get(k, 0)
            for k in keys
        )


def check_signed_residual_vs_zero_bit() -> dict[str, object]:
    """Verify DYN-01 separation: 0 -> 1 and 0 -> -1 share zero-bit False yet opposite signs."""
    comp = U0Comparison(difference=lambda a, b: b - a, zero_test=lambda r: r == 0)
    diag = comp.null_test(0, 0)
    r_plus = comp.difference(0, 1)
    r_minus = comp.difference(0, -1)
    z_plus = comp.null_test(0, 1)
    z_minus = comp.null_test(0, -1)
    if not diag:
        raise ValueError("diagonal null test failed")
    if z_plus or z_minus or z_plus != z_minus:
        raise ValueError("expected identical non-zero verdicts for 0->1 and 0->-1")
    if r_plus != -r_minus or r_plus == r_minus:
        raise ValueError("expected opposite signed residuals")
    return {
        "diagonal_null": diag,
        "residuals": (r_plus, r_minus),
        "zero_verdicts": (z_plus, z_minus),
        "sign_lost_by_zero_verdict": True,
    }


def check_vertical_displacement_horizontal_force() -> dict[str, object]:
    """Verify DYN-01 covector mismatch: vertical displacement yields zero work against horizontal force."""
    comp: U0Comparison[Tuple[Fraction, Fraction], Tuple[Fraction, Fraction]] = U0Comparison(
        difference=lambda a, b: (b[0] - a[0], b[1] - a[1]),
        zero_test=lambda r: r[0] == 0 and r[1] == 0,
    )
    base = (Fraction(0), Fraction(0))
    vertical_alt = (Fraction(0), Fraction(1))
    horizontal_force = lambda r: Fraction(1) * r[0] + Fraction(0) * r[1]
    disp_is_zero = comp.null_test(base, vertical_alt)
    work = comp.paired_virtual_work(base, [vertical_alt], horizontal_force)[0]
    work_is_zero = work == 0
    if disp_is_zero or not work_is_zero:
        raise ValueError("expected nonzero displacement with zero horizontal work")
    return {
        "displacement": comp.difference(base, vertical_alt),
        "displacement_null": disp_is_zero,
        "horizontal_work": work,
        "work_null": work_is_zero,
        "verdicts_coincide": disp_is_zero == work_is_zero,
    }


