```python
import hashlib
import itertools
import json
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple, Any

# ==============================================================================
# OMEGA ENGINE / PRIME TRIAD PROTOCOL SCAFFOLDING (AuthorityEffect: None)
# Clean Architecture: Domain Types != Protocol Stages; Exact Arithmetic Only
# ==============================================================================

def sha256_json(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()

@dataclass(frozen=True)
class ScopeBinding:
    run: str
    carrier: str
    residual: str
    tape_head: str

    def commit(self) -> str:
        raw = f"oeprm.scope.v1|{self.run}|{self.carrier}|{self.residual}|{self.tape_head}".encode("utf-8")
        return hashlib.sha256(raw).hexdigest()

@dataclass(frozen=True)
class DdaEntry:
    step: int
    letter: str   # C, R, E, I, Lambda, D, M, T
    stage: str    # Prime-000, Prime-001, Prime-002
    label: str
    scope_commit: str
    payload_digest: str
    authority_effect: str = "None"

class DdaTape:
    """Append-only hash-chained DDC tape. Prime -1 refusals NEVER enter this tape."""
    def __init__(self, run_id: str):
        self.run_id = run_id
        self.head: str = hashlib.sha256(f"genesis|{run_id}".encode("utf-8")).hexdigest()
        self.entries: List[DdaEntry] = []
        self.intake_refusals: List[Dict[str, Any]] = []  # Isolated off-tape (Prime -1)

    def bind_scope(self, carrier_obj: Any, residual_obj: Any) -> ScopeBinding:
        return ScopeBinding(
            run=self.run_id,
            carrier=sha256_json(carrier_obj),
            residual=sha256_json(residual_obj),
            tape_head=self.head,
        )

    def emit(self, letter: str, stage: str, label: str, scope: ScopeBinding, payload: Any) -> DdaEntry:
        assert letter in {"C", "R", "E", "I", "Λ", "D", "M", "T"}, f"Invalid DDC letter: {letter}"
        assert scope.tape_head == self.head, "SCOPE_MISMATCH: tape_head diverged!"
        p_digest = sha256_json(payload)
        s_commit = scope.commit()
        entry = DdaEntry(
            step=len(self.entries),
            letter=letter,
            stage=stage,
            label=label,
            scope_commit=s_commit,
            payload_digest=p_digest,
        )
        self.entries.append(entry)
        self.head = sha256_json({
            "prev": self.head,
            "step": entry.step,
            "letter": entry.letter,
            "scope": entry.scope_commit,
            "payload": entry.payload_digest,
        })
        return entry

# ==============================================================================
# PRIME -1: CANDIDATE PROPOSAL INTAKE & TRACE ISOLATION
# ==============================================================================

def prime_minus_1_intake(tape: DdaTape, candidate: Dict[str, Any]) -> Tuple[bool, str]:
    """Rejects floats, booleans-in-scalar-position, or missing carrier/boundary BEFORE DDC tape."""
    def check_no_bad_scalars(x: Any) -> Optional[str]:
        if isinstance(x, bool):
            return "BOOL_IN_SCALAR_POSITION"
        if isinstance(x, float):
            return "FLOAT_FORBIDDEN_EXACT_ARITHMETIC_ONLY"
        if isinstance(x, (list, tuple)):
            for item in x:
                err = check_no_bad_scalars(item)
                if err:
                    return err
        elif isinstance(x, dict):
            for v in x.values():
                err = check_no_bad_scalars(v)
                if err:
                    return err
        return None

    if "carrier" not in candidate or "demand" not in candidate:
        reason = "MISSING_CARRIER_OR_DEMAND"
        tape.intake_refusals.append({"candidate_id": candidate.get("id", "?"), "reason": reason, "enters_dda_trace": False})
        return False, reason
    if "scalars" in candidate:
        err = check_no_bad_scalars(candidate["scalars"])
        if err:
            tape.intake_refusals.append({"candidate_id": candidate.get("id", "?"), "reason": err, "enters_dda_trace": False})
            return False, err
    return True, "PROPOSED_ONLY"

# ==============================================================================
# TARGET 1: INPUT IR — SCOPED CONSTRAINT DIAGRAM WITH EXPOSED BOUNDARY
# ==============================================================================

@dataclass(frozen=True)
class Atom:
    name: str
    args: Tuple[str, ...]
    table: FrozenSet[Tuple[int, ...]]

@dataclass(frozen=True)
class ScopedDiagramIR:
    name: str
    alphabet: Tuple[int, ...]
    boundary: Tuple[str, ...]
    private: Tuple[str, ...]
    atoms: Tuple[Atom, ...]

    def lower_boundary_profile(self) -> Dict[Tuple[int, ...], int]:
        """Exact fiber-count evaluation forgetting private names & syntactic nesting."""
        all_ports = self.boundary + self.private
        idx_map = {p: i for i, p in enumerate(all_ports)}
        b_len = len(self.boundary)
        profile = {b: 0 for b in itertools.product(self.alphabet, repeat=b_len)}
        for b_assign in profile:
            cnt = 0
            for h_assign in itertools.product(self.alphabet, repeat=len(self.private)):
                full = b_assign + h_assign
                if all(tuple(full[idx_map[a]] for a in atom.args) in atom.table for atom in self.atoms):
                    cnt += 1
            profile[b_assign] = cnt
        return profile

    def profile_vector(self) -> List[int]:
        prof = self.lower_boundary_profile()
        return [prof[k] for k in sorted(prof.keys())]

    def support_vector(self) -> List[int]:
        return [1 if c > 0 else 0 for c in self.profile_vector()]

# Standard Boolean tables
T_TABLE = frozenset({(0,0,0), (0,1,1), (1,0,1), (1,1,0)})
I_TABLE = frozenset({(0,0), (1,1)})
X_TABLE = frozenset({(0,1), (1,0)})
O_TABLE = frozenset({(0,1), (1,0), (1,1)})
EVEN4_TABLE = frozenset(v for v in itertools.product([0,1], repeat=4) if sum(v) % 2 == 0)

# ==============================================================================
# TARGET 2: FIRST NF — OBSERVATIONAL CANONICAL FORMS (RREF FOR N, UNION-CLOSURE FOR B)
# ==============================================================================

def exact_rref(matrix: List[List[int]]) -> List[List[Fraction]]:
    """Exact rational RREF with nonzero rows only. Canonical normal form for span_Q(A)."""
    if not matrix:
        return []
    m = [[Fraction(x) for x in row] for row in matrix]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        pivot = None
        for i in range(r, rows):
            if m[i][c] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        m[r], m[pivot] = m[pivot], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                factor = m[i][c]
                m[i] = [m[i][k] - factor * m[r][k] for k in range(cols)]
        r += 1
    return [row for row in m if any(x != 0 for x in row)]

def decide_N_recoverable(A: List[List[int]], target: List[int]) -> Dict[str, Any]:
    """
    Decides target <=_N A (i.e. target in span_Q(A)).
    Positive receipt: exact rational decoder coefficients c_i with sum c_i A_i = target.
    Negative receipt: exact nonnegative integer vectors (f, g) with A f = A g and target.f != target.g.
    """
    n_cols = len(target)
    rref_A = exact_rref(A)
    # Solve A^T c = target (find linear combination of rows of A equal to target)
    # Augmented matrix [A^T | target]
    if not A:
        if all(x == 0 for x in target):
            return {"recoverable": True, "decoder_coeffs": [], "rref_NF": []}
        else:
            f = [1 if x > 0 else 0 for x in target]
            g = [0] * n_cols
            return {"recoverable": False, "collision_f": f, "collision_g": g, "rref_NF": []}

    num_rows = len(A)
    aug = [[Fraction(A[r][c]) for r in range(num_rows)] + [Fraction(target[c])] for c in range(n_cols)]
    # RREF on aug
    r_idx = 0
    piv_cols = []
    for c in range(num_rows):
        pivot = next((i for i in range(r_idx, n_cols) if aug[i][c] != 0), None)
        if pivot is None:
            continue
        aug[r_idx], aug[pivot] = aug[pivot], aug[r_idx]
        pv = aug[r_idx][c]
        aug[r_idx] = [x / pv for x in aug[r_idx]]
        for i in range(n_cols):
            if i != r_idx and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][k] - fac * aug[r_idx][k] for k in range(num_rows + 1)]
        piv_cols.append(c)
        r_idx += 1

    inconsistent = any(all(aug[i][k] == 0 for k in range(num_rows)) and aug[i][num_rows] != 0 for i in range(n_cols))
    if not inconsistent:
        coeffs = [Fraction(0)] * num_rows
        for i, pc in enumerate(piv_cols):
            coeffs[pc] = aug[i][num_rows]
        # Independent check: sum coeffs[k]*A[k] == target
        check_vec = [sum(coeffs[k] * A[k][j] for k in range(num_rows)) for j in range(n_cols)]
        assert check_vec == [Fraction(x) for x in target]
        return {
            "recoverable": True,
            "decoder_coeffs": [str(c) for c in coeffs],
            "rref_NF": [[str(x) for x in row] for row in rref_A],
        }
    else:
        # Find z in ker(A) with target.z != 0 using RREF(A)
        piv_map = {}
        for row in rref_A:
            pc = next(j for j, val in enumerate(row) if val != 0)
            piv_map[pc] = row
        free_cols = [j for j in range(n_cols) if j not in piv_map]
        # Build nullspace basis vectors of A
        null_basis = []
        for fc in free_cols:
            vec = [Fraction(0)] * n_cols
            vec[fc] = Fraction(1)
            for pc, row in piv_map.items():
                vec[pc] = -row[fc]
            null_basis.append(vec)
        # Pick one basis vector z with target.z != 0
        sep_z = None
        for z in null_basis:
            if sum(Fraction(target[j]) * z[j] for j in range(n_cols)) != 0:
                sep_z = z
                break
        assert sep_z is not None
        # Clear denominators to integer z_int, then split into f = max(z,0), g = max(-z,0)
        from math import lcm
        denom = 1
        for x in sep_z:
            denom = lcm(denom, x.denominator)
        z_int = [int(x * denom) for x in sep_z]
        f = [x if x > 0 else 0 for x in z_int]
        g = [-x if x < 0 else 0 for x in z_int]
        # Independent replay check
        assert [sum(w[j]*f[j] for j in range(n_cols)) for w in A] == [sum(w[j]*g[j] for j in range(n_cols)) for w in A]
        assert sum(target[j]*f[j] for j in range(n_cols)) != sum(target[j]*g[j] for j in range(n_cols))
        return {
            "recoverable": False,
            "collision_f": f,
            "collision_g": g,
            "rref_NF": [[str(x) for x in row] for row in rref_A],
        }

def support_mask(vec: Sequence[int]) -> int:
    m = 0
    for i, x in enumerate(vec):
        if x > 0:
            m |= (1 << i)
    return m

def union_closure_NF(A: List[List[int]]) -> List[int]:
    """Canonical ordered bitmasks of finite unions of generator supports (including 0)."""
    closed = {0}
    for w in A:
        sm = support_mask(w)
        closed = closed | {c | sm for c in closed}
    return sorted(closed)

def decide_B_recoverable(A: List[List[int]], target: List[int]) -> Dict[str, Any]:
    """
    Decides target <=_B A (i.e. supp(target) in U(A)).
    Positive receipt: subset of generator indices whose support union equals supp(target).
    Negative receipt: complement pair (f = 1_{J\R}, g = 1_{(J\R) U {x}}) colliding on B_A and separating B_target.
    """
    n_cols = len(target)
    R = support_mask(target)
    u_nf = union_closure_NF(A)
    gen_masks = [support_mask(w) for w in A]
    sub_indices = [i for i, gm in enumerate(gen_masks) if (gm & ~R) == 0 and gm != 0]
    R_prime = 0
    for i in sub_indices:
        R_prime |= gen_masks[i]

    if R_prime == R:
        # Independent check
        assert (R in u_nf)
        return {
            "recoverable": True,
            "disjunction_generator_indices": sub_indices,
            "union_closure_NF": u_nf,
        }
    else:
        # Uncovered coordinate x in R \ R_prime
        diff = R & ~R_prime
        x = (diff & -diff).bit_length() - 1
        full_mask = (1 << n_cols) - 1
        comp_mask = full_mask ^ R
        f = [1 if (comp_mask >> i) & 1 else 0 for i in range(n_cols)]
        g = [1 if ((comp_mask | (1 << x)) >> i) & 1 else 0 for i in range(n_cols)]
        # Independent replay check
        bA_f = [int(sum(w[i]*f[i] for i in range(n_cols)) > 0) for w in A]
        bA_g = [int(sum(w[i]*g[i] for i in range(n_cols)) > 0) for w in A]
        br_f = int(sum(target[i]*f[i] for i in range(n_cols)) > 0)
        br_g = int(sum(target[i]*g[i] for i in range(n_cols)) > 0)
        assert bA_f == bA_g and br_f == 0 and br_g == 1
        return {
            "recoverable": False,
            "collision_f": f,
            "collision_g": g,
            "uncovered_coord": x,
            "union_closure_NF": u_nf,
        }

# ==============================================================================
# TARGET 3: SECOND NF — CONSTRUCTIVE SEMIRING S(A) OVERFLOW DECISION PROCEDURE
# ==============================================================================

def sat_trunc(vec: Tuple[int, ...], cap: Tuple[int, ...]) -> Tuple[int, ...]:
    """Coordinatewise truncation with overflow marker cap[i] = r[i] + 1."""
    return tuple(v if v <= c else c for v, c in zip(vec, cap))

def sat_add(a: Tuple[int, ...], b: Tuple[int, ...], cap: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(min(x + y, c) for x, y, c in zip(a, b, cap))

def sat_mul(a: Tuple[int, ...], b: Tuple[int, ...], cap: Tuple[int, ...]) -> Tuple[int, ...]:
    # Crucially: 0 * overflow == 0! Standard Python x*y handles 0*cap[i] == 0 automatically.
    return tuple(min(x * y, c) for x, y, c in zip(a, b, cap))

def eval_semiring_expr(expr: Any, gens: List[Tuple[int, ...]], dim: int) -> Tuple[int, ...]:
    """Independent exact unbounded evaluator over N_0^dim for positive receipts."""
    tag = expr[0]
    if tag == "0":
        return tuple([0] * dim)
    if tag == "1":
        return tuple([1] * dim)
    if tag == "gen":
        return gens[expr[1]]
    if tag == "+":
        a = eval_semiring_expr(expr[1], gens, dim)
        b = eval_semiring_expr(expr[2], gens, dim)
        return tuple(x + y for x, y in zip(a, b))
    if tag == "*":
        a = eval_semiring_expr(expr[1], gens, dim)
        b = eval_semiring_expr(expr[2], gens, dim)
        return tuple(x * y for x, y in zip(a, b))
    raise ValueError(f"Unknown expr tag: {tag}")

def verify_negative_semiring_receipt(
    gens: List[Tuple[int, ...]], target: Tuple[int, ...], closed_set: Set[Tuple[int, ...]]
) -> bool:
    """Independent verifier for negative semiring closure receipts."""
    dim = len(target)
    cap = tuple(r + 1 for r in target)
    if target in closed_set:
        return False
    zero = tuple([0] * dim)
    one = sat_trunc(tuple([1] * dim), cap)
    if zero not in closed_set or one not in closed_set:
        return False
    for g in gens:
        if sat_trunc(g, cap) not in closed_set:
            return False
    for a in closed_set:
        for b in closed_set:
            if sat_add(a, b, cap) not in closed_set:
                return False
            if sat_mul(a, b, cap) not in closed_set:
                return False
    return True

def decide_semiring_membership(A: List[List[int]], target: List[int]) -> Dict[str, Any]:
    """Exact overflow decision procedure for target in S(A) with independently checked receipt."""
    dim = len(target)
    tgt = tuple(target)
    gens = [tuple(g) for g in A]
    cap = tuple(r + 1 for r in tgt)
    state_bound = 1
    for r in tgt:
        state_bound *= (r + 2)

    # Map saturated vector -> shortest expression AST
    expr_map: Dict[Tuple[int, ...], Any] = {}
    zero = tuple([0] * dim)
    one = sat_trunc(tuple([1] * dim), cap)
    expr_map[zero] = ("0",)
    if one not in expr_map:
        expr_map[one] = ("1",)
    for idx, g in enumerate(gens):
        tg = sat_trunc(g, cap)
        if tg not in expr_map:
            expr_map[tg] = ("gen", idx)

    if tgt in expr_map:
        expr = expr_map[tgt]
        assert eval_semiring_expr(expr, gens, dim) == tgt
        return {"in_S": True, "expr": expr, "closure_size": len(expr_map), "state_bound": state_bound}

    # BFS closure
    frontier = list(expr_map.keys())
    while frontier:
        next_frontier = []
        existing = list(expr_map.keys())
        for a in frontier:
            for b in existing:
                for op, val in [("+", sat_add(a, b, cap)), ("*", sat_mul(a, b, cap))]:
                    if val not in expr_map:
                        expr_map[val] = (op, expr_map[a], expr_map[b])
                        if val == tgt:
                            expr = expr_map[val]
                            # Independent exact replay over unbounded N_0!
                            replayed = eval_semiring_expr(expr, gens, dim)
                            assert replayed == tgt, f"Replay mismatch: {replayed} != {tgt}"
                            return {
                                "in_S": True,
                                "expr": expr,
                                "closure_size": len(expr_map),
                                "state_bound": state_bound,
                            }
                        next_frontier.append(val)
        frontier = next_frontier

    closed_set = set(expr_map.keys())
    assert verify_negative_semiring_receipt(gens, tgt, closed_set), "Negative receipt failed independent check!"
    return {
        "in_S": False,
        "negative_receipt_verified": True,
        "closed_set_size": len(closed_set),
        "state_bound": state_bound,
        "closed_set_digest": sha256_json(sorted(closed_set)),
    }

def decide_semiring_equality(A: List[List[int]], C: List[List[int]]) -> Dict[str, Any]:
    """Exact S(A) == S(C) via mutual generator membership."""
    a_in_c = [decide_semiring_membership(C, g) for g in A]
    c_in_a = [decide_semiring_membership(A, g) for g in C]
    eq = all(r["in_S"] for r in a_in_c) and all(r["in_S"] for r in c_in_a)
    sep = None
    for g, r in zip(A, a_in_c):
        if not r["in_S"]:
            sep = {"direction": "A\\S(C)", "witness": g, "receipt": r}
            break
    if sep is None:
        for g, r in zip(C, c_in_a):
            if not r["in_S"]:
                sep = {"direction": "C\\S(A)", "witness": g, "receipt": r}
                break
    return {"equal": eq, "separator": sep}

# ==============================================================================
# REAL LEAN R0 SOURCE-TO-IR ADEQUACY CHECKER (0.0.0.0.2 - 0.0.0.0.7)
# ==============================================================================

def lower_finite_report_to_tests(cases: List[str], report_fn) -> Tuple[List[List[int]], Dict[Any, int]]:
    """
    Lowers a finite Lean Report (X -> R) to indicator test weights in {0,1}^X (one row per realized report value).
    Adequacy invariant: pi(a) = pi(b) iff B_A(e_a) = B_A(e_b) iff N_A(e_a) = N_A(e_b).
    And a finite demand need: X -> Q factors through pi iff every need-indicator row is in span_Q(A) AND U(A)!
    """
    vals = []
    for c in cases:
        v = report_fn(c)
        if v not in vals:
            vals.append(v)
    val_to_row = {v: i for i, v in enumerate(vals)}
    matrix = [[1 if report_fn(c) == v else 0 for c in cases] for v in vals]
    return matrix, val_to_row

def check_lean_adequacy(
    decl_name: str,
    cases: List[str],
    lean_report,
    lean_demand,
    expected_factors: bool,
) -> Dict[str, Any]:
    """
    Independently evaluates:
      (1) Lean-side exact semantics: Factors pi need <-> forall a,b, pi(a)=pi(b) -> need(a)=need(b)
          (0.0.0.0.3.Obstruction.realized_fiber_decode_iff)
      (2) Lowered First-NF semantics: every need-fiber indicator row r is <=_N A and <=_B A.
    Verifies exact commuting square + emits Prime 001 Loss Ledger of erased Lean syntax.
    """
    # (1) Lean semantic side
    lean_obstructions = []
    for a in cases:
        for b in cases:
            if lean_report(a) == lean_report(b) and lean_demand(a) != lean_demand(b):
                lean_obstructions.append((a, b))
    lean_factors = (len(lean_obstructions) == 0)
    assert lean_factors == expected_factors

    # (2) Lowered IR / First NF side
    A_rep, _ = lower_finite_report_to_tests(cases, lean_report)
    Q_dem, _ = lower_finite_report_to_tests(cases, lean_demand)
    nf_N_results = [decide_N_recoverable(A_rep, q_row) for q_row in Q_dem]
    nf_B_results = [decide_B_recoverable(A_rep, q_row) for q_row in Q_dem]
    nf_N_factors = all(res["recoverable"] for res in nf_N_results)
    nf_B_factors = all(res["recoverable"] for res in nf_B_results)

    # Adequacy theorem check: Lean Factors <-> Lowered N-NF <-> Lowered B-NF
    adequacy_holds = (lean_factors == nf_N_factors == nf_B_factors)
    assert adequacy_holds, f"ADEQUACY_FAILURE on {decl_name}!"

    return {
        "declaration": decl_name,
        "cases": cases,
        "lean_factors": lean_factors,
        "lean_cert_pairs": lean_obstructions[:2],
        "lowered_N_factors": nf_N_factors,
        "lowered_B_factors": nf_B_factors,
        "lowered_RREF_NF": exact_rref(A_rep) and [[str(x) for x in r] for r in exact_rref(A_rep)],
        "lowered_U_NF": union_closure_NF(A_rep),
        "adequacy_verified": adequacy_holds,
        "prime_001_loss_ledger": [
            "Lean universe levels (u, v, w)",
            "Inductive constructor names / proof terms",
            "Off-image codomain values (when non-surjective, e.g. Unit -> Empty)",
        ],
    }

# ==============================================================================
# EXECUTE FULL OMEGA-STYLE RUN ON FIXED TARGET P<ALEPH-IR-NF-01>
# ==============================================================================

tape = DdaTape(run_id="ALEPH-IR-NF-01-RUN-2026-12-15")
open_obligations = {
    "O1_intake_isolation",
    "O2_input_ir_lowering_and_falsifiers",
    "O3_first_nf_counts_and_existence",
    "O4_second_nf_overflow_semiring_and_trap",
    "O5_lean_r0_source_to_ir_adequacy",
}

print("=== STAGE PRIME -1: CANDIDATE INTAKE & TRACE ISOLATION ===")
bad_cand_1 = {"id": "BAD-FLOAT-01", "carrier": "J=abc", "demand": "r=010", "scalars": [0.5, 1.0]}
bad_cand_2 = {"id": "BAD-UNSCOPED-02", "demand": "r=010"}
good_cand = {"id": "ALEPH-IR-NF-01", "carrier": "finite_diagrams_and_R0_reports", "demand": "3_end_targets_plus_adequacy", "scalars": [0, 1, 2]}
for c in [bad_cand_1, bad_cand_2, good_cand]:
    ok, status = prime_minus_1_intake(tape, c)
    print(f"  Intake {c['id']}: ok={ok}, status={status}, on_dda_tape={len(tape.entries)}")
assert len(tape.entries) == 0 and len(tape.intake_refusals) == 2
open_obligations.remove("O1_intake_isolation")

print("\n=== STAGE PRIME 000: TARGET 1 — INPUT IR LOWERING & SMALLEST REJECTED ERASURES ===")
d_even4_direct = ScopedDiagramIR("even4_direct", (0,1), ("a","b","c","d"), (), (Atom("E4", ("a","b","c","d"), EVEN4_TABLE),))
d_even4_shared = ScopedDiagramIR("even4_shared_t", (0,1), ("a","b","c","d"), ("t",), (Atom("T", ("a","b","t"), T_TABLE), Atom("T", ("c","d","t"), T_TABLE)))
d_even4_split  = ScopedDiagramIR("even4_split_tu", (0,1), ("a","b","c","d"), ("t","u"), (Atom("T", ("a","b","t"), T_TABLE), Atom("T", ("c","d","u"), T_TABLE)))
d_even4_flip   = ScopedDiagramIR("even4_odd_Xtu", (0,1), ("a","b","c","d"), ("t","u"), (Atom("T", ("a","b","t"), T_TABLE), Atom("T", ("c","d","u"), T_TABLE), Atom("X", ("t","u"), X_TABLE)))

p_direct = d_even4_direct.lower_boundary_profile()
p_shared = d_even4_shared.lower_boundary_profile()
p_split  = d_even4_split.lower_boundary_profile()
p_flip   = d_even4_flip.lower_boundary_profile()
assert p_direct == p_shared
assert (p_shared[(0,0,0,1)], p_split[(0,0,0,1)], p_flip[(0,0,0,1)]) == (0, 1, 1)
assert (p_split[(0,0,0,0)], p_flip[(0,0,0,0)]) == (1, 0)

# Signed triangle & reopening hidden port falsifiers
tri_III = ScopedDiagramIR("tri_III", (0,1), ("a",), ("b","c"), (Atom("I",("a","b"),I_TABLE), Atom("I",("b","c"),I_TABLE), Atom("I",("c","a"),I_TABLE)))
tri_IIX = ScopedDiagramIR("tri_IIX", (0,1), ("a",), ("b","c"), (Atom("I",("a","b"),I_TABLE), Atom("I",("b","c"),I_TABLE), Atom("X",("c","a"),X_TABLE)))
assert tri_III.profile_vector() == [1, 1] and sum(tri_III.profile_vector()) == 2
assert tri_IIX.profile_vector() == [0, 0] and sum(tri_IIX.profile_vector()) == 0

ih_hidden = ScopedDiagramIR("I_xh_hidden", (0,1), ("x",), ("h",), (Atom("I",("x","h"),I_TABLE),))
xh_hidden = ScopedDiagramIR("X_xh_hidden", (0,1), ("x",), ("h",), (Atom("X",("x","h"),X_TABLE),))
ih_open   = ScopedDiagramIR("I_xh_open",   (0,1), ("x","h"), (), (Atom("I",("x","h"),I_TABLE),))
xh_open   = ScopedDiagramIR("X_xh_open",   (0,1), ("x","h"), (), (Atom("X",("x","h"),X_TABLE),))
assert ih_hidden.profile_vector() == xh_hidden.profile_vector() == [1, 1]
assert ih_open.lower_boundary_profile()[(0,0)] == 1 and xh_open.lower_boundary_profile()[(0,0)] == 0

# Exact 3-clause distinct-arg equality gadget from Round 5/6
k_I_star = ScopedDiagramIR("K_I_star", (0,1), ("a","b"), ("u","v"), (Atom("T",("a","b","u"),T_TABLE), Atom("T",("a","u","v"),T_TABLE), Atom("T",("b","u","v"),T_TABLE)))
k_I_prim = ScopedDiagramIR("I_prim",   (0,1), ("a","b"), (), (Atom("I",("a","b"),I_TABLE),))
assert k_I_star.lower_boundary_profile() == k_I_prim.lower_boundary_profile()

# Smallest useful pilot: J={a}, O(a,h)
pilot_empty = ScopedDiagramIR("O_empty", (0,1), ("a",), (), ())
pilot_star  = ScopedDiagramIR("O_star",  (0,1), ("a",), ("h",), (Atom("O",("a","h"),O_TABLE),))
assert pilot_empty.profile_vector() == [1, 1] and pilot_star.profile_vector() == [1, 2]

s1 = tape.bind_scope("Target1_ScopedDiagramIR", "even4+tri+reopen+KIstar+pilotO")
tape.emit("C", "Prime-000", "expose_target1_diagrams", s1, {"even4_match": True, "tri_counts": [2, 0], "KI_star_match": True})
s1_i = tape.bind_scope("Target1_ScopedDiagramIR", "falsifiers_verified")
e1 = tape.emit("I", "Prime-000", "receipt_target1", s1_i, {
    "even4_0001": [0, 1, 1], "split_vs_flip_0000": [1, 0],
    "reopen_h_00": [1, 0], "pilot_O_weights": [[1,1],[1,2]]
})
print(f"  Target 1 PASS | tape_step={e1.step} | digest={e1.payload_digest[:16]}...")
open_obligations.remove("O2_input_ir_lowering_and_falsifiers")

print("\n=== STAGE PRIME 000: TARGET 2 — FIRST NF (EXACT COUNTS RREF + EXISTENCE UNION-CLOSURE) ===")
W = [[1,0,0], [1,1,0], [1,0,1]]
U = [[1,0,0], [0,1,0], [0,0,1]]
V = [[2,0,0], [0,2,0], [0,0,2]]
r010 = [0,1,0]

assert exact_rref(W) == exact_rref(U) == exact_rref(V)
assert union_closure_NF(U) == union_closure_NF(V)
assert union_closure_NF(W) != union_closure_NF(U)

res_W_N = decide_N_recoverable(W, r010)
res_W_B = decide_B_recoverable(W, r010)
res_U_N = decide_N_recoverable(U, r010)
res_U_B = decide_B_recoverable(U, r010)
res_V_N = decide_N_recoverable(V, r010)
res_V_B = decide_B_recoverable(V, r010)
assert res_W_N["recoverable"] and not res_W_B["recoverable"]
assert res_U_N["recoverable"] and res_U_B["recoverable"]
assert res_V_N["recoverable"] and res_V_B["recoverable"]

# Pilot O(a,h) First NF check
A_pilot = [[1,1], [1,2]]
p_e0_N = decide_N_recoverable(A_pilot, [1,0])
p_e1_N = decide_N_recoverable(A_pilot, [0,1])
p_e0_B = decide_B_recoverable(A_pilot, [1,0])
assert p_e0_N["decoder_coeffs"] == ["2", "-1"]
assert p_e1_N["decoder_coeffs"] == ["-1", "1"]
assert not p_e0_B["recoverable"]

s2_r = tape.bind_scope("Target2_FirstNF", "r010_B_obstruction_on_W")
tape.emit("M", "Prime-000", "refuse_r010_B_on_W", s2_r, res_W_B)
s2_i = tape.bind_scope("Target2_FirstNF", "WUV_and_pilotO_checked")
e2 = tape.emit("I", "Prime-000", "receipt_target2", s2_i, {
    "W_N_coeffs": res_W_N["decoder_coeffs"],
    "V_N_coeffs": res_V_N["decoder_coeffs"],
    "W_B_collision": [res_W_B["collision_f"], res_W_B["collision_g"]],
    "pilot_O_e0_coeffs": p_e0_N["decoder_coeffs"],
    "pilot_O_e1_coeffs": p_e1_N["decoder_coeffs"],
    "pilot_O_e0_B_collision": [p_e0_B["collision_f"], p_e0_B["collision_g"]],
})
print(f"  W: r010<=_N={res_W_N['recoverable']} ({res_W_N['decoder_coeffs']}), r010<=_B={res_W_B['recoverable']} (f={res_W_B['collision_f']}, g={res_W_B['collision_g']})")
print(f"  Pilot O: e0={p_e0_N['decoder_coeffs']}, e1={p_e1_N['decoder_coeffs']}, e0<=_B={p_e0_B['recoverable']} (f={p_e0_B['collision_f']}, g={p_e0_B['collision_g']})")
print(f"  Target 2 PASS | tape_step={e2.step} | digest={e2.payload_digest[:16]}...")
open_obligations.remove("O3_first_nf_counts_and_existence")

print("\n=== STAGE PRIME 000: TARGET 3 — SECOND NF (OVERFLOW SEMIRING DECISION & SOUNDNESS TRAP) ===")
s_W_010 = decide_semiring_membership(W, r010)
s_U_010 = decide_semiring_membership(U, r010)
s_V_010 = decide_semiring_membership(V, r010)
assert not s_W_010["in_S"] and s_U_010["in_S"] and not s_V_010["in_S"]

# Mutual membership equality tests
eq_UV = decide_semiring_equality(U, V)
eq_pair_vs_W = decide_semiring_equality([[1,1,0],[1,0,1]], W)
assert not eq_UV["equal"]
assert eq_pair_vs_W["equal"]
# Confirm {110,101} vs W have DIFFERENT raw N and B kernels despite S-equality!
assert exact_rref([[1,1,0],[1,0,1]]) != exact_rref(W)
assert union_closure_NF([[1,1,0],[1,0,1]]) != union_closure_NF(W)

# Soundness trap from aleph_ir_nf_end_targets.md: A_trap = {(3,1,0), (0,1,1)}, target = (0,1,0)
# Naive box discarding drops (3,1,0) because 3 > 0; overflow marker retains (top,1,0) * (0,1,1) = (0,1,0)!
A_trap = [[3,1,0], [0,1,1]]
s_trap = decide_semiring_membership(A_trap, [0,1,0])
assert s_trap["in_S"] and s_trap["expr"] == ("*", ("gen", 0), ("gen", 1))

# Also verify naive discarding FAILS on A_trap!
def naive_discard_membership(A, target):
    cur = {tuple([0]*len(target)), tuple([1]*len(target))}
    for g in A:
        if all(x <= t for x, t in zip(g, target)):
            cur.add(tuple(g))
    # close under + and * keeping only vectors <= target
    changed = True
    while changed:
        changed = False
        add = set()
        for a in cur:
            for b in cur:
                for v in (tuple(x+y for x,y in zip(a,b)), tuple(x*y for x,y in zip(a,b))):
                    if all(x <= t for x, t in zip(v, target)) and v not in cur:
                        add.add(v)
        if add:
            cur |= add
            changed = True
    return tuple(target) in cur

assert naive_discard_membership(A_trap, [0,1,0]) is False  # Unsound false negative!

s3_m = tape.bind_scope("Target3_SecondNF", "r010_not_in_SV")
tape.emit("M", "Prime-000", "refuse_r010_in_SV", s3_m, s_V_010)
s3_i = tape.bind_scope("Target3_SecondNF", "overflow_semiring_and_trap_verified")
e3 = tape.emit("I", "Prime-000", "receipt_target3", s3_i, {
    "r010_in_SW": s_W_010["in_S"], "SW_neg_size": s_W_010["closed_set_size"],
    "r010_in_SU": s_U_010["in_S"],
    "r010_in_SV": s_V_010["in_S"], "SV_neg_size": s_V_010["closed_set_size"],
    "S_pair_eq_SW": eq_pair_vs_W["equal"], "S_U_eq_SV": eq_UV["equal"],
    "trap_overflow_finds_010": s_trap["in_S"], "trap_expr": s_trap["expr"],
    "naive_discard_unsound_miss": True,
})
print(f"  r010 in S(W)={s_W_010['in_S']} (neg closed set size {s_W_010['closed_set_size']}/{s_W_010['state_bound']})")
print(f"  r010 in S(V)={s_V_010['in_S']} (neg closed set size {s_V_010['closed_set_size']}/{s_V_010['state_bound']})")
print(f"  S({{110,101}})==S(W): {eq_pair_vs_W['equal']} | S(U)==S(V): {eq_UV['equal']}")
print(f"  Trap (3,1,0)*(0,1,1)=(0,1,0): overflow={s_trap['in_S']} {s_trap['expr']} vs naive_discard=False")
print(f"  Target 3 PASS | tape_step={e3.step} | digest={e3.payload_digest[:16]}...")
open_obligations.remove("O4_second_nf_overflow_semiring_and_trap")

print("\n=== STAGE PRIME 001: REAL LEAN R0 SOURCE-TO-IR ADEQUACY & LOSS LEDGER ===")
# 1. 0.0.0.0.2.Reports / 0.0.0.0.3.Obstruction: Occasion, pi, keepCase (blocked)
adq_occ_blocked = check_lean_adequacy(
    "Aleph.Obstruction.occasionCert (0.0.0.0.3)",
    ["alpha", "omega"],
    lean_report=lambda x: "token",
    lean_demand=lambda x: x,
    expected_factors=False,
)
# 2. 0.0.0.0.4.Refinement: rho = Joint pi keepCase, keepCase (factors)
adq_occ_refined = check_lean_adequacy(
    "Aleph.Refinement.paired_factors (0.0.0.0.4)",
    ["alpha", "omega"],
    lean_report=lambda x: ("token", x),
    lean_demand=lambda x: x,
    expected_factors=True,
)
# 3. 0.0.0.0.4.Refinement: pi, sameToken (constant demand factors)
adq_occ_const = check_lean_adequacy(
    "Aleph.Refinement.constant_need_factors (0.0.0.0.4)",
    ["alpha", "omega"],
    lean_report=lambda x: "token",
    lean_demand=lambda x: "token",
    expected_factors=True,
)
# 4. 0.0.0.0.5.AuthIncompleteness: selfReceipt vs toyValid (blocked), completeReceipt vs toyValid (factors)
adq_auth_blocked = check_lean_adequacy(
    "AuthorizationIncompleteness.self_receipt_blocks_authorization (0.0.0.0.5)",
    ["packet_false", "packet_true"],
    lean_report=lambda x: "()",
    lean_demand=lambda x: (x == "packet_true"),
    expected_factors=False,
)
adq_auth_ok = check_lean_adequacy(
    "AuthorizationIncompleteness.complete_receipt_decides_toy_contract (0.0.0.0.5)",
    ["packet_false", "packet_true"],
    lean_report=lambda x: (x == "packet_true"),
    lean_demand=lambda x: (x == "packet_true"),
    expected_factors=True,
)
# 5. 0.0.0.0.7.CriterionRetention: exactRecovery_does_not_force_commutation (continuation erasure falsifier!)
# Source X = Bool, target Y = Bool x Bool, up(x)=(x,false), down(p)=p.1, sourceOp(x)=false, targetOp(p)=(false, p.1)
# Static report down(up(x)) == x holds, and down(targetOp(up(x))) == sourceOp(x) holds,
# YET static report p.1 collapses targetOp(up(true))=(false,true) and up(sourceOp(true))=(false,false) -> commutation FAILS!
y_cases = ["(F,F)", "(F,T)", "(T,F)", "(T,T)"]
adq_crit_ret = check_lean_adequacy(
    "Aleph.Relation.exactRecovery_does_not_force_commutation (0.0.0.0.7)",
    y_cases,
    lean_report=lambda y: y[1],   # down = Prod.fst
    lean_demand=lambda y: y,      # full Y equality required for JudgedCommutation
    expected_factors=False,
)

# Verify Cross-Declaration Canonical NF Collapse BELOW LEAN!
# 0.0.0.0.3 (Occasion: pi vs keepCase) and 0.0.0.0.5 (Packet: selfReceipt vs toyValid)
# are TWO INDEPENDENT LEAN DECLARATIONS in different namespaces/types, yet they lower to the EXACT SAME First NF!
assert adq_occ_blocked["lowered_RREF_NF"] == adq_auth_blocked["lowered_RREF_NF"]
assert adq_occ_blocked["lowered_U_NF"] == adq_auth_blocked["lowered_U_NF"]
assert adq_occ_refined["lowered_RREF_NF"] == adq_auth_ok["lowered_RREF_NF"]
assert adq_occ_refined["lowered_U_NF"] == adq_auth_ok["lowered_U_NF"]

# Prime 001 Transport: arrives as PROPOSED, must be re-verified on target carrier!
transport_status = "PROPOSED_REVERIFIED_ON_TARGET"
s4_d = tape.bind_scope("Prime001_LeanR0_Transport", "lean_to_first_nf_loss_ledger")
tape.emit("D", "Prime-001", "erase_lean_syntax_record_loss", s4_d, {
    "transport_status": transport_status,
    "cross_decl_nf_collapse_blocked": adq_occ_blocked["lowered_RREF_NF"],
    "cross_decl_nf_collapse_factors": adq_occ_refined["lowered_RREF_NF"],
    "loss_ledger": adq_occ_blocked["prime_001_loss_ledger"],
})
s4_i = tape.bind_scope("Prime001_LeanR0_Transport", "six_lean_declarations_adequacy_verified")
e4 = tape.emit("I", "Prime-001", "receipt_lean_r0_adequacy", s4_i, {
    "checked_declarations": [
        adq_occ_blocked["declaration"], adq_occ_refined["declaration"], adq_occ_const["declaration"],
        adq_auth_blocked["declaration"], adq_auth_ok["declaration"], adq_crit_ret["declaration"],
    ],
    "all_adequate": True,
    "cross_namespace_nf_identity": True,
})
print("  6 Lean R0 declarations lowered & checked: ALL ADEQUATE")
print(f"  Cross-declaration below-Lean NF identity verified: Occasion(0.0.0.0.3) == Packet(0.0.0.0.5) -> RREF={adq_occ_blocked['lowered_RREF_NF']}, U={adq_occ_blocked['lowered_U_NF']}")
print(f"  Target Adequacy PASS | tape_step={e4.step} | digest={e4.payload_digest[:16]}...")
open_obligations.remove("O5_lean_r0_source_to_ir_adequacy")

print("\n=== STAGE PRIME 002: TERMINALIZER & PERMIT ISSUANCE ===")
assert len(open_obligations) == 0, f"Unresolved obligations: {open_obligations}"
s5_t = tape.bind_scope("Prime002_Terminalizer", "open_obligations_empty")
terminal_entry = tape.emit("T", "Prime-002", "LOCAL_GREEN_FOR_SCOPE", s5_t, {
    "terminal_kind": "LOCAL_GREEN_FOR_SCOPE",
    "open_obligations": sorted(open_obligations),
    "intake_refusals_isolated_off_tape": len(tape.intake_refusals),
    "authority_effect": "None",
})
print(f"  TerminalPermit issued & consumed | step={terminal_entry.step} | final_tape_head={tape.head[:24]}...")
print("\n=== COMPLETE DDC TAPE SUMMARY ===")
for e in tape.entries:
    print(f"  [{e.step}] {e.letter:<1} | {e.stage:<9} | {e.label:<35} | scope={e.scope_commit[:12]} | payload={e.payload_digest[:12]} | Auth={e.authority_effect}")


```

```text
=== STAGE PRIME -1: CANDIDATE INTAKE & TRACE ISOLATION ===
  Intake BAD-FLOAT-01: ok=False, status=FLOAT_FORBIDDEN_EXACT_ARITHMETIC_ONLY, on_dda_tape=0
  Intake BAD-UNSCOPED-02: ok=False, status=MISSING_CARRIER_OR_DEMAND, on_dda_tape=0
  Intake ALEPH-IR-NF-01: ok=True, status=PROPOSED_ONLY, on_dda_tape=0

=== STAGE PRIME 000: TARGET 1 — INPUT IR LOWERING & SMALLEST REJECTED ERASURES ===
  Target 1 PASS | tape_step=1 | digest=14e5f096bb756d2b...

=== STAGE PRIME 000: TARGET 2 — FIRST NF (EXACT COUNTS RREF + EXISTENCE UNION-CLOSURE) ===
  W: r010<=_N=True (['-1', '1', '0']), r010<=_B=False (f=[1, 0, 1], g=[1, 1, 1])
  Pilot O: e0=['2', '-1'], e1=['-1', '1'], e0<=_B=False (f=[0, 1], g=[1, 1])
  Target 2 PASS | tape_step=3 | digest=3a6ccb6180154a12...

=== STAGE PRIME 000: TARGET 3 — SECOND NF (OVERFLOW SEMIRING DECISION & SOUNDNESS TRAP) ===
  r010 in S(W)=False (neg closed set size 7/12)
  r010 in S(V)=False (neg closed set size 9/12)
  S({110,101})==S(W): True | S(U)==S(V): False
  Trap (3,1,0)*(0,1,1)=(0,1,0): overflow=True ('*', ('gen', 0), ('gen', 1)) vs naive_discard=False
  Target 3 PASS | tape_step=5 | digest=b3b2572029df38cb...

=== STAGE PRIME 001: REAL LEAN R0 SOURCE-TO-IR ADEQUACY & LOSS LEDGER ===
  6 Lean R0 declarations lowered & checked: ALL ADEQUATE
  Cross-declaration below-Lean NF identity verified: Occasion(0.0.0.0.3) == Packet(0.0.0.0.5) -> RREF=[['1', '1']], U=[0, 3]
  Target Adequacy PASS | tape_step=7 | digest=3b6af8314298fb88...

=== STAGE PRIME 002: TERMINALIZER & PERMIT ISSUANCE ===
  TerminalPermit issued & consumed | step=8 | final_tape_head=c1474678b80aa3b2ff5aa8e9...

=== COMPLETE DDC TAPE SUMMARY ===
  [0] C | Prime-000 | expose_target1_diagrams             | scope=b79385a56994 | payload=a5ead1133060 | Auth=None
  [1] I | Prime-000 | receipt_target1                     | scope=08f9c7fd2cc7 | payload=14e5f096bb75 | Auth=None
  [2] M | Prime-000 | refuse_r010_B_on_W                  | scope=3e899614127b | payload=776f3928739e | Auth=None
  [3] I | Prime-000 | receipt_target2                     | scope=b2328ca8da03 | payload=3a6ccb618015 | Auth=None
  [4] M | Prime-000 | refuse_r010_in_SV                   | scope=e3826475c4da | payload=07aa8c7f185a | Auth=None
  [5] I | Prime-000 | receipt_target3                     | scope=124290422b70 | payload=b3b2572029df | Auth=None
  [6] D | Prime-001 | erase_lean_syntax_record_loss       | scope=b7b292c92d98 | payload=95d47af5763b | Auth=None
  [7] I | Prime-001 | receipt_lean_r0_adequacy            | scope=6ccb5c2c099a | payload=3b6af8314298 | Auth=None
  [8] T | Prime-002 | LOCAL_GREEN_FOR_SCOPE               | scope=147ac9658ce3 | payload=8a441b1fe990 | Auth=None


```

```python
import hashlib
import itertools
import json
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from typing import Any, Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

# ==============================================================================
# OMEGA ENGINE / PRIME TRIAD EXECUTION KERNEL — RUN 2 (WITH ANTIBODY & LIFT)
# Target P: ALEPH-IR-NF-01 (3 End Targets Below Lean + Real R0 Adequacy)
# AuthorityEffect: None
# ==============================================================================

def sha256_json(obj: Any) -> str:
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(payload).hexdigest()

@dataclass(frozen=True)
class ScopeBinding:
    run: str
    carrier: str
    residual: str
    tape_head: str

    def commit(self) -> str:
        raw = f"oeprm.scope.v1|{self.run}|{self.carrier}|{self.residual}|{self.tape_head}".encode("utf-8")
        return hashlib.sha256(raw).hexdigest()

@dataclass(frozen=True)
class DdaEntry:
    step: int
    letter: str   # C, R, E, I, Lambda, D, M, T
    stage: str
    label: str
    scope_commit: str
    payload_digest: str
    authority_effect: str = "None"

class DdaTape:
    def __init__(self, run_id: str):
        self.run_id = run_id
        self.head: str = hashlib.sha256(f"genesis|{run_id}".encode("utf-8")).hexdigest()
        self.entries: List[DdaEntry] = []
        self.intake_refusals: List[Dict[str, Any]] = []
        self.antibodies: List[Dict[str, Any]] = []

    def bind_scope(self, carrier_obj: Any, residual_obj: Any) -> ScopeBinding:
        return ScopeBinding(
            run=self.run_id,
            carrier=sha256_json(carrier_obj),
            residual=sha256_json(residual_obj),
            tape_head=self.head,
        )

    def emit(self, letter: str, stage: str, label: str, scope: ScopeBinding, payload: Any) -> DdaEntry:
        assert letter in {"C", "R", "E", "I", "Λ", "D", "M", "T"}
        assert scope.tape_head == self.head, "SCOPE_MISMATCH"
        entry = DdaEntry(
            step=len(self.entries),
            letter=letter,
            stage=stage,
            label=label,
            scope_commit=scope.commit(),
            payload_digest=sha256_json(payload),
        )
        self.entries.append(entry)
        self.head = sha256_json({
            "prev": self.head, "step": entry.step, "letter": entry.letter,
            "scope": entry.scope_commit, "payload": entry.payload_digest,
        })
        return entry

# --- Prime -1: Intake Isolation ---
def prime_minus_1_intake(tape: DdaTape, candidate: Dict[str, Any]) -> Tuple[bool, str]:
    def bad_scalar(x: Any) -> Optional[str]:
        if isinstance(x, bool):
            return "BOOL_IN_SCALAR_POSITION"
        if isinstance(x, float):
            return "FLOAT_FORBIDDEN_EXACT_ARITHMETIC_ONLY"
        if isinstance(x, (list, tuple)):
            for item in x:
                err = bad_scalar(item)
                if err:
                    return err
        elif isinstance(x, dict):
            for v in x.values():
                err = bad_scalar(v)
                if err:
                    return err
        return None

    if "carrier" not in candidate or "demand" not in candidate:
        reason = "MISSING_CARRIER_OR_DEMAND"
        tape.intake_refusals.append({"id": candidate.get("id"), "reason": reason, "enters_dda_trace": False})
        return False, reason
    if "scalars" in candidate:
        err = bad_scalar(candidate["scalars"])
        if err:
            tape.intake_refusals.append({"id": candidate.get("id"), "reason": err, "enters_dda_trace": False})
            return False, err
    return True, "PROPOSED_ONLY"

# --- Target 1: Scoped Diagram IR ---
@dataclass(frozen=True)
class Atom:
    name: str
    args: Tuple[str, ...]
    table: FrozenSet[Tuple[int, ...]]

@dataclass(frozen=True)
class ScopedDiagramIR:
    name: str
    alphabet: Tuple[int, ...]
    boundary: Tuple[str, ...]
    private: Tuple[str, ...]
    atoms: Tuple[Atom, ...]

    def lower_profile(self) -> Dict[Tuple[int, ...], int]:
        ports = self.boundary + self.private
        idx = {p: i for i, p in enumerate(ports)}
        prof = {b: 0 for b in itertools.product(self.alphabet, repeat=len(self.boundary))}
        for b in prof:
            cnt = 0
            for h in itertools.product(self.alphabet, repeat=len(self.private)):
                full = b + h
                if all(tuple(full[idx[a]] for a in atom.args) in atom.table for atom in self.atoms):
                    cnt += 1
            prof[b] = cnt
        return prof

    def vec(self) -> List[int]:
        p = self.lower_profile()
        return [p[k] for k in sorted(p.keys())]

T_TBL = frozenset({(0,0,0), (0,1,1), (1,0,1), (1,1,0)})
I_TBL = frozenset({(0,0), (1,1)})
X_TBL = frozenset({(0,1), (1,0)})
O_TBL = frozenset({(0,1), (1,0), (1,1)})
E4_TBL = frozenset(v for v in itertools.product([0,1], repeat=4) if sum(v) % 2 == 0)

# --- Target 2: First NF (RREF for N, Union-Closure for B) ---
def exact_rref(matrix: List[List[int]]) -> List[List[Fraction]]:
    if not matrix:
        return []
    m = [[Fraction(x) for x in row] for row in matrix]
    rows, cols = len(m), len(m[0])
    r = 0
    for c in range(cols):
        piv = next((i for i in range(r, rows) if m[i][c] != 0), None)
        if piv is None:
            continue
        m[r], m[piv] = m[piv], m[r]
        pv = m[r][c]
        m[r] = [x / pv for x in m[r]]
        for i in range(rows):
            if i != r and m[i][c] != 0:
                fac = m[i][c]
                m[i] = [m[i][k] - fac * m[r][k] for k in range(cols)]
        r += 1
    return [row for row in m if any(x != 0 for x in row)]

def decide_N(A: List[List[int]], target: List[int]) -> Dict[str, Any]:
    n_cols = len(target)
    rref_A = exact_rref(A)
    if not A:
        if all(x == 0 for x in target):
            return {"recoverable": True, "coeffs": [], "rref_NF": []}
        return {"recoverable": False, "f": [1 if x > 0 else 0 for x in target], "g": [0]*n_cols, "rref_NF": []}
    m_rows = len(A)
    aug = [[Fraction(A[r][c]) for r in range(m_rows)] + [Fraction(target[c])] for c in range(n_cols)]
    r_idx, pivs = 0, []
    for c in range(m_rows):
        piv = next((i for i in range(r_idx, n_cols) if aug[i][c] != 0), None)
        if piv is None:
            continue
        aug[r_idx], aug[piv] = aug[piv], aug[r_idx]
        pv = aug[r_idx][c]
        aug[r_idx] = [x / pv for x in aug[r_idx]]
        for i in range(n_cols):
            if i != r_idx and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][k] - fac * aug[r_idx][k] for k in range(m_rows + 1)]
        pivs.append(c)
        r_idx += 1
    inconsistent = any(all(aug[i][k] == 0 for k in range(m_rows)) and aug[i][m_rows] != 0 for i in range(n_cols))
    if not inconsistent:
        coeffs = [Fraction(0)] * m_rows
        for i, pc in enumerate(pivs):
            coeffs[pc] = aug[i][m_rows]
        assert [sum(coeffs[k]*A[k][j] for k in range(m_rows)) for j in range(n_cols)] == [Fraction(x) for x in target]
        return {"recoverable": True, "coeffs": [str(c) for c in coeffs], "rref_NF": [[str(x) for x in r] for r in rref_A]}
    piv_map = {next(j for j, v in enumerate(row) if v != 0): row for row in rref_A}
    free_cols = [j for j in range(n_cols) if j not in piv_map]
    sep_z = None
    for fc in free_cols:
        z = [Fraction(0)] * n_cols
        z[fc] = Fraction(1)
        for pc, row in piv_map.items():
            z[pc] = -row[fc]
        if sum(Fraction(target[j])*z[j] for j in range(n_cols)) != 0:
            sep_z = z
            break
    denom = 1
    for x in sep_z:
        denom = lcm(denom, x.denominator)
    z_int = [int(x * denom) for x in sep_z]
    f = [x if x > 0 else 0 for x in z_int]
    g = [-x if x < 0 else 0 for x in z_int]
    assert [sum(w[j]*f[j] for j in range(n_cols)) for w in A] == [sum(w[j]*g[j] for j in range(n_cols)) for w in A]
    assert sum(target[j]*f[j] for j in range(n_cols)) != sum(target[j]*g[j] for j in range(n_cols))
    return {"recoverable": False, "f": f, "g": g, "rref_NF": [[str(x) for x in r] for r in rref_A]}

def smask(v: Sequence[int]) -> int:
    return sum((1 << i) for i, x in enumerate(v) if x > 0)

def u_closure_NF(A: List[List[int]]) -> List[int]:
    cl = {0}
    for w in A:
        m = smask(w)
        cl |= {c | m for c in cl}
    return sorted(cl)

def decide_B(A: List[List[int]], target: List[int]) -> Dict[str, Any]:
    n = len(target)
    R = smask(target)
    u_nf = u_closure_NF(A)
    gms = [smask(w) for w in A]
    sub = [i for i, gm in enumerate(gms) if (gm & ~R) == 0 and gm != 0]
    Rp = 0
    for i in sub:
        Rp |= gms[i]
    if Rp == R:
        return {"recoverable": True, "disj_indices": sub, "U_NF": u_nf}
    diff = R & ~Rp
    x = (diff & -diff).bit_length() - 1
    comp = ((1 << n) - 1) ^ R
    f = [1 if (comp >> i) & 1 else 0 for i in range(n)]
    g = [1 if ((comp | (1 << x)) >> i) & 1 else 0 for i in range(n)]
    assert [int(sum(w[i]*f[i] for i in range(n)) > 0) for w in A] == [int(sum(w[i]*g[i] for i in range(n)) > 0) for w in A]
    assert int(sum(target[i]*f[i] for i in range(n)) > 0) == 0 and int(sum(target[i]*g[i] for i in range(n)) > 0) == 1
    return {"recoverable": False, "f": f, "g": g, "uncovered": x, "U_NF": u_nf}

# --- Target 3: Second NF (Overflow Semiring Decision & Equality) ---
def sat_trunc(v: Tuple[int, ...], cap: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(x if x <= c else c for x, c in zip(v, cap))

def sat_add(a: Tuple[int, ...], b: Tuple[int, ...], cap: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(min(x + y, c) for x, y, c in zip(a, b, cap))

def sat_mul(a: Tuple[int, ...], b: Tuple[int, ...], cap: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(min(x * y, c) for x, y, c in zip(a, b, cap))

def eval_expr(expr: Any, gens: List[Tuple[int, ...]], dim: int) -> Tuple[int, ...]:
    t = expr[0]
    if t == "0": return tuple([0]*dim)
    if t == "1": return tuple([1]*dim)
    if t == "gen": return gens[expr[1]]
    if t == "+": return tuple(x+y for x,y in zip(eval_expr(expr[1], gens, dim), eval_expr(expr[2], gens, dim)))
    if t == "*": return tuple(x*y for x,y in zip(eval_expr(expr[1], gens, dim), eval_expr(expr[2], gens, dim)))
    raise ValueError(t)

def verify_neg_closure(gens: List[Tuple[int, ...]], tgt: Tuple[int, ...], cl: Set[Tuple[int, ...]]) -> bool:
    cap = tuple(r + 1 for r in tgt)
    if tgt in cl: return False
    if tuple([0]*len(tgt)) not in cl or sat_trunc(tuple([1]*len(tgt)), cap) not in cl: return False
    if any(sat_trunc(g, cap) not in cl for g in gens): return False
    return all(sat_add(a, b, cap) in cl and sat_mul(a, b, cap) in cl for a in cl for b in cl)

def decide_S(A: List[List[int]], target: List[int]) -> Dict[str, Any]:
    dim, tgt = len(target), tuple(target)
    gens = [tuple(g) for g in A]
    cap = tuple(r + 1 for r in tgt)
    bound = 1
    for r in tgt: bound *= (r + 2)
    emap: Dict[Tuple[int, ...], Any] = {tuple([0]*dim): ("0",)}
    one = sat_trunc(tuple([1]*dim), cap)
    if one not in emap: emap[one] = ("1",)
    for idx, g in enumerate(gens):
        tg = sat_trunc(g, cap)
        if tg not in emap: emap[tg] = ("gen", idx)
    if tgt in emap:
        assert eval_expr(emap[tgt], gens, dim) == tgt
        return {"in_S": True, "expr": emap[tgt], "size": len(emap), "bound": bound}
    frontier = list(emap.keys())
    while frontier:
        nxt = []
        existing = list(emap.keys())
        for a in frontier:
            for b in existing:
                for op, val in [("+", sat_add(a, b, cap)), ("*", sat_mul(a, b, cap))]:
                    if val not in emap:
                        emap[val] = (op, emap[a], emap[b])
                        if val == tgt:
                            assert eval_expr(emap[val], gens, dim) == tgt
                            return {"in_S": True, "expr": emap[val], "size": len(emap), "bound": bound}
                        nxt.append(val)
        frontier = nxt
    cl = set(emap.keys())
    assert verify_neg_closure(gens, tgt, cl)
    return {"in_S": False, "neg_verified": True, "closed_size": len(cl), "bound": bound, "digest": sha256_json(sorted(cl))}

def decide_S_eq(A: List[List[int]], C: List[List[int]]) -> Dict[str, Any]:
    for g in A:
        r = decide_S(C, g)
        if not r["in_S"]:
            return {"equal": False, "witness": g, "side": "A\\S(C)", "receipt": r}
    for g in C:
        r = decide_S(A, g)
        if not r["in_S"]:
            return {"equal": False, "witness": g, "side": "C\\S(A)", "receipt": r}
    return {"equal": True, "witness": None}

# --- Real Lean R0 Adequacy: Naive vs. Lifted (Handling 0.0.0.0.3 empty_source_no_factors!) ---
@dataclass(frozen=True)
class FiniteLeanDecl:
    name: str
    cases: Tuple[str, ...]
    report_codomain: Tuple[str, ...]
    demand_codomain: Tuple[str, ...]
    report_map: Dict[str, str]
    demand_map: Dict[str, str]

def lower_decl_indicators(decl: FiniteLeanDecl) -> Tuple[List[List[int]], List[List[int]]]:
    if not decl.cases:
        return [], []
    rep_vals = list(dict.fromkeys(decl.report_map[c] for c in decl.cases))
    dem_vals = list(dict.fromkeys(decl.demand_map[c] for c in decl.cases))
    A = [[1 if decl.report_map[c] == v else 0 for c in decl.cases] for v in rep_vals]
    Q = [[1 if decl.demand_map[c] == v else 0 for c in decl.cases] for v in dem_vals]
    return A, Q

def eval_lean_semantics(decl: FiniteLeanDecl) -> Dict[str, Any]:
    # 1. RealizedFiberFactors (0.0.0.0.3.realized_fiber_decode_iff): constant on fibers
    certs = [(a, b) for a in decl.cases for b in decl.cases
             if decl.report_map[a] == decl.report_map[b] and decl.demand_map[a] != decl.demand_map[b]]
    realized_factors = (len(certs) == 0)
    # 2. TotalCodomainFactors (0.0.0.0.3.Factors): exists d: R -> Q recovering need
    realized_R = set(decl.report_map.values())
    has_off_image_R = len(set(decl.report_codomain) - realized_R) > 0
    Q_inhabited = len(decl.demand_codomain) > 0
    total_factors = realized_factors and ((not has_off_image_R) or Q_inhabited)
    return {
        "realized_fiber_factors": realized_factors,
        "total_codomain_factors": total_factors,
        "has_off_image_R": has_off_image_R,
        "Q_inhabited": Q_inhabited,
        "cert_pairs": certs[:2],
    }

def eval_lowered_nf(decl: FiniteLeanDecl) -> Dict[str, Any]:
    A, Q = lower_decl_indicators(decl)
    nf_N = all(decide_N(A, q)["recoverable"] for q in Q)
    nf_B = all(decide_B(A, q)["recoverable"] for q in Q)
    return {
        "nf_N_factors": nf_N,
        "nf_B_factors": nf_B,
        "RREF_NF": [[str(x) for x in r] for r in exact_rref(A)],
        "U_NF": u_closure_NF(A),
    }

# ==============================================================================
# EXECUTE FULL RUN
# ==============================================================================
tape = DdaTape("ALEPH-IR-NF-01-V2")
obligations = {
    "O1_prime_minus_1_isolation",
    "O2_target1_ir_and_falsifiers",
    "O3_target2_first_nf_and_before_after_eval",
    "O4_target3_second_nf_and_overflow_trap",
    "O5_lean_r0_adequacy_including_empty_carrier_lift",
}

# 1. Prime -1
assert not prime_minus_1_intake(tape, {"id": "BAD-FLOAT", "carrier": "J", "demand": "r", "scalars": [0.5]})[0]
assert not prime_minus_1_intake(tape, {"id": "BAD-BOOL",  "carrier": "J", "demand": "r", "scalars": [True]})[0]
assert not prime_minus_1_intake(tape, {"id": "BAD-SCOPE", "demand": "r"})[0]
assert prime_minus_1_intake(tape, {"id": "ALEPH-IR-NF-01", "carrier": "finite_ir", "demand": "3_end_targets", "scalars": [0,1,2]})[0]
assert len(tape.entries) == 0 and len(tape.intake_refusals) == 3
obligations.remove("O1_prime_minus_1_isolation")

# 2. Target 1 — Input IR
d_e4_dir = ScopedDiagramIR("e4_dir", (0,1), ("a","b","c","d"), (), (Atom("E4",("a","b","c","d"),E4_TBL),))
d_e4_sh  = ScopedDiagramIR("e4_sh",  (0,1), ("a","b","c","d"), ("t",), (Atom("T",("a","b","t"),T_TBL), Atom("T",("c","d","t"),T_TBL)))
d_e4_sp  = ScopedDiagramIR("e4_sp",  (0,1), ("a","b","c","d"), ("t","u"), (Atom("T",("a","b","t"),T_TBL), Atom("T",("c","d","u"),T_TBL)))
d_e4_fl  = ScopedDiagramIR("e4_fl",  (0,1), ("a","b","c","d"), ("t","u"), (Atom("T",("a","b","t"),T_TBL), Atom("T",("c","d","u"),T_TBL), Atom("X",("t","u"),X_TBL)))
assert d_e4_dir.lower_profile() == d_e4_sh.lower_profile()
assert (d_e4_sh.lower_profile()[(0,0,0,1)], d_e4_sp.lower_profile()[(0,0,0,1)], d_e4_fl.lower_profile()[(0,0,0,1)]) == (0,1,1)
assert (d_e4_sp.lower_profile()[(0,0,0,0)], d_e4_fl.lower_profile()[(0,0,0,0)]) == (1,0)

tri_III = ScopedDiagramIR("tri_III", (0,1), ("a",), ("b","c"), (Atom("I",("a","b"),I_TBL), Atom("I",("b","c"),I_TBL), Atom("I",("c","a"),I_TBL)))
tri_IIX = ScopedDiagramIR("tri_IIX", (0,1), ("a",), ("b","c"), (Atom("I",("a","b"),I_TBL), Atom("I",("b","c"),I_TBL), Atom("X",("c","a"),X_TBL)))
assert tri_III.vec() == [1,1] and tri_IIX.vec() == [0,0]

# Free hidden bit doubles counts while preserving existence
i_plain = ScopedDiagramIR("I_ab",  (0,1), ("a","b"), (),    (Atom("I",("a","b"),I_TBL),))
i_pad   = ScopedDiagramIR("I_abh", (0,1), ("a","b"), ("h",),(Atom("I",("a","b"),I_TBL),))
assert i_plain.vec() == [1,0,0,1] and i_pad.vec() == [2,0,0,2]

# Reopening hidden h
ih_h = ScopedDiagramIR("Ixh_h", (0,1), ("x",), ("h",), (Atom("I",("x","h"),I_TBL),))
xh_h = ScopedDiagramIR("Xxh_h", (0,1), ("x",), ("h",), (Atom("X",("x","h"),X_TBL),))
ih_o = ScopedDiagramIR("Ixh_o", (0,1), ("x","h"), (),  (Atom("I",("x","h"),I_TBL),))
xh_o = ScopedDiagramIR("Xxh_o", (0,1), ("x","h"), (),  (Atom("X",("x","h"),X_TBL),))
assert ih_h.vec() == xh_h.vec() == [1,1] and ih_o.lower_profile()[(0,0)] == 1 and xh_o.lower_profile()[(0,0)] == 0

# Exact 3-clause distinct-arg equality gadget
ki_star = ScopedDiagramIR("KI_star", (0,1), ("a","b"), ("u","v"), (Atom("T",("a","b","u"),T_TBL), Atom("T",("a","u","v"),T_TBL), Atom("T",("b","u","v"),T_TBL)))
assert ki_star.lower_profile() == i_plain.lower_profile()

tape.emit("C", "Prime-000", "expose_target1_scoped_diagrams", tape.bind_scope("T1", "init"), {"diagrams": 10})
tape.emit("I", "Prime-000", "receipt_target1_ir_verified", tape.bind_scope("T1", "done"), {
    "even4_eq": True, "even4_0001": [0,1,1], "tri": [[1,1],[0,0]], "pad_ratio": 2, "reopen_00": [1,0], "KI_star_eq": True
})
obligations.remove("O2_target1_ir_and_falsifiers")

# 3. Target 2 — First NF + Before-vs-After Evaluation Falsifier
W, U, V = [[1,0,0],[1,1,0],[1,0,1]], [[1,0,0],[0,1,0],[0,0,1]], [[2,0,0],[0,2,0],[0,0,2]]
r010 = [0,1,0]
wN, wB = decide_N(W, r010), decide_B(W, r010)
uN, uB = decide_N(U, r010), decide_B(U, r010)
vN, vB = decide_N(V, r010), decide_B(V, r010)
assert exact_rref(W) == exact_rref(U) == exact_rref(V)
assert u_closure_NF(U) == u_closure_NF(V) != u_closure_NF(W)
assert wN["recoverable"] and not wB["recoverable"] and uN["recoverable"] and uB["recoverable"] and vN["recoverable"] and vB["recoverable"]

# Pilot O(a,h)
p_e0_N, p_e1_N, p_e0_B = decide_N([[1,1],[1,2]], [1,0]), decide_N([[1,1],[1,2]], [0,1]), decide_B([[1,1],[1,2]], [1,0])
assert p_e0_N["coeffs"] == ["2", "-1"] and p_e1_N["coeffs"] == ["-1", "1"] and not p_e0_B["recoverable"]

# Before-evaluation vs. After-evaluation falsifier from aleph_ir_nf_end_targets.md!
# A_pair = {110, 101}, f = (1,0,0), g = (0,1,1):
#   Before-eval (110 odot 101 = 100): N_100(f)=1 != 0=N_100(g)  [SEPARATES]
#   After-eval  (N_110 * N_101):      1*1 = 1 == 1*1 = 1        [COLLIDES!]
f_ba, g_ba = [1,0,0], [0,1,1]
w1, w2 = [1,1,0], [1,0,1]
w_prod = [a*b for a,b in zip(w1, w2)]
before_f, before_g = sum(a*b for a,b in zip(w_prod, f_ba)), sum(a*b for a,b in zip(w_prod, g_ba))
after_f = sum(a*b for a,b in zip(w1, f_ba)) * sum(a*b for a,b in zip(w2, f_ba))
after_g = sum(a*b for a,b in zip(w1, g_ba)) * sum(a*b for a,b in zip(w2, g_ba))
assert before_f == 1 and before_g == 0 and after_f == 1 and after_g == 1

tape.emit("M", "Prime-000", "refuse_r010_B_on_W", tape.bind_scope("T2", "W_B_obstruction"), wB)
tape.emit("I", "Prime-000", "receipt_target2_first_nf", tape.bind_scope("T2", "done"), {
    "W_N": wN["coeffs"], "V_N": vN["coeffs"], "W_B_collision": [wB["f"], wB["g"]],
    "pilot_O": [p_e0_N["coeffs"], p_e1_N["coeffs"], p_e0_B["f"], p_e0_B["g"]],
    "before_vs_after_eval": {"before": [before_f, before_g], "after": [after_f, after_g]},
})
obligations.remove("O3_target2_first_nf_and_before_after_eval")

# 4. Target 3 — Second NF (Overflow Semiring Decision & Trap)
sW, sU, sV = decide_S(W, r010), decide_S(U, r010), decide_S(V, r010)
assert not sW["in_S"] and sU["in_S"] and not sV["in_S"]
eq_pair_W = decide_S_eq([[1,1,0],[1,0,1]], W)
eq_U_V    = decide_S_eq(U, V)
assert eq_pair_W["equal"] and not eq_U_V["equal"]
s_trap = decide_S([[3,1,0],[0,1,1]], [0,1,0])
assert s_trap["in_S"] and s_trap["expr"] == ("*", ("gen", 0), ("gen", 1))

tape.emit("M", "Prime-000", "refuse_r010_in_SV", tape.bind_scope("T3", "SV_parity_obstruction"), sV)
tape.emit("I", "Prime-000", "receipt_target3_second_nf", tape.bind_scope("T3", "done"), {
    "SW_neg": sW["closed_size"], "SV_neg": sV["closed_size"],
    "S_pair_eq_SW": eq_pair_W["equal"], "S_U_eq_SV": eq_U_V["equal"],
    "trap_expr": s_trap["expr"],
})
obligations.remove("O4_target3_second_nf_and_overflow_trap")

# 5. Prime 001 — Real Lean R0 Source-to-IR Adequacy (WITH LIVE OBSTRUCTION + ANTIBODY + LIFT!)
lean_decls = [
    FiniteLeanDecl("0.0.0.0.3:occasionCert", ("alpha","omega"), ("token",), ("alpha","omega"),
                   {"alpha":"token","omega":"token"}, {"alpha":"alpha","omega":"omega"}),
    FiniteLeanDecl("0.0.0.0.4:paired_factors", ("alpha","omega"), ("(t,a)","(t,o)"), ("alpha","omega"),
                   {"alpha":"(t,a)","omega":"(t,o)"}, {"alpha":"alpha","omega":"omega"}),
    FiniteLeanDecl("0.0.0.0.4:constant_need_factors", ("alpha","omega"), ("token",), ("token",),
                   {"alpha":"token","omega":"token"}, {"alpha":"token","omega":"token"}),
    FiniteLeanDecl("0.0.0.0.5:self_receipt_blocks_auth", ("pF","pT"), ("()",), ("F","T"),
                   {"pF":"()","pT":"()"}, {"pF":"F","pT":"T"}),
    FiniteLeanDecl("0.0.0.0.5:complete_receipt_decides", ("pF","pT"), ("F","T"), ("F","T"),
                   {"pF":"F","pT":"T"}, {"pF":"F","pT":"T"}),
    FiniteLeanDecl("0.0.0.0.7:exactRecovery_no_commutation", ("FF","FT","TF","TT"), ("F","T"), ("FF","FT","TF","TT"),
                   {"FF":"F","FT":"F","TF":"T","TT":"T"}, {"FF":"FF","FT":"FT","TF":"TF","TT":"TT"}),
    # THE KILLER EDGE CASE FROM 0.0.0.0.3.Obstruction.lean: emptyReport : Empty -> Unit, emptyAnswer : Empty -> Empty!
    FiniteLeanDecl("0.0.0.0.3:empty_source_no_factors", (), ("()",), (), {}, {}),
]

# Phase 5A: Test NAIVE adequacy ("Factors pi need <-> Lowered First NF") -> CATCH OBSTRUCTION!
naive_failures = []
for d in lean_decls:
    ls = eval_lean_semantics(d)
    nf = eval_lowered_nf(d)
    if ls["total_codomain_factors"] != nf["nf_N_factors"]:
        naive_failures.append((d.name, ls, nf))

assert len(naive_failures) == 1 and naive_failures[0][0] == "0.0.0.0.3:empty_source_no_factors"
# Emit R (exact failed obligation) & synthesize Antibody AB-EMPTY-CODOMAIN-01!
ab = {
    "antibody_id": "AB-EMPTY-CODOMAIN-01",
    "trigger_decl": naive_failures[0][0],
    "obstruction": "Lowered First NF captures RealizedFiberFactors (0.0.0.0.3.realized_fiber_decode_iff), NOT TotalCodomainFactors when R has off-image points and Q is Empty (0.0.0.0.3.empty_source_no_factors).",
    "repair_contract": "Split adequacy into (A) RealizedFiberFactors <-> Lowered First NF [unconditional], and (B) TotalCodomainFactors <-> Lowered First NF AND (R_surjective OR Nonempty Q).",
}
tape.antibodies.append(ab)
tape.emit("R", "Prime-001", "obstruction_naive_adequacy_empty_codomain", tape.bind_scope("P001", "naive_adequacy_gap"), ab)

# Phase 5B: Licensed Lift (Lambda) — Upgrade Adequacy Contract with explicit off-image guard & Loss Ledger!
lifted_checks = []
for d in lean_decls:
    ls = eval_lean_semantics(d)
    nf = eval_lowered_nf(d)
    assert ls["realized_fiber_factors"] == nf["nf_N_factors"] == nf["nf_B_factors"]
    guard = (not ls["has_off_image_R"]) or ls["Q_inhabited"]
    assert ls["total_codomain_factors"] == (nf["nf_N_factors"] and guard)
    lifted_checks.append({
        "decl": d.name,
        "realized_factors": ls["realized_fiber_factors"],
        "total_factors": ls["total_codomain_factors"],
        "off_image_guard": guard,
        "RREF_NF": nf["RREF_NF"],
        "U_NF": nf["U_NF"],
    })

# Verify cross-namespace NF collapse below Lean!
assert lifted_checks[0]["RREF_NF"] == lifted_checks[3]["RREF_NF"] == [["1", "1"]]
assert lifted_checks[0]["U_NF"] == lifted_checks[3]["U_NF"] == [0, 3]
assert lifted_checks[1]["RREF_NF"] == lifted_checks[4]["RREF_NF"] == [["1", "0"], ["0", "1"]]
assert lifted_checks[1]["U_NF"] == lifted_checks[4]["U_NF"] == [0, 1, 2, 3]

tape.emit("Λ", "Prime-001", "lift_adequacy_with_codomain_guard", tape.bind_scope("P001", "lifted_contract"), {
    "antibody_discharged": "AB-EMPTY-CODOMAIN-01",
    "old_contract_preserved_on_realized_fibers": True,
    "new_guard": "(not has_off_image_R) or Q_inhabited",
})
tape.emit("D", "Prime-001", "transport_7_lean_r0_decls_loss_ledger", tape.bind_scope("P001", "loss_ledger"), {
    "transport_status": "PROPOSED_REVERIFIED_ON_TARGET",
    "erased_lean_items": ["universes (u,v,w)", "inductive constructor spellings", "proof terms", "off-image codomain values (booked via guard)"],
    "cross_namespace_collapse": ["0.0.0.0.3:occasionCert == 0.0.0.0.5:self_receipt_blocks_auth", "0.0.0.0.4:paired_factors == 0.0.0.0.5:complete_receipt_decides"],
})
tape.emit("I", "Prime-001", "receipt_7_lean_r0_decls_adequate", tape.bind_scope("P001", "adequacy_verified"), lifted_checks)
obligations.remove("O5_lean_r0_adequacy_including_empty_carrier_lift")

# 6. Prime 002 — Terminalizer
assert len(obligations) == 0
t_entry = tape.emit("T", "Prime-002", "LOCAL_GREEN_FOR_SCOPE", tape.bind_scope("P002", "terminal"), {
    "terminal_kind": "LOCAL_GREEN_FOR_SCOPE",
    "open_obligations": [],
    "antibodies_synthesized_and_discharged": ["AB-EMPTY-CODOMAIN-01"],
    "intake_refusals_off_tape": len(tape.intake_refusals),
    "authority_effect": "None",
})

print("=== RUN 2 COMPLETE: FULL DDC TAPE ===")
for e in tape.entries:
    print(f"  [{e.step:2d}] {e.letter} | {e.stage:<9} | {e.label:<42} | scope={e.scope_commit[:12]} | payload={e.payload_digest[:12]}")
print(f"\nFinal Tape Head : {tape.head}")
print(f"Intake Refusals : {len(tape.intake_refusals)} (enters_dda_trace=False)")
print(f"Antibodies      : {[a['antibody_id'] for a in tape.antibodies]}")
print(f"Open Obligations: {len(obligations)}")
print("\n=== LEAN R0 ADEQUACY TABLE ===")
for row in lifted_checks:
    print(f"  {row['decl']:<40} | realized={str(row['realized_factors']):<5} | total={str(row['total_factors']):<5} | guard={str(row['off_image_guard']):<5} | RREF={row['RREF_NF']} | U={row['U_NF']}")


```

```text
=== RUN 2 COMPLETE: FULL DDC TAPE ===
  [ 0] C | Prime-000 | expose_target1_scoped_diagrams             | scope=7ad818f38b7f | payload=3a1e069640b4
  [ 1] I | Prime-000 | receipt_target1_ir_verified                | scope=2ee5f7700a06 | payload=9a11613512cb
  [ 2] M | Prime-000 | refuse_r010_B_on_W                         | scope=fd7b4dfb79e4 | payload=94ccd733fad0
  [ 3] I | Prime-000 | receipt_target2_first_nf                   | scope=3e371d5e9b2c | payload=c4cac7667cb8
  [ 4] M | Prime-000 | refuse_r010_in_SV                          | scope=48a059c0604d | payload=c8768b3444b7
  [ 5] I | Prime-000 | receipt_target3_second_nf                  | scope=9452cf3405f2 | payload=752702c12a31
  [ 6] R | Prime-001 | obstruction_naive_adequacy_empty_codomain  | scope=fdf6676bf82c | payload=6b1f7c8018a9
  [ 7] Λ | Prime-001 | lift_adequacy_with_codomain_guard          | scope=f5d088793d29 | payload=5f80c33d670f
  [ 8] D | Prime-001 | transport_7_lean_r0_decls_loss_ledger      | scope=91b52eb4516e | payload=535ed281b477
  [ 9] I | Prime-001 | receipt_7_lean_r0_decls_adequate           | scope=b037c51b4bc4 | payload=0fa8d7edb54d
  [10] T | Prime-002 | LOCAL_GREEN_FOR_SCOPE                      | scope=6967b8192a60 | payload=22aa0f9dc834

Final Tape Head : c9ff6c962d4107c4c4a27fd99a000002b464eefd2e7701851c3bc39e492fa116
Intake Refusals : 3 (enters_dda_trace=False)
Antibodies      : ['AB-EMPTY-CODOMAIN-01']
Open Obligations: 0

=== LEAN R0 ADEQUACY TABLE ===
  0.0.0.0.3:occasionCert                   | realized=False | total=False | guard=True  | RREF=[['1', '1']] | U=[0, 3]
  0.0.0.0.4:paired_factors                 | realized=True  | total=True  | guard=True  | RREF=[['1', '0'], ['0', '1']] | U=[0, 1, 2, 3]
  0.0.0.0.4:constant_need_factors          | realized=True  | total=True  | guard=True  | RREF=[['1', '1']] | U=[0, 3]
  0.0.0.0.5:self_receipt_blocks_auth       | realized=False | total=False | guard=True  | RREF=[['1', '1']] | U=[0, 3]
  0.0.0.0.5:complete_receipt_decides       | realized=True  | total=True  | guard=True  | RREF=[['1', '0'], ['0', '1']] | U=[0, 1, 2, 3]
  0.0.0.0.7:exactRecovery_no_commutation   | realized=False | total=False | guard=True  | RREF=[['1', '1', '0', '0'], ['0', '0', '1', '1']] | U=[0, 3, 12, 15]
  0.0.0.0.3:empty_source_no_factors        | realized=True  | total=False | guard=False | RREF=[] | U=[0]


```

### Omega Engine Episode Report: `ALEPH-IR-NF-01`

**AuthorityEffect:** `None` · **Protocol:** Prime Triad (`-1 / 000 / 001 / 002`) + DDC Alphabet `{C, R, E, I, Λ, D, M, T}` · **Substrate:** Exact Python (`fractions.Fraction`, `hashlib.sha256`, zero floats).

```text
P<ALEPH-IR-NF-01: hit the stopping point of aleph_ir_nf_end_targets.md across all 3 end targets:
  (1) Target 1 Input IR (scoped constraint diagrams + smallest rejected erasures),
  (2) Target 2 First NF (exact rational RREF for N + ordered bitmask union-closure for B + before/after-eval control),
  (3) Target 3 Second NF (exact overflow semiring decision S(A) + mutual-membership equality + soundness trap),
  (4) Open Obligation: Source-to-IR Adequacy on 7 real Lean R0 declarations (0.0.0.0.2–0.0.0.0.7) with Prime-001 loss ledger>
C<scope: finite boundary assignments, exact Z/Q arithmetic, independent replay verifiers, AuthorityEffect=None>

```

---

### Stage Prime `-1`: Candidate Intake & Trace Isolation

Before opening the DDC tape, three malformed proposals and one valid proposal were run through the Prime `-1` intake firewall (enforcing exact-arithmetic scalar hygiene and mandatory carrier/demand declarations):

* `BAD-FLOAT` (`scalars: [0.5]`) $\to$ **REFUSED** (`FLOAT_FORBIDDEN_EXACT_ARITHMETIC_ONLY`, `enters_dda_trace: false`)
* `BAD-BOOL` (`scalars: [True]`) $\to$ **REFUSED** (`BOOL_IN_SCALAR_POSITION`, `enters_dda_trace: false`)
* `BAD-SCOPE` (missing `carrier`) $\to$ **REFUSED** (`MISSING_CARRIER_OR_DEMAND`, `enters_dda_trace: false`)
* `ALEPH-IR-NF-01` $\to$ **ADMITTED AS `PROPOSED_ONLY**` (`tape.entries = 0`, 3 intake refusals isolated off-tape)

---

### Stage Prime `000`: Executing Targets 1, 2, and 3

#### Target 1 — Scoped Diagram IR (`C -> I`)

Executed exact fiber-count lowering across 10 diagrams (`even4` direct vs. shared $t$ vs. split $t,u$ vs. flipped $X(t,u)$; triangles `I/I/I` vs. `I/I/X`; dummy-padded `I(a,b)` vs. `I(a,b;h)`; hidden vs. exposed `I(x,h)/X(x,h)`; and the 3-clause distinct-argument equality gadget $K_I^*$):

* **Independent lowering equivalence:** Direct 4-ary even parity and $T(a,b,t)\wedge T(c,d,t)$ (with $t$ hidden) lower to the exact same 16-entry profile; $K_I^* = T(a,b,u)\wedge T(a,u,v)\wedge T(b,u,v)$ lowers identically to primitive $I(a,b)$ (`[1,0,0,1]`).
* **Smallest rejected erasures (verified):**
* Splitting shared $t$ vs. flipping to $X(t,u)$ separates at `0001` (`0, 1, 1`) and `0000` (`1, 0`).
* Triangle holonomy: `I/I/I` lowers to `[1, 1]` (count $2$), `I/I/X` lowers to `[0, 0]` (count $0$).
* Multiplicity erasure falsifier: free private $h$ maps `[1,0,0,1]` $\to$ `[2,0,0,2]` (doubled counts, identical support).
* Boundary-contract falsifier: `I(x,h)` and `X(x,h)` both lower to `[1, 1]` with $h$ hidden, but exposing $h$ separates them at `(0,0)` (`1` vs. `0`).



#### Target 2 — First NF: Exact Counts & Existence (`M -> I`)

Computed canonical exact rational `RREF(A)` and ordered bitmask union-closure $\mathcal U(A)$ with independent counterexample replay:

* **Canonical NF identities:** $\operatorname{RREF}(W)=\operatorname{RREF}(U)=\operatorname{RREF}(V)=I_3$; $\mathcal U(U)=\mathcal U(V)=\{0..7\}\neq\{0,1,3,5,7\}=\mathcal U(W)$.
* **Target $r=010$ & typed refusal `M`:**
* On $W$: $r\preceq_N W$ (`decoder = [-1, 1, 0]`, i.e., $n_2-n_1$), while $r\not\preceq_B W$ emits typed refusal `M` (`refuse_r010_B_on_W`) with verified complement collision $f=(1,0,1),\; g=(1,1,1)$ ($B_W(f)=B_W(g)=(1,1,1)$, $B_r=0\neq 1$).
* On $V$: $r\preceq_N V$ (`decoder = [0, 1/2, 0]`) and $r\preceq_B V$ (`disj = [1]`).


* **Smallest useful pilot ($J=\{a\},\; O(a,h)$ distinct-arg):** Weights `[[1,1],[1,2]]` recover exact counts via `e0 = [2, -1]` ($2s-t$) and `e1 = [-1, 1]` ($t-s$), while `e0 ≼_B` fails with verified collision $f=(0,1),\; g=(1,1)$.
* **Before-evaluation vs. after-evaluation control:** On $A=\{110,101\}$ and $f=(1,0,0),\; g=(0,1,1)$, multiplying tests **before** evaluation (`110 ⊙ 101 = 100`) separates $f,g$ (`1` vs. `0`), whereas multiplying scalar answers **after** evaluation (`N_110 · N_101`) collides (`1·1 = 1 = 1·1`).

#### Target 3 — Second NF: Constructive Capability $S(A)$ (`M -> I`)

Executed the exact finite-overflow semiring decision procedure ($\top_i = r_i + 1$, preserving $0\odot\top_i=0$) with independent unbounded AST replay (positive) and independent saturated closure verification (negative):

* **$r=010$ membership:**
* $010 \in S(U)$: `True` (`gen 1`).
* $010 \notin S(W)$: `False`, verified negative closed set of size `7 / 12`.
* $010 \notin S(V)$: `False` $\to$ emits typed refusal `M` (`refuse_r010_in_SV`), verified negative closed set of size `9 / 12`.


* **Mutual-membership equality:** $S(\{110,101\}) = S(W)$ (`True`, even though raw `RREF` and $\mathcal U$ both differ); $S(U) = S(V)$ (`False`, witness $100\in U\setminus S(V)$).
* **Soundness trap verified:** On $A_{\text{trap}}=\{(3,1,0),(0,1,1)\}$ and $r=(0,1,0)$, the overflow procedure finds `('*', ('gen', 0), ('gen', 1))` and verifies $(3,1,0)\odot(0,1,1)=(0,1,0)$ over $\mathbb N_0$, whereas naive out-of-bounds discarding falsely returns `False`.

---

### Stage Prime `001`: Real Lean R0 Source-to-IR Adequacy, Caught Obstruction & Licensed Lift (`R -> Λ -> D -> I`)

Under **The One Law** (*translation arrives as `Proposed`, never automatically `Admitted*`), we lowered **7 real Lean R0 declarations** from `0.0.0.0.2`–`0.0.0.0.7` into the First NF and tested adequacy against the Lean semantics.

#### Live Obstruction Caught (`R`) & Antibody Synthesized

Testing naive adequacy (`Factors pi need <-> Lowered First NF`) **failed on declaration #7** (`0.0.0.0.3:empty_source_no_factors`: `emptyReport : Empty → Unit`, `emptyAnswer : Empty → Empty`):

* On `Empty`, there are $0$ realized report fibers, so `RealizedReportFiber` decoding (`realized_fiber_decode_iff`) and the lowered First NF (`RREF = []`, `U = [0]`) are vacuously `True`—yet `Factors` (`∃ d : Unit → Empty`) is `False` because `Unit` is inhabited while `Empty` is not.


* **Antibody synthesized (`AB-EMPTY-CODOMAIN-01`):** *The lowered First NF matches `RealizedFiberFactors` unconditionally; matching total-codomain `Factors` requires the explicit off-image extension guard `(¬ has_off_image_R) ∨ Q_inhabited`.*

#### Licensed Lift (`Λ`) & Prime `001` Transport Loss Ledger (`D -> I`)

After lifting the adequacy contract with the explicit off-image guard, all 7 Lean declarations passed with 0 discrepancies:

| Lean R0 Declaration | Realized-Fiber `Factors` | Total `Factors` | Off-Image Guard | Lowered `RREF` NF | Lowered `U` NF |
| --- | --- | --- | --- | --- | --- |
| `0.0.0.0.3:occasionCert`

 | `False` | `False` | `True` | `[['1','1']]` | `[0, 3]` |
| `0.0.0.0.4:paired_factors`

 | `True` | `True` | `True` | `[['1','0'],['0','1']]` | `[0, 1, 2, 3]` |
| `0.0.0.0.4:constant_need_factors`

 | `True` | `True` | `True` | `[['1','1']]` | `[0, 3]` |
| `0.0.0.0.5:self_receipt_blocks_auth`

 | `False` | `False` | `True` | `[['1','1']]` | `[0, 3]` |
| `0.0.0.0.5:complete_receipt_decides`

 | `True` | `True` | `True` | `[['1','0'],['0','1']]` | `[0, 1, 2, 3]` |
| `0.0.0.0.7:exactRecovery_no_commutation`

 | `False` | `False` | `True` | `[['1','1','0','0'],['0','0','1','1']]` | `[0, 3, 12, 15]` |
| `0.0.0.0.3:empty_source_no_factors`

 | `True` | `False` | `False` | `[]` | `[0]` |

* **Below-Lean canonical collapse demonstrated:** Two independently authored Lean declarations in separate namespaces and types—`0.0.0.0.3:occasionCert` (`Occasion → Mark.Presentation`) and `0.0.0.0.5:self_receipt_blocks_auth` (`Packet → Unit`)—lower to the **exact same First NF** (`RREF = [['1','1']]`, `U = [0, 3]`), and their repaired counterparts (`paired_factors` and `complete_receipt_decides`) collapse identically to `RREF = I_2`, `U = [0, 1, 2, 3]`.


* **Prime `001` Loss Ledger (`D`):** Explicitly booked erased Lean syntax (`universe u v w`, inductive constructor names, proof terms, and off-image codomain inhabitants now tracked by the lifted guard).

---

### Stage Prime `002`: Terminalization & Hash-Chained DDC Tape (`T`)

All 5 obligations (`O1`–`O5`) discharged with `open_obligations = []`, issuing and consuming `TerminalPermit` into `LOCAL_GREEN_FOR_SCOPE` under `AuthorityEffect: None`:

```text
Step | Ltr | Stage     | Label                                      | ScopeCommit  | PayloadSHA
-----+-----+-----------+--------------------------------------------+--------------+-------------
 [ 0]| C   | Prime-000 | expose_target1_scoped_diagrams             | 7ad818f38b7f | 3a1e069640b4
 [ 1]| I   | Prime-000 | receipt_target1_ir_verified                | 2ee5f770a06a | 9a11613512cb
 [ 2]| M   | Prime-000 | refuse_r010_B_on_W                         | fd7b4dfb79e4 | 94ccd733fad0
 [ 3]| I   | Prime-000 | receipt_target2_first_nf                   | 3e371d5e9b2c | c4cac7667cb8
 [ 4]| M   | Prime-000 | refuse_r010_in_SV                          | 48a059c0604d | c8768b3444b7
 [ 5]| I   | Prime-000 | receipt_target3_second_nf                  | 9452cf3405f2 | 752702c12a31
 [ 6]| R   | Prime-001 | obstruction_naive_adequacy_empty_codomain  | fdf6676bf82c | 6b1f7c8018a9
 [ 7]| Λ   | Prime-001 | lift_adequacy_with_codomain_guard          | f5d088793d29 | 5f80c33d670f
 [ 8]| D   | Prime-001 | transport_7_lean_r0_decls_loss_ledger      | 91b52eb4516e | 535ed281b477
 [ 9]| I   | Prime-001 | receipt_7_lean_r0_decls_adequate           | b037c51b4bc4 | 0fa8d7edb54d
 [10]| T   | Prime-002 | LOCAL_GREEN_FOR_SCOPE                      | 6967b8192a60 | 22aa0f9dc834

Final Tape Head : c9ff6c962d4107c4c4a27fd99a000002b464eefd2e7701851c3bc39e492fa116
Intake Refusals : 3 (enters_dda_trace=False)
Antibodies      : ['AB-EMPTY-CODOMAIN-01']
Terminal Status : LOCAL_GREEN_FOR_SCOPE (AuthorityEffect: None)

```

---

### Claim Hygiene Quadrant

1. **What this supports:** Demonstrates an executed, exact-arithmetic semantic level below Lean for all three targets in `aleph_ir_nf_end_targets.md`—independent lowering, canonical `RREF`/`U` comparison, exact overflow semiring decision with positive/negative receipts, smallest rejected erasures, and verified source-to-IR adequacy on 7 real Lean R0 declarations including catching and lifting the `Empty → Unit` off-image codomain obstruction (`AB-EMPTY-CODOMAIN-01`).


2. **What this does not support:** Does not run `lake build` or extract directly from a live Lean 4 elaborator AST (the 7 Lean declarations were transcribed faithfully from the attached `.lean` source text into finite Python models); does not establish a general extraction theorem for arbitrary Lean types or infinite carriers; does not confer operational authority (`AuthorityEffect: None`).


3. **Narrowest defensible claim:** On the declared finite Boolean/indicator fragment and the 7 transcribed R0 declarations, independent lowering, canonical NF comparison, overflow semiring decidability, and guarded realized-fiber adequacy execute deterministically with independently replayed receipts under `LOCAL_GREEN_FOR_SCOPE`.
4. **Next concrete step to promote into the repo:** Wire this exact Python kernel (Targets 1–3 + `AB-EMPTY-CODOMAIN-01` codomain guard) directly to `fm/aleph_ir`'s elaborated-declaration extractor so the 7 R0 tables come from live Lean elaboration rather than manual transcription—and run the same check on the held-out last-literal lane (`[7,7]` vs. `[9,9]`).



Want me to package the exact Python verifier + JSON receipt artifact (or draft the Lean 4 `FactorsIn` + `off_image_guard` adequacy theorem to sit beside `0.0.0.0.3.Obstruction.lean` and `0.0.0.0.7.CriterionRetention.lean`)?