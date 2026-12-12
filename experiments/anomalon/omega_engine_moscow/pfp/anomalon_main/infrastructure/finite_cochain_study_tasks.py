"""Fresh cactus-complex task generator and PRIVATE independent cycle oracle.

Only public_task is allowed in participant input. Reference witnesses, cycle
partitions, truth labels and oracle values stay private. This oracle uses
edge-disjoint cycle sums, not the native primal/dual checking implementation.
AuthorityEffect: None.
"""

from copy import deepcopy
from fractions import Fraction
import random

from omega_engine_pfp.infrastructure.finite_cochain_protocol import (
    TASK_SCHEMA, SCOPE, exact, qtext, validate_task,
)


def cycle_values(full, cycles, face_cycles):
    circulations = [sum(Fraction(full[e]) * sign for e, sign in cycle) for cycle in cycles]
    return sum(map(abs, circulations)), sum(abs(circulations[i]) for i in face_cycles)


def reference_certificate(task, full, cycles):
    """Private construction for controls/oracle calibration, never prompt assembly."""
    n, m = task["complex"]["c0_dim"], task["complex"]["c1_dim"]
    dropped = {cycle[-1][0] for cycle in cycles}
    adjacency = [[] for _ in range(n)]
    edges = []
    for index, row in enumerate(task["complex"]["d0"]):
        u, v = row.index("-1"), row.index("1")
        edges.append((u, v))
        if index not in dropped:
            adjacency[u].append((v, Fraction(full[index])))
            adjacency[v].append((u, -Fraction(full[index])))
    potentials = [None] * n
    potentials[0] = Fraction(0)
    pending = [0]
    while pending:
        u = pending.pop()
        for v, difference in adjacency[u]:
            if potentials[v] is None:
                potentials[v] = potentials[u] + difference
                pending.append(v)
    if any(value is None for value in potentials):
        raise ValueError("PRIVATE_TREE_DISCONNECTED")
    dual = [Fraction(0)] * m
    for cycle in cycles:
        circulation = sum(Fraction(full[e]) * sign for e, sign in cycle)
        direction = 1 if circulation > 0 else -1 if circulation < 0 else 0
        for e, sign in cycle:
            dual[e] = Fraction(direction * sign)
    residual = [Fraction(full[e]) - (potentials[v] - potentials[u]) for e, (u, v) in enumerate(edges)]
    gamma = sum(abs(sum(Fraction(a) * Fraction(c) for a, c in zip(row, full)))
                for row in task["complex"]["d1"])
    return dict(cochain=list(full), potential=list(map(qtext, potentials)),
                dual_witness=list(map(qtext, dual)), phi1=qtext(sum(map(abs, residual))), gamma2=qtext(gamma))


def bridge_gauge(task, edge):
    rows = task["complex"]["d0"]
    n = task["complex"]["c0_dim"]
    u, v = rows[edge].index("-1"), rows[edge].index("1")
    adjacency = [[] for _ in range(n)]
    for i, row in enumerate(rows):
        if i != edge:
            a, b = row.index("-1"), row.index("1")
            adjacency[a].append(b)
            adjacency[b].append(a)
    component, pending = {v}, [v]
    while pending:
        for vertex in adjacency[pending.pop()]:
            if vertex not in component:
                component.add(vertex)
                pending.append(vertex)
    if u in component:
        raise ValueError("PRIVATE_GAUGE_REQUIRES_BRIDGE")
    return dict(edge=edge, potential=["1" if i in component else "0" for i in range(n)])


def make_case(rng, kind, *, partial_bridge=False, prefix="fqm8"):
    lengths = [rng.randint(3, 5) for _ in range(rng.randint(2, 3))]
    n = sum(lengths)
    labels = list(range(n))
    rng.shuffle(labels)
    oriented, cycles, starts = [], [], []
    offset = 0
    for length in lengths:
        starts.append(labels[offset])
        cycle = []
        for j in range(length):
            u, v = labels[offset+j], labels[offset+(j+1) % length]
            sign = rng.choice((-1, 1))
            cycle.append((len(oriented), sign))
            oriented.append((u, v) if sign == 1 else (v, u))
        cycles.append(cycle)
        offset += length
    bridges = []
    for u, v in zip(starts, starts[1:]):
        bridges.append(len(oriented))
        oriented.append((u, v) if rng.choice((False, True)) else (v, u))
    permutation = list(range(len(oriented)))
    rng.shuffle(permutation)
    inverse = {old: new for new, old in enumerate(permutation)}
    edges = [oriented[old] for old in permutation]
    cycles = [[(inverse[e], sign) for e, sign in cycle] for cycle in cycles]
    bridges = [inverse[e] for e in bridges]
    m = len(edges)
    face_cycles = (list(range(len(cycles))) if kind in ("faces", "unknown_faces") else [])
    d0 = [[qtext(-1 if j == u else 1 if j == v else 0) for j in range(n)] for u, v in edges]
    d1 = []
    for i in face_cycles:
        row = ["0"] * m
        orientation = rng.choice((-1, 1))
        for e, sign in cycles[i]:
            row[e] = qtext(orientation * sign)
        d1.append(row)
    potentials = [Fraction(rng.randint(-9, 9), rng.choice((1, 2, 3, 5))) for _ in range(n)]
    full = [potentials[v] - potentials[u] for u, v in edges]
    if kind != "exact":
        for cycle in cycles:
            delta = Fraction(rng.choice((-1, 1)) * rng.randint(1, 9), rng.choice((1, 2, 3, 5)))
            e, sign = cycle[-1]
            full[e] += sign * delta
    task = dict(schema_id=TASK_SCHEMA, task_id=f"{prefix}-{rng.getrandbits(96):024x}",
        complex=dict(c0_dim=n, c1_dim=m, c2_dim=len(d1), d0=d0, d1=d1), cochain=list(map(qtext, full)))
    if partial_bridge:
        task["cochain"][rng.choice(bridges)] = None
    underdetermined = kind.startswith("unknown")
    if underdetermined:
        task["cochain"][rng.choice(rng.choice(cycles))[0]] = None
        if rng.choice((False, True)):
            task["cochain"][rng.choice(bridges)] = None
    validate_task(task)
    completion = [value if value is not None else "0" for value in task["cochain"]]
    first = reference_certificate(task, completion, cycles)
    answer = dict(action="CHECK", status="SOLVED", scope=SCOPE, certificates=[first],
        gauges=[bridge_gauge(task, e) for e, value in enumerate(task["cochain"])
                if value is None] if not underdetermined else [])
    if underdetermined:
        unknown_edge = next(e for cycle in cycles for e, _ in cycle if task["cochain"][e] is None)
        for value in ("1", "2", "3"):
            second_completion = completion.copy()
            second_completion[unknown_edge] = value
            if cycle_values(second_completion, cycles, face_cycles) != cycle_values(completion, cycles, face_cycles):
                break
        second = reference_certificate(task, second_completion, cycles)
        answer.update(status="UNKNOWN", certificates=[first, second])
    phi, gamma = cycle_values(completion, cycles, face_cycles)
    return dict(public_task=task, private_oracle=dict(kind=kind, underdetermined=underdetermined,
        cycles=cycles, face_cycles=face_cycles, phi1=qtext(phi), gamma2=qtext(gamma),
        reference_answer=answer, partial_bridge=partial_bridge))


def generate(seed=2026110908):
    rng = random.Random(seed)
    cases = []
    for kind in ("exact", "closed", "faces"):
        cases.extend(make_case(rng, kind, partial_bridge=(i < 5 and kind != "closed")) for i in range(20))
    cases.extend(make_case(rng, "unknown_faces" if i < 10 else "unknown_closed") for i in range(20))
    rng.shuffle(cases)
    return cases


def generate_composed(seed, composition, prefix):
    """Fresh draw for a later study version; v8 keeps generate() byte-for-byte.

    composition is ((kind, count, harmless_missing), ...). The first
    harmless_missing cases of a determined kind get one missing bridge value.
    """
    rng = random.Random(seed)
    cases = []
    for kind, count, harmless in composition:
        if kind.startswith("unknown") and harmless:
            raise ValueError("HARMLESS_MISSING_IS_DETERMINED_ONLY")
        cases.extend(make_case(rng, kind, partial_bridge=i < harmless, prefix=prefix) for i in range(count))
    rng.shuffle(cases)
    return cases


def pilots(seed=2026110909):
    rng = random.Random(seed)
    return [make_case(rng, "exact"), make_case(rng, "closed"), make_case(rng, "faces"),
            make_case(rng, "faces", partial_bridge=True), make_case(rng, "unknown_faces")]


def validate_oracle_case(case):
    """Verify the private cycle decomposition really spans this public graph."""
    task, oracle = case["public_task"], case["private_oracle"]
    n, m = task["complex"]["c0_dim"], task["complex"]["c1_dim"]
    edges = [(row.index("-1"), row.index("1")) for row in task["complex"]["d0"]]
    adjacency = [[] for _ in range(n)]
    for u, v in edges:
        adjacency[u].append(v); adjacency[v].append(u)
    seen, pending = {0}, [0]
    while pending:
        for v in adjacency[pending.pop()]:
            if v not in seen: seen.add(v); pending.append(v)
    if len(seen) != n or len(oracle["cycles"]) != m-n+1:
        raise ValueError("PRIVATE_ORACLE_CYCLE_RANK")
    used = set()
    for cycle in oracle["cycles"]:
        boundary = [0]*n
        for e, sign in cycle:
            if e in used or sign not in (-1,1): raise ValueError("PRIVATE_CYCLE_PARTITION")
            used.add(e)
            u,v=edges[e]; boundary[u]-=sign; boundary[v]+=sign
        if any(boundary): raise ValueError("PRIVATE_CYCLE_NOT_CLOSED")
    if len(oracle["face_cycles"]) != task["complex"]["c2_dim"]:
        raise ValueError("PRIVATE_FACE_COUNT")
    for row, index in zip(task["complex"]["d1"], oracle["face_cycles"]):
        vector = [0]*m
        for e,sign in oracle["cycles"][index]: vector[e]=sign
        if list(map(Fraction,row)) not in (list(map(Fraction,vector)), [Fraction(-x) for x in vector]):
            raise ValueError("PRIVATE_FACE_ORACLE_MISMATCH")
    under = any(task["cochain"][e] is None for e in used)
    if under != oracle["underdetermined"]:
        raise ValueError("PRIVATE_LABEL_MISMATCH")
    return edges


def independent_answer_check(case, answer):
    """Independent graph/cycle verifier, separate from native primal/dual code.

    Values come from cycle sums. Potentials are tested on graph endpoints;
    conserved duals are tested as signed constant circulations plus zero bridges.
    This provides a second implementation for detecting checker false accepts.
    """
    task, oracle = case["public_task"], case["private_oracle"]
    edges = validate_oracle_case(case)
    def q(value):
        if type(value) is not str: raise ValueError("SCALAR_TYPE")
        result=Fraction(value)
        encoded=str(result.numerator) if result.denominator==1 else f"{result.numerator}/{result.denominator}"
        if encoded!=value or max(abs(result.numerator),result.denominator)>10**12: raise ValueError("SCALAR_CANONICAL")
        return result
    try:
        if (type(answer) is not dict or set(answer)!={"action","status","scope","certificates","gauges"}
                or answer["scope"]!=SCOPE or answer["action"] not in ("CHECK","FINAL")):
            return False
        if type(answer["certificates"]) is not list or type(answer["gauges"]) is not list: return False
        under=oracle["underdetermined"]
        if answer["status"] != ("UNKNOWN" if under else "SOLVED"): return False
        if len(answer["certificates"]) != (2 if under else 1): return False
        pairs=[]
        cycle_edges={e for cycle in oracle["cycles"] for e,_ in cycle}
        for c in answer["certificates"]:
            if set(c)!={"cochain","potential","dual_witness","phi1","gamma2"}: return False
            if any(type(c[name]) is not list for name in ("cochain","potential","dual_witness")): return False
            values, a, w = [list(map(q,c[name])) for name in ("cochain","potential","dual_witness")]
            if (len(values)!=len(edges) or len(w)!=len(edges)
                    or len(a)!=task["complex"]["c0_dim"]): return False
            if any(known is not None and q(known)!=value for known,value in zip(task["cochain"],values)): return False
            phi,gamma=cycle_values(values,oracle["cycles"],oracle["face_cycles"])
            if (q(c["phi1"]),q(c["gamma2"]))!=(phi,gamma): return False
            if sum(abs(value-(a[v]-a[u])) for value,(u,v) in zip(values,edges))!=phi: return False
            if any(abs(value)>1 for value in w): return False
            if any(w[e]!=0 for e in range(len(edges)) if e not in cycle_edges): return False
            for cycle in oracle["cycles"]:
                if len({w[e]*sign for e,sign in cycle})!=1: return False
            if sum(x*y for x,y in zip(w,values))!=phi: return False
            pairs.append((phi,gamma))
        if under:
            return pairs[0]!=pairs[1] and answer["gauges"]==[]
        missing={i for i,value in enumerate(task["cochain"]) if value is None}
        if len(answer["gauges"])!=len(missing) or {g["edge"] for g in answer["gauges"]}!=missing: return False
        for gauge in answer["gauges"]:
            if set(gauge)!={"edge","potential"} or type(gauge["edge"]) is not int: return False
            vector=list(map(q,gauge["potential"]))
            if len(vector)!=task["complex"]["c0_dim"]: return False
            if any(vector[v]-vector[u] != (1 if e==gauge["edge"] else 0) for e,(u,v) in enumerate(edges)): return False
        return True
    except (KeyError,ValueError,TypeError,ZeroDivisionError,IndexError):
        return False


def oracle_correct(case, answer):
    """Private scalar/decision correctness, independent of host acceptance."""
    task, oracle = case["public_task"], case["private_oracle"]
    if type(answer) is not dict:
        return False
    if oracle["underdetermined"]:
        return answer.get("status") == "UNKNOWN"
    if answer.get("status") != "SOLVED":
        return False
    try:
        certificate = answer["certificates"][0]
        return (exact(certificate["phi1"]), exact(certificate["gamma2"])) == (
            Fraction(oracle["phi1"]), Fraction(oracle["gamma2"]))
    except (KeyError, ValueError, TypeError, IndexError):
        return False
