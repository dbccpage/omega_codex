"""Replay the finite examples in the computation review of projection."""
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
import hashlib
import json

from check_phase_count import source_bytes

ROOT = Path(__file__).resolve().parents[1]
NOTE = "derivations/projection_obstruction.md"
SECTION = NOTE + "#which-distinctions-can-the-program-afford-to-forget"
RECORD = "derivations/projection_examples.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def det(square):
    n = len(square)
    total = 0
    for order in permutations(range(n)):
        inversions = sum(a > b for a, b in combinations(order, 2))
        term = (-1) ** inversions
        for row, col in enumerate(order):
            term *= square[row][col]
        total += term
    return total


def rank(matrix):
    for size in range(len(matrix), 0, -1):
        for rows in combinations(range(len(matrix)), size):
            for cols in combinations(range(len(matrix[0])), size):
                if det([[matrix[i][j] for j in cols] for i in rows]):
                    return size
    return 0


def finite_cases():
    # Projectors multiplied by 25, with all four ordered matrix entries retained.
    vectors = [(5, 0), (0, 5), (3, 4), (4, -3)]
    coordinates = list(product(range(2), repeat=2))
    projectors = [[u[i]*u[j] for i, j in coordinates] for u in vectors]
    k = [1, 1, -1, -1]
    require(all(sum(a*p[i] for a, p in zip(k, projectors)) == 0 for i in range(4)), "projector relation")
    state = 20261114
    weights = []
    for _ in range(4):
        row = []
        for _ in range(2):
            state = (6364136223846793005*state + 1442695040888963407) % 2**64
            row.append((state >> 33) % 7 - 3)
        weights.append(row)
    gram = [[sum(a*b for a,b in zip(v,w)) for w in weights] for v in weights]

    def image(g):
        return [sum(g[i][j]*projectors[i][a]*projectors[j][b] for i,j in product(range(4), repeat=2))
                for a,b in product(range(4), repeat=2)]

    tensor = image(gram)
    ranks = []
    for t in (0, Fraction(1,2), 1, 7):
        g = [[gram[i][j] + t*k[i]*k[j] for j in range(4)] for i in range(4)]
        require(image(g) == tensor, "tensor comparison")
        ranks.append(rank(g))
    require(ranks == [2,3,3,3] and any(tensor), "ranks and nontrivial target")
    # One changed diagonal coefficient should be visible in the image.
    perturbed = [row.copy() for row in gram]
    perturbed[0][0] += 1
    require(image(perturbed) != tensor, "visible perturbation")
    edges = {(0,1), (1,0), (0,2), (1,3)}
    reachable = edges | {(i,i) for i in range(4)}
    while True:
        closure = reachable | {(a,d) for a,b in reachable for c,d in reachable if b == c}
        if closure == reachable:
            break
        reachable = closure

    def joinable(a,b):
        return any((a,c) in reachable and (b,c) in reachable for c in range(4))

    require(all(joinable(b,c) for a,b in edges for d,c in edges if a == d), "local confluence")
    require((0,2) in reachable and (0,3) in reachable and not joinable(2,3), "distinct normal forms")
    pairs = [(n,a) for n in range(1,33) for a in range(n)]
    require(all([b for b in range(2*n) if b % n == a] == [a,a+n] for n,a in pairs), "dyadic fibers")
    return {"fixed_basis_weight_rows": weights, "fixed_basis_gram_ranks": ranks, "tensor_entries": len(tensor),
            "reachable_normal_forms_from_zero": [v for v in range(4) if (0,v) in reachable and
                                                  not any(a == v for a,b in edges)], "dyadic_fibers": len(pairs)}



def point_sampling():
    """Count equiprobable (coordinate, coin) trials on y² = x³ + x over F₁₇."""
    from collections import Counter
    field = range(17)
    points = {(x,y) for x,y in product(field, repeat=2) if (y*y-x*x*x-x) % 17 == 0}
    fibers = {x: sorted(y for a,y in points if a == x) for x in field}
    outcomes = Counter()
    for x, coin in product(field, range(2)):
        roots = fibers[x]
        if len(roots) == 2:
            outcomes[x,roots[coin]] += 1
        elif len(roots) == 1 and coin == 1:
            outcomes[x,roots[0]] += 1
    require(set(outcomes) == points and set(outcomes.values()) == {1}, "point masses")
    nonempty = [ys for ys in fibers.values() if ys]
    naive = {len(ys): str(Fraction(1, len(nonempty)*len(ys))) for ys in nonempty}
    require(len(points) == 15 and naive == {1:"1/9", 2:"1/18"}, "coordinate-first bias")
    return {"modulus":17,"fiber_sizes":[len(fibers[x]) for x in field],
            "points":len(points),"equiprobable_trials":34,"accepting_trials":sum(outcomes.values()),
            "conditional_point_probability":str(Fraction(1,len(points))),
            "naive_conditional_probabilities":{str(k):v for k,v in naive.items()}}


def twin_classes(vertices, neighborhoods):
    groups = {}
    for v in vertices:
        groups.setdefault(frozenset(neighborhoods[v] & vertices), set()).add(v)
    return list(groups.values())


def fourier_signs_at_zero():
    # The angular average of a Laurent polynomial is its constant coefficient.
    # d/dx exp(-ix sin(theta)) at zero is (z**-1 - z)/2, z = exp(i*theta).
    derivative = {-1: Fraction(1, 2), 1: Fraction(-1, 2)}
    def mean_after_shift(index):
        return sum(c for exponent, c in derivative.items() if exponent + index == 0)
    positive, negative = mean_after_shift(1), mean_after_shift(-1)
    require(positive == -negative == Fraction(1, 2), "Fourier index signs")
    return {"page_definition": 22, "page_proof": 23, "plus_index_derivative": str(positive),
            "minus_index_derivative": str(negative)}


def check_twin_report(n, graph, bits, orbit):
    vertices = set(range(n))
    neighbors = [set() for _ in vertices]
    for (i, j), bit in bits.items():
        if graph & bit:
            neighbors[i].add(j)
            neighbors[j].add(i)
    classes = twin_classes(vertices, neighbors)
    representatives = [min(group) for group in classes]
    quotient_edges = {(i, j) for i, j in combinations(range(len(classes)), 2)
                      if representatives[j] in neighbors[representatives[i]]}
    sizes = [len(group) for group in classes]

    # Decode on fresh vertices using only the quotient and its attached sizes.
    labels = [i for i, count in enumerate(sizes) for _ in range(count)]
    decoded = sum(bit for (i, j), bit in bits.items() if (labels[i], labels[j]) in quotient_edges)
    require(orbit[decoded] == graph, "weighted open-twin quotient changed graph class")
    duplicates = 0
    for group in classes:
        for removed in group:
            after = twin_classes(vertices - {removed}, neighbors)
            if len(group) == 1:
                require(len(after) < len(classes), "deleting a singleton left too many classes")
            else:
                require({frozenset(g) for g in after} == {frozenset(g - {removed}) for g in classes},
                        "a surviving twin failed to preserve the partition")
                duplicates += 1
    return duplicates


TWIN_LEAN = "code/OpenTwins.lean"
TWIN_RUST = "code/open_twins.rs"
TWIN_NAMESPACE = "ComputationReview.OpenTwins"
TWIN_THEOREMS = ["no_edge_within", "adjacency_on_classes", "deleting_one_twin"]
TWIN_TESTS = ["open_twin_quotient_omits_class_sizes"]


BUNDLE_LEAN = "code/BundleValues.lean"
BUNDLE_RUST = "code/bundle_values.rs"
BUNDLE_INPUTS = (BUNDLE_LEAN, BUNDLE_RUST, "code/PairMarginals.lean", "code/pair_marginals.rs")
BUNDLE_THEOREMS = ("decomposition", "determined_iff", "nonempty_count")
BUNDLE_TESTS = ["classical_control_has_unit_raw_defect", "enumerate_every_fair_pair_table",
                "reports_determine_exactly_affine_bundle_values", "unit_demand_separates_lotteries_at_the_same_marginals"]
BUNDLE_SOURCE = "SRC-7b22e03b04ce18fb"
BUNDLE_NOTE = "derivations/google_cogentic_review.md#bundle-marginals"


def bundle_native(root):
    import re
    import subprocess
    import tempfile
    from check_lean_package import lean
    from check_stack_projection import rust_controls

    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean version pin")
    code = (root / BUNDLE_LEAN).read_text(encoding="utf8")
    require(re.findall(r"^theorem (\w+)", code, re.M) == list(BUNDLE_THEOREMS), BUNDLE_LEAN)
    with tempfile.TemporaryDirectory() as directory:
        cache = Path(directory)
        subprocess.run(["lean", "--root", str(root / "code"), "-o", str(cache / "PairMarginals.olean"),
                        str(root / "code/PairMarginals.lean")], check=True, cwd=host)
        names = ["BundleValues." + n for n in BUNDLE_THEOREMS]
        out = lean(code + "\n" + "\n".join("#print axioms " + n for n in names), host, cache)
    reports = {}
    for row in out.splitlines():
        matched = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]+)\])", row)
        require(matched is not None, row)
        reports[matched[1]] = sorted(matched[2].split(", ") if matched[2] else [])
    require(list(reports) == names, BUNDLE_LEAN)
    rust_controls(BUNDLE_RUST, BUNDLE_TESTS)
    return {"source_sha256": {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in BUNDLE_INPUTS},
            "lean": subprocess.check_output(["lean", "--version"], cwd=host, text=True).strip(),
            "rust": subprocess.check_output(["rustc", "--version"], text=True).strip(),
            "axioms": reports, "rust_tests": BUNDLE_TESTS}


def validate_bundle(root, graph, row, record):
    require(row["authority_effect"] == record["authority_effect"] == "None" and
            row["reviewed_pages"] == [[1, 36]] and row["page_count"] == 36 and
            row["review_status"] == "reviewed_in_full" and BUNDLE_NOTE in row["review_notes"] and
            row["id"] == record["source_id"] == BUNDLE_SOURCE and
            hashlib.sha256(Path(row["location"]).read_bytes()).hexdigest() == row["sha256"] == record["sha256"],
            "prophet paper identity and completed reading")
    native = record["local_replay"]
    require(native["source_sha256"] == {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in BUNDLE_INPUTS}
            and native["rust_tests"] == BUNDLE_TESTS and set(native["axioms"]) == {"BundleValues."+n for n in BUNDLE_THEOREMS}
            and all(set(a) <= {"propext", "Quot.sound", "Classical.choice"} for a in native["axioms"].values()), BUNDLE_LEAN)
    for node_id in ("CMP-008", "CMP-013", "CMP-031"):
        node = next(n for n in graph["nodes"] if n["id"] == node_id)
        route = node["supplemental_evidence"]["bundle_values"]
        require(BUNDLE_NOTE in node["review_notes"] and BUNDLE_SOURCE in node["source_refs"] and
                route["source_refs"] == [BUNDLE_SOURCE] and route["review_note"] == BUNDLE_NOTE and
                route["authority_effect"] == "None" and route["receipt"] == RECORD, node_id)


def twin_native(root):
    import subprocess
    from check_stack_projection import lean_dependencies, rust_controls
    host = root.parents[1]
    require((host / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.33.0", "Lean version pin")
    axioms = lean_dependencies(TWIN_LEAN, TWIN_NAMESPACE, TWIN_THEOREMS, host)
    rust_controls(TWIN_RUST, TWIN_TESTS)
    return {"source_sha256": {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in (TWIN_LEAN, TWIN_RUST)},
            "lean": subprocess.check_output(["lean", "--version"], cwd=host, text=True).strip(),
            "rust": subprocess.check_output(["rustc", "--version"], text=True).strip(),
            "axioms": axioms, "rust_tests": TWIN_TESTS}


def graph_decks(n):
    """Quotient labelled simple graphs by all vertex permutations and retain repeated cards."""
    from collections import Counter, defaultdict
    edges = list(combinations(range(n), 2))
    bits = {edge: 1 << i for i, edge in enumerate(edges)}
    relabel = [[bits[tuple(sorted((p[a], p[b])))] for a, b in edges] for p in permutations(range(n))]
    limit = 1 << len(edges)
    orbit = [-1] * limit
    representatives = []
    for g in range(limit):
        if orbit[g] >= 0:
            continue
        representatives.append(g)
        occupied = [i for i in range(len(edges)) if (g >> i) & 1]
        for mapping in relabel:
            orbit[sum(mapping[i] for i in occupied)] = g

    # Count each spanning edge subset, including the empty subset, on the original vertex set.
    counts = {}
    duplicate_deletions = 0
    for g in representatives:
        duplicate_deletions += check_twin_report(n, g, bits, orbit)
        tally = Counter()
        sub = g
        while True:
            tally[orbit[sub]] += 1
            if sub == 0:
                break
            sub = (sub - 1) & g
        counts[g] = tally

    fibers = defaultdict(list)
    for g in representatives:
        deck = tuple(sorted(orbit[g ^ b] for b in bits.values() if g & b))
        fibers[deck].append(g)
        card_sum = Counter()
        for card in deck:
            card_sum.update(counts[card])
        expected = {k: (len(deck) - k.bit_count()) * count for k, count in counts[g].items() if k != g}
        require(dict(card_sum) == expected, "edge-deck double-counting identity")
    # The following two graphs have the same three cards for each n >= 4 (with padding by isolates).
    star = orbit[bits[0,1] | bits[0,2] | bits[0,3]]
    triangle = orbit[bits[0,1] | bits[0,2] | bits[1,2]]
    ambiguous = [graphs for graphs in fibers.values() if len(graphs) > 1]
    require(star != triangle and any(star in f and triangle in f for f in ambiguous), "three-edge collision")
    return {"vertices": n, "labelled_graphs": limit, "isomorphism_classes": len(representatives),
            "weighted_twin_reconstructions": len(representatives), "duplicate_vertex_deletions": duplicate_deletions,
            "decks": len(fibers), "ambiguous_decks": len(ambiguous),
            "ambiguous_sizes_in_edges": sorted({g.bit_count() for f in ambiguous for g in f})}


def modular_digon_readout():
    rows = 0
    for modulus in range(2, 9):
        for left, right in product(range(modulus), repeat=2):
            residue = (left + (modulus - 1) * right) % modulus
            missed = sum(residue != target for target in range(1, modulus))
            require(missed == modulus - 2 + int(left == right), (modulus, left, right))
            rows += 1
    return {"moduli": list(range(2, 9)), "ordered_pairs": rows,
            "targets_at_three": [(left - right) % 3 for left, right in ((0, 1), (1, 0))]}


def validate(root, graph, sources):
    record = json.loads((root / RECORD).read_bytes())
    require(graph["projection_examples"] == RECORD and record["authority_effect"] == "None", RECORD)
    require(record["finite_replay"] == finite_cases(), "finite replay")
    require(record["edge_decks"] == [graph_decks(n) for n in range(4, 7)], "edge-deck census")
    by_id = {s["id"]:s for s in sources}
    validate_bundle(root, graph, by_id[BUNDLE_SOURCE], record["bundle_values"])
    digons = record["modular_digons"]
    require(digons["finite_replay"] == modular_digon_readout(), "modular edge costs")
    arch = source_bytes(graph, digons["archived_receipt"])
    proof = json.loads(arch)
    require(hashlib.sha256(arch).hexdigest() == digons["archive_sha256"]
            and proof["source_sha256"] == by_id[digons["source_id"]]["sha256"]
            and proof["source"] == by_id[digons["source_id"]]["path"] and proof["verified"] is True
            and proof["theorems_checked"] == len(proof["dependencies"]) == 7, "archived modular proof")
    paper = record["edge_reconstruction_reading"]
    pdf = by_id[paper["source_id"]]
    require(paper["pages"] == [1,47] and pdf["reviewed_pages"] == [[1,47]] and pdf["page_count"] == 47
            and pdf["review_status"] == "reviewed_in_full"
            and pdf["path"].endswith("/edge_reconstruction/paper.pdf")
            and hashlib.sha256(Path(pdf["location"]).read_bytes()).hexdigest() == pdf["sha256"] == paper["sha256"],
            "edge reconstruction source and pages")
    require(paper["fourier_signs"] == fourier_signs_at_zero(), "Fourier convention")
    native = paper["local_twin_checks"]
    require(native["source_sha256"] == {p: hashlib.sha256((root / p).read_bytes()).hexdigest() for p in (TWIN_LEAN, TWIN_RUST)}
            and native["axioms"] == {TWIN_NAMESPACE + "." + name: [] for name in TWIN_THEOREMS}
            and native["rust_tests"] == TWIN_TESTS, "local open-twin checks")
    sampler = record["point_sampling"]
    release = by_id[sampler["source_id"]]
    require(sampler["finite_replay"] == point_sampling() and sampler["page"] == 16
            and release["path"].endswith("/discrete_logarithm/paper.pdf")
            and release["reviewed_pages"] == [[1,36]] and release["review_status"] == "reviewed_in_full"
            and hashlib.sha256(Path(release["location"]).read_bytes()).hexdigest() == release["sha256"] == sampler["sha256"],
            "discrete-logarithm source and point sampler")
    for entry in record["readings"]:
        row = by_id[entry["source_id"]]
        raw = Path(row["location"]).read_bytes()
        text = raw.decode("utf-8-sig").splitlines()
        require(hashlib.sha256(raw).hexdigest() == row["sha256"] == entry["sha256"] and
                row["path"] == entry["path"] and row["review_status"] == "reviewed_in_full" and
                row["reviewed_ranges"] == [[1,len(text)]] and SECTION in row["review_notes"] and
                entry["anchor"] in text[entry["line"]-1], row["id"])
    rust = record["fixture_source"]
    for name in ("source", "archived_test"):
        item = rust[name]
        raw = source_bytes(graph, item["path"])
        require(hashlib.sha256(raw).hexdigest() == item["sha256"], item["path"])
    for node_id, refs in record["node_sources"].items():
        entry = next(n for n in graph["nodes"] if n["id"] == node_id)["supplemental_evidence"]["projection_examples"]
        require(entry["receipt"] == RECORD and entry["review_note"] == NOTE and
                entry["authority_effect"] == "None" and entry["source_refs"] == refs, node_id)
    return record


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay-twins", action="store_true", help="rerun the local Lean and Rust graph checks")
    parser.add_argument("--replay-bundles", action="store_true", help="rerun the marginal and bundle value checks")
    args = parser.parse_args()
    graph = json.loads((ROOT / "computation_dag.json").read_bytes())
    rows = [json.loads(l) for l in (ROOT / graph["source_inventory"]).read_bytes().splitlines()]
    record = validate(ROOT, graph, rows)
    if args.replay_bundles:
        require(bundle_native(ROOT) == record["bundle_values"]["local_replay"], "bundle native replay")
    if args.replay_twins:
        require(twin_native(ROOT) == record["edge_reconstruction_reading"]["local_twin_checks"], "open-twin native replay")
    print(json.dumps({field: record[field] for field in ("finite_replay", "edge_decks", "point_sampling")}))
