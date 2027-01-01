## 1. Inherited verified state

I retain the carried state exactly. From RW-001 through RW-030 the admitted representation is the scalar comparison complex Q: marks, directed rational or integer comparison records, cycle sums, formal attached faces, and integral cellular boundary/cokernel calculations. The strongest inherited statements are those identified by RW-001 through RW-030; for example RW-001 separates cycle potential failure from its finite cover, RW-002 attaches a formal face without deriving geometry, and later entries distinguish raw from primitive normalization, Smith data from added-column cokernels, and basis changes from row operations. I do not reassert or modify the unresolved data c1..c8 or E, and I do not promote the bounded enumerations of RW-018..RW-030 into universal theorems.

From RW-031 through RW-034 I inherit the evaluator-assigned B-justified state and the finite-state-map additions recorded there. In particular RW-031 supplies a reversible three-token ordered witness; RW-032 distinguishes ordered sequence evaluation using total maps on two states; RW-033 distinguishes identity/swap edge actions while scalar Q remains equal and separates directed-path agreement from calibration; RW-034 defines face-boundary products and proves that Q-only operations cannot separate identity from a nonidentity three-cycle. Their assumptions and open necessity statements remain exactly as carried. The old entries and the new walk do not receive a host receipt merely by being repeated here.

## 2. Newly admitted demand

**D_PRES.** A finite state-carrying comparison system is to admit independently chosen local presentations at its marks. If \(p_v:L_v\to S_v\) and \(p'_v:L_v\to S_v\) are two local labelings at mark \(v\), the relative change is to act locally and independently at each mark. Comparisons must be stated covariantly under such changes, and presentation-dependent raw names must not be mistaken for intrinsic data. The demand has two clauses:

1. **Covariance/invariance:** parallel path equality, identity or nonidentity of drawn loop and face-boundary residuals, conjugacy-sensitive loop data where applicable, and scalar Q comparisons must behave correctly under independent local re-presentation.
2. **No overcollapsing:** systems not related by admissible local re-presentations must not be identified merely because they have equal scalar records and equal local cardinalities.

The demand does not assert that lossy identifications of states, state deletion, vertex reindexing, or physical gauge fields are admissible.

## 3. Existing representation

The current representation is R34: the inherited scalar complex Q together with the finite local state sets supplied by RW-031..RW-034 and the total edge maps \(f_e:S_u\to S_v\), including the ordered composition and face-boundary mechanisms admitted there. Raw elements of the \(S_v\) are currently named. Q itself is unchanged by state relabelings. No metric, continuous bundle, connection coefficient, or geometric curvature is present.

For a tuple \(r=(r_v)\) of bijections \(r_v:S_v\to S_v\), declare the transformed coordinate map on \(e:u\to v\) to be

\[
f_e^{\,r}=r_v\circ f_e\circ r_u^{-1}.
\]

This convention fixes all later statements. Changing convention by inverses changes which representative is displayed, not which orbit is obtained.

The quantities that **change** under such re-presentations include exact map tables, an evaluation at a fixed named state, the representative of a loop conjugacy class, and raw face-boundary words at named intermediates. The quantities that **remain invariant** include all scalar Q records and Q calculations, equality of two parallel maps or paths with the same endpoints, image cardinality and fiber-size multiset of an edge map, injectivity/surjectivity/constancy, local state cardinalities under bijective renamings, identity/nonidentity of a closed boundary product, and—when the closed map is bijective—its order and cycle type. A closed loop map changes by conjugation \(h\mapsto r_v h r_v^{-1}\); therefore its exact equality need not be invariant although its conjugacy class is.

## 4. Branch A: conservative refinement

Branch A retains R34 and adds no new carrier or dynamical structure. At each mark it enumerates the finite group of bijections of the existing finite state set and forms the product action over all marks. It records the orbit of each map assignment together with the invariant signatures just listed, plus equality patterns among maps sharing endpoints and the finite word products attached to faces.

Because every \(S_v\) is finite, the product of local bijection sets is finite. Orbit membership and orbit equality are decidable by finite enumeration, and every listed invariant is computed directly from Q and the existing total maps. For example, two parallel paths are equal in one local presentation exactly when they are equal in every local presentation, and a face-boundary product is trivial exactly when its conjugate is trivial. Branch A therefore satisfies D_PRES without postulating a gauge group as new structure. Its only addition is a finite bookkeeping refinement—an orbit signature and invariant predicates—inside R34.

Branch A succeeds.

## 5. Branch B: structural exploration

Branch B explicitly adds a presentation variable \(p_v\) at each mark and treats systems as objects with presentation-identifications between them. A map between two such systems consists of bijections \(b_v:S_v\to S'_v\) at corresponding marks such that

\[
f'_e\circ b_u = b_v\circ f_e
\]

for every edge \(e:u\to v\). Such maps are invertible and compose when local state sets are paired; they form a groupoid rather than one global group when the objects vary. With a fixed underlying system and fixed local label sets, the relative changes are the product of the local symmetric groups, hence a group. The choices of labelings themselves form a product torsor under that group. If lossy finite quotient presentations \(q_v:S_v\to T_v\) are separately admitted, with compatible push-forward \(f'\), noninvertible examples occur and the organization is a quotient category (and a monoid only under additional endpoint restrictions), not a group.

Relative to scalar Q alone, Branch B can point to the identity/swap path-action distinction, but that distinction was already admitted in RW-033 and is already represented by R34. Relative to R34, D_PRES loses no needed distinction: R34-equal systems have the same finite sets and maps and therefore the same presentation-orbit invariants. The proposed presentation-groupoid language is therefore equivalent for D_PRES to Branch A's finite orbit quotient. Under AB-NOVELTY and the separating-witness rule, it is not licensed as a new representational capacity for this walk. Its algebraic classification remains useful and is recorded, but the lossy quotient part is conditional and not admitted by D_PRES.

Branch B does not establish an escape from R34 for D_PRES.

## 6. Minimal separating witness

There is no pair \(s,t\) with \(R34(s)=R34(t)\) and \(D_{\mathrm{PRES}}(s)\ne D_{\mathrm{PRES}}(t)\). Equality in R34 forces identical local finite sets, edge maps, and face words; consequently all local re-presentations and all their orbit invariants agree.

The inherited finite Q-only witness from RW-033—identity/identity versus identity/swap on two parallel scalar-zero edges—still shows why scalar Q alone is insufficient. It is already repaired in R34. It is not a new separator.

For excessive gauge interpretations, the minimal finite countermodels are:

- a two-source/two-target constant map versus the swap map, with equal scalar Q record and equal local cardinalities: no local bijection family relates them because image cardinality is one versus two;
- the three-state loop \(h=(01)\) under the local bijection \(r=(12)\), producing \(rhr^{-1}=(02)\) and changing the anchored value at state \(0\) from \(1\) to \(2\);
- a two-state identity loop, which is fixed by every local bijection, showing a nontrivial kernel and failure of freeness.

## 7. Adversarial review

Polina challenged the framing: “presentation change” is not uniquely determined until bijection versus state-losing quotient is specified. The walk therefore treats bijections as the admitted re-presentation and keeps lossy quotients explicitly conditional. Koroviev attacked hidden assumptions of freeness, transitivity, and one universal group; the identity-loop kernel, varying local cardinalities, and constant-versus-swap countermodel refute all three. Annushka supplied the three-state loop, the constant/swap pair, and the nonfree identity loop. Margarita preserved both the exact-bijection and lossy-quotient alternatives and distinguished equivalence from mere equal cardinality. The Master checked that the word-product conjugation formula telescopes only at a common base vertex and restricted cycle-type/order assertions to bijective boundary maps. Jeremy reduced the substantive checks to finite executable tests. Abadonna blocked any promotion of loop conjugacy to curvature or of a local permutation action to a physical gauge field. Bezdomny located the identity/swap witness in RW-033 and stopped its reuse as a novelty claim. Pilate noted that neither branch needed to be inflated to force a failure of R34. Aphranius records that independent receipt must come from host execution, not from this narrative. Woland routes the walk to Branch A, retaining Branch B's algebraic classification as optional commentary rather than a new representation.

## 8. Exact mathematical claims and hypotheses

All claims assume the convention and R34 hypotheses above. “CHECKED” means finite checker coverage is supplied; the host receipt is still pending.

- **RW-035.C-1 [PROVED].** If every \(S_v\) is finite and presentations are changed only by bijections \(r_v:S_v\to S_v\), the relative changes form a product group under pointwise composition, with identity and inverses, and act by \(f_e\mapsto r_v f_e r_u^{-1}\).
- **RW-035.C-2 [PROVED].** For two parallel paths \(P,Q:u\to v\) with total maps \(T_P,T_Q\), the equivalence \(T_P=T_Q\) is invariant under independent endpoint bijections.
- **RW-035.C-3 [PROVED].** A closed boundary map \(h:S_v\to S_v\) is sent to \(r_vhr_v^{-1}\). Thus identity versus nonidentity is invariant for every total endomap; conjugacy class, cycle type, and finite order are invariant when \(h\) is bijective.
- **RW-035.C-4 [CHECKED].** Exact loop entries and anchored evaluations are not invariant: on three states, \(h=(01)\) and \(r=(12)\) give \(rhr^{-1}=(02)\), with \(h(0)=1\) but \(h^r(0)=2\).
- **RW-035.C-5 [PROVED].** Under endpoint bijections an edge map preserves image cardinality, injectivity, surjectivity, constancy, and the multiset of fiber sizes.
- **RW-035.C-6 [CHECKED].** On two source and two target states, the constant map and the swap map have the same zero scalar record and equal local cardinalities but lie in different local-bijection orbits because their image cardinalities are one and two.
- **RW-035.C-7 [CHECKED].** The local-bijection action need not be faithful or free: a two-state identity loop is fixed by the nontrivial swap. Also, marks of different cardinalities admit no single uniform symmetric-group presentation.
- **RW-035.C-8 [PROVED].** Bijection families between finite state-carrying systems that intertwine all edge maps form a groupoid: identities, inverses, and composition exist whenever the corresponding local cardinalities match; no such morphism exists when a local cardinality mismatches or an invariant such as image cardinality differs.
- **RW-035.C-9 [CHECKED].** If lossy finite quotients are separately allowed, a compatible nonbijective quotient exists: the two-state constant source-to-singleton edge system quotients to a one-state system. Such a quotient has no inverse and loses the distinction between the two source states.
- **RW-035.C-10 [PROVED].** R34 contains no continuum, metric, connection coefficients, or curvature predicate. The admitted closed-loop result is finite conjugacy data, not geometric curvature or a physical gauge field.
- **RW-035.C-11 [PROVED].** For finite R34 systems, presentation-equivalence is decidable by enumerating the finite product of local bijections and comparing orbit sets or complete orbit invariants. Branch A therefore satisfies D_PRES using R34 alone.
- **RW-035.C-12 [REFUTED].** “A new, independently postulated group beyond finite enumeration of permutations of the already admitted local state sets is necessary for D_PRES.” C-11 supplies a counterconstruction.
- **RW-035.C-13 [REFUTED].** “Every local presentation change leaves all named evaluations and exact map entries invariant.” C-4 refutes it; only the listed covariant/invariant quantities survive.
- **RW-035.C-14 [OPEN].** Whether lossy quotient presentations, partial maps, or refinement of local carriers should be admitted under some future scientific demand. D_PRES alone does not license them.
- **RW-035.C-15 [OPEN].** Across all possible demand-satisfying representations, the minimal algebra beyond finite total-map orbit enumeration, and the identifiability of a “physical gauge” rather than algebraic re-presentation structure, remain undetermined.
- **RW-035.C-16 [ASSUMED].** The finite local state carriers, total edge-map semantics, and admissibility of bijective local renamings are supplied by RW-031..RW-034 and the operator specification of this walk; they are not consequences of the original scalar Q or its formal-face calculus.

## 9. Lean formalization

No Lean formalization is supplied or executed in this run. No claim is labelled CHECKED on the basis of Lean. The finite-set claims are covered by the executable checker below; the general statements have ordinary mathematical proofs under the stated hypotheses.

## 10. Executable finite checker

The checker enumerates a explicitly bounded domain: local permutations through size four for loop conjugacy, maps and edge endpoints through size three, and all one-mark/two-endpoint systems of local sizes one or two for orbit and groupoid tests. This bounded enumeration is not used as a universal proof; the universal claims have the elementary proofs above. Negative controls encode the required failure of “every exact value is invariant” and “every equal-cardinality scalar-zero pair is locally relabelable”; the checker would report FAIL if either excessive assertion unexpectedly held.

## 11. Verification receipts

No new host execution receipt is available inside this model response. The supplied checker must be executed by the host, and only the host's receipt can promote its covered claims to a verified execution status. The carried evaluator statuses for RW-031..RW-034 are neither upgraded nor replaced here. No file, network, subprocess, dynamic evaluation, Lean run, or simulated receipt is claimed.

## 12. Newly discovered operads

- **OP-RENAME-ORBIT.** Enumerate independently chosen local bijections, transport edge and path maps, and record the orbit together with cancellation-invariant signatures. Scope: finite R34 systems with bijective renamings. Evidence: C-1, C-2, C-5, C-11. Open obligation: extend only if a future demand admits partial, nondeterministic, or lossy source maps.
- **OP-CONGRUENCE-QUOTIENT.** Determine whether a surjective local identification is compatible with all incident edge maps and record what state distinctions are lost. Scope: separately declared quotient presentations. Evidence: C-9. Open obligation: admission criterion for quotients is not yet demanded or settled.

## 13. Newly discovered antibodies

- **AB-PRESENTATION.** Detect claims that identify bijective renaming with state quotienting or state deletion; require local cardinality and invertibility declarations. Evidence: C-8, C-9, C-14.
- **AB-GAUGE-OVERREAD.** Reject promotion from a product permutation action, loop conjugacy, or a groupoid of renamings to a physical gauge field, free gauge symmetry, or curvature. Evidence: C-4, C-7, C-10, C-15.
- **AB-RAWL-LABEL.** Reject use of an anchored named-state value or exact loop table as invariant unless its endpoint re-presentation is transported. Evidence: C-4, C-13.

## 14. Remaining residuals

The admissibility of lossy quotients and partial maps is unresolved (C-14). The minimal algebra across arbitrary representations and the semantic identifiability of a physical gauge interpretation remain open (C-15). The differences among realizations not yet required by an admitted demand are therefore not exhausted. The inherited unresolved c1..c8/E and the necessity clauses of RW-031..RW-034 are untouched. Host receipts for the present checker and for the carried recent walks remain pending.

## 15. Next research frontier

RW-036 should start from this boundary rather than repeat the orbit calculation: determine whether any admitted comparison demand actually requires information-losing quotient presentations, partial state maps, or cross-mark cardinality-changing morphisms. If none does, the correct move is to record the exact-bijection boundary and move to another demand. If one does, construct a finite compatible quotient witness first and only then determine whether a category or monoid, rather than a bijection groupoid, is forced. No physical gauge or geometric interpretation should be admitted without such a separate demand.

```python
# CHECKER
import sys
from itertools import permutations, product
from math import gcd


def perms(n):
    return list(permutations(range(n)))


def invperm(p):
    q = [0] * len(p)
    for i in range(len(p)):
        q[p[i]] = i
    return tuple(q)


def compose_perm(f, g):
    # f after g
    return tuple(f[g[i]] for i in range(len(g)))


def relabel_map(f, p_dom, p_cod):
    # (p_cod after f after inverse(p_dom))
    ip = invperm(p_dom)
    return tuple(p_cod[f[ip[i]]] for i in range(len(p_dom)))


def image_size(f):
    return len(set(f))


def fiber_signature(f, codomain_size):
    counts = []
    for y in range(codomain_size):
        counts.append(sum(1 for z in f if z == y))
    return tuple(sorted(counts))


def cycle_type_perm(p):
    seen = [False] * len(p)
    lengths = []
    for i in range(len(p)):
        if not seen[i]:
            j = i
            k = 0
            while not seen[j]:
                seen[j] = True
                j = p[j]
                k += 1
            lengths.append(k)
    return tuple(sorted(lengths))


def perm_order(p):
    n = len(p)
    ident = tuple(range(n))
    cur = ident
    count = 0
    while True:
        count += 1
        cur = compose_perm(p, cur)
        if cur == ident:
            return count


# C-1: product group, composition/inverse, and action formula.
c1_ok = True
for n in (1, 2, 3):
    ps = perms(n)
    ident = tuple(range(n))
    ps_set = set(ps)
    for a in ps:
        if compose_perm(a, invperm(a)) != ident:
            c1_ok = False
        if compose_perm(invperm(a), a) != ident:
            c1_ok = False
        for b in ps:
            if compose_perm(a, b) not in ps_set:
                c1_ok = False

for n, m in ((2, 3), (3, 2), (3, 3)):
    f = tuple(i % m for i in range(n))
    for a in perms(n):
        for c in perms(n):
            for b in perms(m):
                for d in perms(m):
                    first = relabel_map(relabel_map(f, a, b), c, d)
                    combined = relabel_map(
                        f,
                        compose_perm(c, a),
                        compose_perm(d, b)
                    )
                    if first != combined:
                        c1_ok = False

# C-2: equality of parallel path maps is invariant under endpoint bijections.
c2_ok = True
for n in (2, 3):
    for m in (2, 3):
        maps_here = list(product(range(m), repeat=n))
        ps_dom = perms(n)
        ps_cod = perms(m)
        for f in maps_here:
            for g in maps_here:
                for p in ps_dom:
                    for q in ps_cod:
                        same_before = (f == g)
                        same_after = (relabel_map(f, p, q) == relabel_map(g, p, q))
                        if same_before != same_after:
                            c2_ok = False

# C-3: loop identity, cycle type, and order under conjugation (bijective loops).
c3_ok = True
for n in (1, 2, 3, 4):
    ident = tuple(range(n))
    for h in permutations(range(n)):
        for r in perms(n):
            hr = relabel_map(h, r, r)
            if (h == ident) != (hr == ident):
                c3_ok = False
            if cycle_type_perm(h) != cycle_type_perm(hr):
                c3_ok = False
            if perm_order(h) != perm_order(hr):
                c3_ok = False

# C-4: too-strong exact-invariance assertion is false; anchored value changes.
h = (1, 0, 2)          # transposition (0 1)
r = (0, 2, 1)          # transposition (1 2)
hr = relabel_map(h, r, r)
exact_witness_exists = (hr != h and h[0] != hr[0] and hr == (2, 1, 0))
all_exact_invariant = all(
    relabel_map(h, q, q) == h
    for q in perms(3)
)
# Negative control: the stronger exact-invariance assertion must be false.
c4_ok = exact_witness_exists and (not all_exact_invariant)

# C-5: image size, fiber signature, injectivity/surjectivity/constancy invariant.
c5_ok = True
for n in (1, 2, 3):
    for m in (1, 2, 3):
        for f in product(range(m), repeat=n):
            base_img = image_size(f)
            base_fib = fiber_signature(f, m)
            base_inj = (base_img == n)
            base_surj = (base_img == m)
            base_const = (base_img == 1)
            for p in perms(n):
                for q in perms(m):
                    g = relabel_map(f, p, q)
                    if image_size(g) != base_img:
                        c5_ok = False
                    if fiber_signature(g, m) != base_fib:
                        c5_ok = False
                    if (image_size(g) == n) != base_inj:
                        c5_ok = False
                    if (image_size(g) == m) != base_surj:
                        c5_ok = False
                    if (image_size(g) == 1) != base_const:
                        c5_ok = False

# C-6: same scalar zero record and local cardinalities, constant versus swap.
const_map = (0, 0)
swap_map = (1, 0)
const_to_swap_found = False
for p in perms(2):
    for q in perms(2):
        if relabel_map(const_map, p, q) == swap_map:
            const_to_swap_found = True
# Negative control: no local-bijection family may map the constant to the swap.
c6_ok = (
    (not const_to_swap_found)
    and image_size(const_map) == 1
    and image_size(swap_map) == 2
    and len(const_map) == len(swap_map) == 2
)

# C-7: nontrivial kernel/nonfree action; identity loop is fixed by the swap.
identity_two = (0, 1)
swap_perm = (1, 0)
c7_ok = (
    swap_perm != identity_two
    and relabel_map(identity_two, swap_perm, swap_perm) == identity_two
)

# C-8: bijective identifications between finite systems form a groupoid;
# mismatched local cardinalities admit no morphism.
objs = []
for n in (1, 2):
    for m in (1, 2):
        for f in product(range(m), repeat=n):
            objs.append((n, m, f))


def morph(a, b):
    n1, m1, f = a
    n2, m2, g = b
    if n1 != n2 or m1 != m2:
        return False
    for p in perms(n1):
        for q in perms(m1):
            if relabel_map(f, p, q) == g:
                return True
    return False


c8_ok = True
for a in objs:
    if not morph(a, a):
        c8_ok = False
for a in objs:
    for b in objs:
        if morph(a, b) != morph(b, a):
            c8_ok = False
for a in objs:
    for b in objs:
        for c in objs:
            if morph(a, b) and morph(b, c) and not morph(a, c):
                c8_ok = False
if morph((2, 1, (0, 0)), (1, 1, (0,))):
    c8_ok = False

# C-9: existence of a compatible nonbijective lossy quotient.
# Original: source size 2, target size 1, constant edge map.
source_original = (0, 0)
target_original = (0,)
# Quotient source to singleton, target unchanged.
quotient_source = (0, 0)   # map from 0,1 to singleton 0
quotient_target = (0,)
quotient_edge = (0,)
compatible = True
for x in (0, 1):
    lhs = quotient_edge[quotient_source[x]]
    rhs = quotient_target[source_original[x]]
    if lhs != rhs:
        compatible = False
c9_ok = (
    compatible
    and len(set(quotient_source)) == 1
    and len(set(quotient_source)) < 2
    and len(quotient_source) == 2
    and len(quotient_edge) == 1
)

# C-11 and C-12: finite orbit signatures decide equivalence using R34 alone.
c11_ok = True
for n in (1, 2):
    for m in (1, 2):
        maps_here = list(product(range(m), repeat=n))
        for f in maps_here:
            sig_f = frozenset(
                relabel_map(f, p, q)
                for p in perms(n)
                for q in perms(m)
            )
            for g in maps_here:
                sig_g = frozenset(
                    relabel_map(g, p, q)
                    for p in perms(n)
                    for q in perms(m)
                )
                equiv = morph((n, m, f), (n, m, g))
                if equiv != (sig_f == sig_g):
                    c11_ok = False
c12_ok = c11_ok  # refutation of the need for an extra postulated group

# C-13: all exact entries invariant is refuted by the C-4 witness.
c13_ok = c4_ok

results = [
    ("RW-035.C-1", c1_ok),
    ("RW-035.C-2", c2_ok),
    ("RW-035.C-3", c3_ok),
    ("RW-035.C-4", c4_ok),
    ("RW-035.C-5", c5_ok),
    ("RW-035.C-6", c6_ok),
    ("RW-035.C-7", c7_ok),
    ("RW-035.C-8", c8_ok),
    ("RW-035.C-9", c9_ok),
    ("RW-035.C-11", c11_ok),
    ("RW-035.C-12", c12_ok),
    ("RW-035.C-13", c13_ok),
]

for claim_id, ok in results:
    print("CHECK " + claim_id + ": " + ("PASS" if ok else "FAIL"))

sys.exit(0 if all(ok for _, ok in results) else 1)
```

```json
{
  "walk": "RW-035",
  "demand": "D_PRES: introduce independently changeable local presentations at finite state-carrying marks; compare covariantly under bijective local renamings; avoid identifying systems that are not related by admissible local re-presentations.",
  "existing_representation": "R34: inherited scalar comparison complex Q (marks, directed records, cycle sums, formal faces and cellular calculations) plus the finite local state carriers and total edge maps admitted through RW-031..RW-034, with ordered composition and face-boundary products.",
  "branch_A": {
    "summary": "Keep R34. Enumerate the finite product of local bijections, transport edge maps by endpoint composition, and record orbit signatures plus cancellation invariants (parallel-map equality, image/fiber data, loop conjugacy data, face-boundary identity).",
    "succeeds": "yes",
    "why": "Every local state set is finite, so orbit enumeration is finite and computable entirely inside R34. All listed covariance demands are preserved and no new carrier or physical structure is introduced."
  },
  "branch_B": {
    "lost_distinction": "None relative to R34 for D_PRES. Relative to scalar Q alone, path-state action identity versus swap was lost, but RW-033 already admitted that distinction, so it is not novel here.",
    "separating_witness": {
      "s": "RW-033 identity/identity assignment on two parallel scalar-zero edges, referred by id.",
      "t": "RW-033 identity/swap assignment on the same two edges, referred by id.",
      "q_equal": "Equal under scalar Q only; not equal under R34 because their state-map assignments differ.",
      "demand_differs": "D_PRES already sees their R34 maps and presentation orbits; there is no R34-equal pair on which D_PRES differs, so no new representation-escape separator exists."
    },
    "structure": "An explicit family of local presentation choices, a product permutation action for fixed systems, a groupoid of bijective identifications between systems, and separately a quotient category if lossy finite identifications are allowed.",
    "comparison_maps": "Tuples of bijections b_v:S_v to S'_v with f'_e after b_u equal to b_v after f_e; for fixed systems relative maps act by f_e to r_v after f_e after inverse(r_u).",
    "preserved_demands": [
      "All inherited Q records and Q-side calculations",
      "RW-031..RW-034 ordered path and face-boundary demands",
      "Parallel-path equality and boundary identity versus nonidentity"
    ],
    "newly_satisfied_demands": [
      "No D_PRES capacity beyond Branch A; only optional organizational vocabulary for cross-system presentation identifications"
    ],
    "assumptions": [
      "Local presentations are bijections of already admitted finite state sets",
      "Vertex indices are held fixed and only local renamings are allowed",
      "Lossy quotient presentations are not part of pure local re-presentation"
    ],
    "information_lost": "Passing to an orbit discards the displayed representative and raw names; passing to a lossy quotient can additionally discard underlying states and local cardinality.",
    "succeeds": "no"
  },
  "preferred_branch": "A",
  "preferred_reason": "Branch A satisfies D_PRES using only finite operations on already admitted R34 data. Branch B's exact-bijection part is equivalent to the orbit quotient and its only scalar-Q witness duplicates RW-033; its lossy-quotient part is not admitted by D_PRES. The less structurally demanding branch is therefore preferred.",
  "seats_invoked": [
    {"seat": "Polina", "finding": "Challenged the ambiguous word 'presentation': bijective renaming and state-losing quotient are inequivalent and must be separated."},
    {"seat": "Koroviev", "finding": "Attacked freeness, transitivity, and universal-group assumptions; identity-loop kernel, varying cardinalities, and constant-versus-swap refute them."},
    {"seat": "Annushka", "finding": "Supplied three-state loop conjugation, constant-versus-swap, and nonfree identity-loop finite witnesses."},
    {"seat": "Margarita", "finding": "Kept exact-bijection and lossy-quotient alternatives distinct and compared both branches against the identical D_PRES demand."},
    {"seat": "The Master", "finding": "Checked the transformation formula and restricted cycle-type/order assertions to bijective closed maps."},
    {"seat": "Jeremy", "finding": "Reduced finite claims to executable local-permutation and orbit checks."},
    {"seat": "Abadonna", "finding": "Blocked promotion of loop conjugacy or permutation action to physical gauge fields or curvature."},
    {"seat": "Bezdomny", "finding": "Located the identity/swap distinction in RW-033 and prevented its reuse as novelty."},
    {"seat": "Pilate", "finding": "Noted that R34 need not be forced to fail merely to manufacture a structural escape."},
    {"seat": "Aphranius", "finding": "Recorded that independent verification requires host execution of the checker and cannot be supplied by this narrative."},
    {"seat": "Woland", "finding": "Routed to Branch A; retained Branch B algebraic classification only as optional and rejected a necessary escape claim."}
  ],
  "claims": [
    {
      "id": "RW-035.C-1",
      "status": "PROVED",
      "text": "Under the finite bijective presentation hypothesis, relative local re-presentations form a product group under pointwise composition and act by f_e to r_v after f_e after inverse(r_u).",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-2",
      "status": "PROVED",
      "text": "Equality of two parallel path total maps with the same endpoints is invariant under independently chosen endpoint bijections.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-3",
      "status": "PROVED",
      "text": "A closed boundary endomap under local re-presentation is conjugated; identity versus nonidentity is invariant for any total endomap, and conjugacy class, cycle type, and order are invariant for bijective endomaps.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-4",
      "status": "CHECKED",
      "text": "On three states h=(01) and r=(12) send h to (02) and change the anchored value at 0 from 1 to 2; exact loop entries are not presentation invariant.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-5",
      "status": "PROVED",
      "text": "Endpoint bijections preserve image cardinality, injectivity, surjectivity, constancy, and the multiset of fiber sizes of an edge map.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-6",
      "status": "CHECKED",
      "text": "The two-state constant map and swap map have equal zero scalar records and equal local cardinalities but different image cardinalities and cannot be related by local bijections.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-7",
      "status": "CHECKED",
      "text": "The local-bijection action can be nonfaithful and nonfree: a two-state identity loop is fixed by the nontrivial swap; local cardinalities can also differ between marks.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-8",
      "status": "PROVED",
      "text": "Bijective intertwiners between finite state-carrying systems form a groupoid, and mismatched local cardinalities or differing invariant image data admit no morphism.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-9",
      "status": "CHECKED",
      "text": "If lossy quotients are separately allowed, a compatible nonbijective quotient exists for the two-state constant source-to-singleton system, has no inverse, and loses source-state distinctions.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-10",
      "status": "PROVED",
      "text": "R34 contains no continuum, metric, connection coefficients, or curvature predicate; admitted loop data are finite conjugacy data, not physical gauge curvature.",
      "checker_covers": false
    },
    {
      "id": "RW-035.C-11",
      "status": "PROVED",
      "text": "For finite R34 systems, presentation equivalence is decidable by finite enumeration of the product of local bijections and comparison of orbit signatures; Branch A therefore satisfies D_PRES.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-12",
      "status": "REFUTED",
      "text": "A newly postulated group beyond finite enumeration of permutations of already admitted local state sets is necessary for D_PRES.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-13",
      "status": "REFUTED",
      "text": "Every local presentation change leaves all named evaluations and exact map entries invariant.",
      "checker_covers": true
    },
    {
      "id": "RW-035.C-14",
      "status": "OPEN",
      "text": "Whether lossy quotient presentations, partial maps, or local carrier refinement should be admitted under any future scientific demand remains unresolved.",
      "checker_covers": false
    },
    {
      "id": "RW-035.C-15",
      "status": "OPEN",
      "text": "The minimal algebraic structure across all demand-satisfying representations and the identifiability of a physical gauge interpretation rather than algebraic re-presentation remain open.",
      "checker_covers": false
    },
    {
      "id": "RW-035.C-16",
      "status": "ASSUMED",
      "text": "The finite local state carriers, total edge-map semantics, and admissibility of bijective local renamings are supplied by RW-031..RW-034 and this walk specification, not derived from scalar Q.",
      "checker_covers": false
    }
  ],
  "imports_declared": [
    "Inherited Q scalar comparison complex and formal-face calculus from the carried state",
    "Finite local state carriers and total edge-map assignments supplied through RW-031..RW-034",
    "Operator-supplied D_PRES and the convention that local presentations are bijective unless a separate quotient demand is admitted",
    "Finite-set enumeration and elementary function composition; no geometry, continuum gauge field, bundle, metric, physical curvature, or quantum structure imported"
  ],
  "operads": [
    {
      "name": "OP-RENAME-ORBIT",
      "scope": "Finite R34 systems under independently chosen bijective local renamings",
      "evidence": "RW-035.C-1, C-2, C-5, C-11 and the bounded checker receipts pending host execution",
      "open_obligations": "Only needed to extend if a future admitted demand permits partial, nondeterministic, or lossy local maps."
    },
    {
      "name": "OP-CONGRUENCE-QUOTIENT",
      "scope": "Separately declared lossy finite quotient presentations compatible with incident maps",
      "evidence": "RW-035.C-9 finite quotient example",
      "open_obligations": "Admission criterion, preservation guarantees, and the resulting category or monoid organization are not settled."
    }
  ],
  "antibodies": [
    {
      "name": "AB-PRESENTATION",
      "scope": "Claims equating bijective renaming with state quotienting or state deletion",
      "evidence": "RW-035.C-8, C-9, C-14",
      "open_obligations": "Specify any future nonbijective presentation demand before using it."
    },
    {
      "name": "AB-GAUGE-OVERREAD",
      "scope": "Promotion from permutation action, groupoid, or loop conjugacy to physical gauge symmetry or curvature",
      "evidence": "RW-035.C-4, C-7, C-10, C-15",
      "open_obligations": "Any physical interpretation requires separate admitted geometry and connection structure."
    },
    {
      "name": "AB-RAWL-LABEL",
      "scope": "Treating anchored named-state evaluations or exact loop tables as presentation invariant",
      "evidence": "RW-035.C-4 and C-13",
      "open_obligations": "Transport endpoint presentations before any anchored comparison."
    }
  ],
  "residuals": [
    "Admissibility of lossy quotient, partial, or nondeterministic local presentations remains open (RW-035.C-14).",
    "Minimal algebra across arbitrary demand-satisfying representations and physical-gauge identifiability remain open (RW-035.C-15).",
    "The finite checker receipt must be issued by the host; no in-response execution is claimed.",
    "Inherited unresolved c1..c8/E data and the necessity clauses of RW-031..RW-034 remain untouched."
  ],
  "next_frontier": "RW-036 should test whether any actually admitted comparison demand forces lossy local quotients, partial maps, or cardinality-changing morphisms. If none is forced, preserve the exact-bijection boundary and seek a different demand rather than expanding the presentation formalism merely because it is available.",
  "ledger_line": "RW-035: local bijective presentations give a product permutation action; edge/path equality and loop identity/conjugacy survive, while named entries change. Finite orbit enumeration in R34 suffices (A); no new separator for an escape; lossy quotients conditional; no physical gauge or curvature derived. Host check pending."
}
```