## RW-037 — Internal versus geometric transport

### 1. Inherited verified state

Use only the statuses assigned by the evaluator and entered in the carried expedition state. RW-031 through RW-034 establish finite state-carrying witnesses that separate path actions while preserving scalar comparison records; RW-034.C-7 through RW-034.C-12 record the face-word residual and its limits. RW-035 establishes finite presentation orbits under local bijections and records that image cardinality, constancy, identity/nonidentity and conjugacy-cycle data can be presentation invariant (RW-035.C-1 through RW-035.C-12). RW-036 establishes the directed quasi-pseudometric route-minimum closure of nonnegative duration records and records that those records do not by themselves supply symmetry, separation, a metric, a connection or a tensor (RW-036.C-1 through RW-036.C-5). The historical c1..c8/E material and the unresolved clauses of RW-034 remain untouched.

Nothing in this inherited state supplies points of spacetime, a geometric tangent space, a metric, a connection, a gauge group or a quantum state space.

### 2. Newly admitted demand

Let **D-RW37** be the following finite operational demand:

> Given a finite state-carrying comparison network, determine whether its admitted comparison observations possess a presentation-invariant distinction between a mark-level scalar transport record and a carrier-state-dependent transport map. If they do not, exhibit finite presentations that satisfy the same admitted comparison observations but cannot be distinguished by the proposed split.

D-RW37 speaks only of mark-level scalar records versus carrier-state maps. It does **not** call either one “geometric” or “internal” as a primitive. That stronger terminology is open unless an operational distinction licenses it.

### 3. Existing representation

The existing representation is the one inherited from RW-034 through RW-036:

- finitely many marked vertices;
- directed edge records with rational/integer scalar values and, where needed, nonnegative rational durations;
- a finite local carrier \(X_v\) at each vertex and a total edge map \(f_e:X_u\to X_v\);
- sequential composition of edge maps, boundary words of declared faces, and identity/nonidentity residuals modulo local bijections;
- local bijective re-presentations, which conjugate closed endomaps while preserving identity, nonidentity, image cardinality, constancy and conjugacy-cycle data;
- shortest-path closure of duration records.

This is a representation of finite comparisons and state maps, not of spacetime or a physical fiber.

### 4. Branch A: conservative refinement

Branch A uses only finite carrier enumeration, scalar records, permutation composition and the already admitted local-bijection orbit calculations.

It can preserve several narrower, relative distinctions:

1. scalar records \(c_e\) versus carrier maps \(f_e\) are distinct stored data in the supplied presentation;
2. a constant edge map is distinguishable from a nonconstant one by image cardinality (RW-035.C-5);
3. identity versus nonidentity and conjugacy-cycle data of a closed permutation are invariant (RW-035.C-3).

It cannot extract a unique “geometric” factor. It can, however, satisfy D-RW37 by producing finite non-identifiability certificates.

Take one marked vertex, two loop edges \(a,b\), four local states \(X=\{0,1,2,3\}\), scalar records \(c_a=c_b=0\), and duration records \(d_a=d_b=1\).

Presentation \(R\) uses
\[
r_a=(0\,1)(2\,3),\qquad r_b=(0\,2)(1\,3).
\]
Presentation \(S\) uses
\[
s_a=(0\,1),\qquad s_b=(2\,3).
\]

Both pairs commute, both generators square to the identity, and each generated group contains exactly four permutations. Therefore every word in \(a,b\) evaluates to the identity in \(R\) exactly when it evaluates to the identity in \(S\). All scalar records, durations, declared boundary residuals under identity-only comparison, and route data agree.

Nevertheless \(r_a\) consists of two 2-cycles, while \(s_a\) consists of one 2-cycle and two fixed points. No permutation of four points conjugates them. Thus \(R\) and \(S\) are inequivalent under the admitted local-bijection comparison of presentation orbits, although every identity/nonidentity residual agrees.

A second witness attacks factor naming directly. Put \(X=\{0,1\}\times\{0,1\}\) and let
\[
\tau_1(x,y)=(x+1,y),\qquad \tau_2(x,y)=(x,y+1).
\]
A single loop edge acts by the diagonal transport \(\tau_1\tau_2\). One may label \(\tau_1\) as mark-level and \(\tau_2\) as internal, or vice versa. Coordinate exchange
\[
\sigma(x,y)=(y,x)
\]
is an admitted local bijection, satisfies \(\sigma\tau_1\sigma^{-1}=\tau_2\), and fixes \(\tau_1\tau_2\). Every admitted loop observation is unchanged while the proposed factor labels are exchanged.

Branch A therefore succeeds on D-RW37 by preserving the obstruction and producing finite witnesses. It adds no structure.

### 5. Branch B: structural exploration

Branch B proposes to make the distinction structural by adjoining, at each vertex, a product carrier
\[
X_v \cong B_v\times I_v
\]
and requiring every edge map to have the form \((\beta_e,g_e)\), with a tag declaring \(B_v\) mark-level/geometric and \(I_v\) internal. A factor-preserving local bijection would preserve the tags; the forgetful map would retain scalar sums and identity residuals.

The distinction lost by the preceding representation is the **storage location** of an isomorphic factor: an order-three loop evaluation can be stored in an additive scalar reduction or in a state permutation. For example, along a single loop traversed \(k\) times, one presentation can store \(c_a=1\) and evaluate \(k\bmod 3\) in the scalar channel, while another can store \(c_a=0\) and use a 3-cycle \(\pi\) on three states, evaluating \(\pi^k\) in the state channel. Both give the same element of Z/3 and the same zero set \(k\equiv0\pmod3\).

This is not a valid separating witness for an admitted demand. It differs only in the proposed storage tag. Under the admitted scalar/state-free Z/3 loop evaluation, the two presentations agree for every traversal count; under a raw-record demand they are separated merely because the presentation already stored the factor in a different channel. The proposed product decomposition is also noncanonical: the coordinate-exchange witness above changes the proposed factor labels without changing any admitted observation, and indecomposable or trivial-factor carriers would have no such product split.

Comparison maps exist—projection to scalar sums, identity residuals and factor-preserving bijections—but they either forget the supposed distinction or require a new tag that no witnessed demand distinguishes. Hence Branch B does not satisfy D-RW37 under a licensed escape witness.

### 6. Minimal separating witness

There is no demonstrated separating witness for literal “geometric versus internal transport” because “geometric” has not been derived. The least finite obstruction recorded here is the four-state pair \((R,S)\) above, for which identity-only residuals, scalar sums and durations agree while the permutation actions are not conjugate. The description “least” is not claimed as a global minimality theorem; no exhaustive proof excluding two- or three-state pairs was carried out.

For the attempted channel-tag escape, the single-loop scalar-versus-3-cycle pair separates only the supplied storage tag and therefore is rejected as a fake separating witness.

### 7. Adversarial review

- **Polina** challenged the framing: “geometric” and “internal fiber” are imported containers, so the walk was reframed to mark-level scalar records versus carrier-state maps.
- **Begemot** generated the \(R,S\) pair, the coordinate-exchange witness and the scalar-versus-permutation storage witness.
- **Annushka** supplied the four-state cycle-type counterexample and the negative control: identity/nonidentity alone does not separate \(r_a\) from \(s_a\), although cycle data does.
- **Koroviev** attacked necessity: no inherited observation proves that a product split must exist or that one factor is privileged.
- **Pilate** detected a fake escape in Branch B: relocation of an isomorphic Z/3 factor between channels does not satisfy a new operational demand.
- **Margarita** preserved both branches and refused to call the four-state witness globally minimal.
- **Yeshua** noted that the admitted invariants can be preserved without adding a product container; the coordinate exchange is a non-destructive reinterpretation.
- **Master** restricted claims to explicit finite permutation data and identity/conjugacy predicates.
- **Jeremy** supplied the finite executable checker below.
- **Aphranius** notes that independent verification is unavailable in this text; only the host checker execution can supply a receipt.
- **Levy Matvei** preserved provenance and left the unresolved inherited c1..c8/E data unchanged.

Active antibodies: AB-IMPORT rejects the unlicensed geometric/fiber containers; AB-FAKE-ESCAPE rejects the storage-tag witness; AB-UNDERDETERMINATION records the inequivalent \(R,S\) realizations; AB-NECESSITY blocks any claim that a product split is required; AB-NOVELTY recognizes coordinate exchange as relabeling rather than a new construction.

### 8. Exact mathematical claims and hypotheses

Assume throughout that carriers are finite, edge maps total, local bijections allowed, and that the declared observation signature is explicitly specified. Where identity-only observations are used, conjugacy-class observations are not silently included.

- **RW037.C-1 [CHECKED].** In the four-state presentations \(R\) and \(S\) of §4, both generator pairs satisfy \(a^2=b^2=1\) and \(ab=ba\), generate four elements, and every word in \(a,b\) evaluates to the identity in one presentation exactly when it evaluates to the identity in the other. Scalar records \(c_a=c_b=0\) and duration records \(d_a=d_b=1\) agree.
- **RW037.C-2 [CHECKED].** The generator \(r_a\) has cycle type \((2,2)\), whereas \(s_a\) has cycle type \((1,1,2)\); exhaustive conjugation over the 24 permutations of four points shows that no local bijection carries \(r_a\) to \(s_a\). Thus \(R\) and \(S\) are inequivalent under full local-bijection conjugacy even though identity residuals agree.
- **RW037.C-3 [CHECKED].** Under coordinate exchange on \(\{0,1\}^2\), \(\tau_1\) and \(\tau_2\) are interchanged while the diagonal map \(\tau_1\tau_2\) is fixed. Hence the naming of one factor as mark-level and the other as internal cannot be recovered from the diagonal loop observation.
- **RW037.C-4 [CHECKED].** For a single loop, the Z/3-valued evaluation \(k\mapsto k\bmod3\) can be realized either by scalar record \(c_a=1\) with trivial singleton state or by \(c_a=0\) with a 3-cycle on three states. Both have the same zero set \(k\equiv0\pmod3\). Replacing the three-state 3-cycle by a 3-cycle plus one fixed state preserves every loop-power identity result while changing carrier cardinality.
- **RW037.C-5 [REFUTED].** “Identity/nonidentity residuals together with the scalar records and durations determine the local-bijection conjugacy class of the loop action.” The pair \(R,S\) is a countermodel under the exact hypotheses of C-1 and C-2.
- **RW037.C-6 [PROVED].** None of the constructions above supplies a metric, distance geometry, connection, curvature, gauge group, spacetime or quantum structure. The scalar records are comparisons, and route records remain directed quasi-pseudometric data as in RW-036.
- **RW037.C-7 [PROVED].** Within the inherited demands indexed through RW-036, no witnessed demand names or separates a derived geometric factor from an internal factor. The demonstrated distinctions are relative: scalar versus state storage, constant versus nonconstant edge maps, and identity versus conjugacy-cycle data.
- **RW037.C-8 [ASSUMED].** Finite state sets, total edge maps, local bijective re-presentation semantics, scalar records and nonnegative duration records are supplied definitions inherited from RW-031 through RW-036, not re-derived here.
- **RW037.C-9 [OPEN].** A future operational interface demand might distinguish presentation-invariant behavior independent of added carrier states from behavior depending on them; no such demand is witnessed in the carried state, and global minimality of the four-state countermodel is open.
- **RW037.C-10 [CHECKED, negative control].** The identity/nonidentity test alone does **not** separate \(r_a\) from \(s_a\): both are nonidentity. The attempted assertion that it does is false. Cycle data does separate them, confirming that the negative control is meaningful.

### 9. Lean formalization

No Lean block is supplied. Lean is not executed in this run, so none of the finite claims is marked as Lean-CHECKED.

### 10. Executable finite checker

The checker below uses only `sys` and `itertools`. It checks composition of finite permutations, generated subgroup size, the defining relations of the two order-four actions, bounded word identities, exhaustive conjugacy over all 24 permutations of four points, the coordinate-exchange identity, the scalar-versus-state Z/3 profile, and a negative control. The finite exhaustive statements are exhaustive over the named finite domains; bounded word enumeration is backed by the verified reduction relations and is not presented as a substitute for universal proof where no reduction is supplied.

### 11. Verification receipts

No host receipt is available inside this response. The host must execute the checker and issue the only receipt. Claims marked CHECKED above are finite certificate claims awaiting or subject to that execution; no Lean verification and no independent human receipt are claimed.

### 12. Newly discovered operads

None. The walk uses existing OP-COUNTERMODEL, OP-FORGET and bounded OP-EXHAUST operations. No new representational operad is licensed.

### 13. Newly discovered antibodies

None is claimed as globally new. AB-IMPORT, AB-FAKE-ESCAPE, AB-NOVELTY, AB-UNDERDETERMINATION and AB-NECESSITY are sufficient to reject the branch escape and preserve the non-identifiability result.

### 14. Remaining residuals

- Literal “geometric versus internal transport” remains undefined in the inherited calculus.
- The four-state countermodel is certified, but global minimality over all smaller carriers is not proved.
- Full conjugacy observations separate \(R\) and \(S\) but still do not identify a factor as geometric or internal.
- The product-carrier Branch B may become justified if a future operational interface demand actually distinguishes factor-preserving from arbitrary local behavior; no such demand is present here.
- Noninvertible endomaps and basepoint-independent conjugacy retain the open issues already recorded in RW-034.
- The host receipt is pending, and the inherited c1..c8/E-data remain unresolved.

### 15. Next research frontier

The next frontier is an explicit **interface-behavior demand**: identify a finite observation that is invariant under local bijections, does not name spacetime or a fiber, and distinguishes behavior forced by the carrier states from behavior observable when the carrier is enlarged or quotiented. Without such a demand, scalar/state storage remains underdetermined and no geometric/internal separation is licensed.

```python
# CHECKER
import sys
import itertools


def comp(p, q):
    return tuple(p[q[i]] for i in range(len(p)))


def inv(p):
    out = [0] * len(p)
    for i in range(len(p)):
        out[p[i]] = i
    return tuple(out)


def identity(n):
    return tuple(range(n))


def is_identity(p):
    return p == identity(len(p))


def generated_group(gens, n):
    e = identity(n)
    seen = {e}
    frontier = [e]
    while frontier:
        nxt = []
        for g in frontier:
            for h in gens:
                z = comp(h, g)
                if z not in seen:
                    seen.add(z)
                    nxt.append(z)
        frontier = nxt
    return seen


def perm_pow(p, k, n):
    out = identity(n)
    for _ in range(k):
        out = comp(p, out)
    return out


def cycle_type(p):
    n = len(p)
    visited = [False] * n
    lengths = []
    for i in range(n):
        if not visited[i]:
            j = i
            length = 0
            while not visited[j]:
                visited[j] = True
                j = p[j]
                length += 1
            lengths.append(length)
    return tuple(sorted(lengths))


def conjugate_by(p, h):
    return comp(comp(h, p), inv(h))


def are_conjugate(p, q, n):
    for h in itertools.permutations(range(n)):
        if conjugate_by(p, h) == q:
            return True
    return False


# Four-state action pair R and S.
reg_a = (1, 0, 3, 2)
reg_b = (2, 3, 0, 1)
split_a = (1, 0, 2, 3)
split_b = (0, 1, 3, 2)

id4 = identity(4)

relations_ok = (
    comp(reg_a, reg_a) == id4
    and comp(reg_b, reg_b) == id4
    and comp(reg_a, reg_b) == comp(reg_b, reg_a)
    and comp(split_a, split_a) == id4
    and comp(split_b, split_b) == id4
    and comp(split_a, split_b) == comp(split_b, split_a)
)

nonzero_ok = (
    not is_identity(reg_a)
    and not is_identity(reg_b)
    and not is_identity(comp(reg_a, reg_b))
    and not is_identity(split_a)
    and not is_identity(split_b)
    and not is_identity(comp(split_a, split_b))
)

groups_ok = (
    len(generated_group((reg_a, reg_b), 4)) == 4
    and len(generated_group((split_a, split_b), 4)) == 4
)

word_ok = True
for length in range(0, 11):
    for word in itertools.product((0, 1), repeat=length):
        pr = id4
        ps = id4
        for symbol in word:
            if symbol == 0:
                pr = comp(reg_a, pr)
                ps = comp(split_a, ps)
            else:
                pr = comp(reg_b, pr)
                ps = comp(split_b, ps)
        if is_identity(pr) != is_identity(ps):
            word_ok = False

q_r = (0, 0)
q_s = (0, 0)
dur_r = (1, 1)
dur_s = (1, 1)
records_ok = (q_r == q_s and dur_r == dur_s)

ok1 = relations_ok and nonzero_ok and groups_ok and word_ok and records_ok

# Exhaustive non-conjugacy in S_4.
ct_reg_a = cycle_type(reg_a)
ct_split_a = cycle_type(split_a)
ok2 = (
    ct_reg_a != ct_split_a
    and not are_conjugate(reg_a, split_a, 4)
    and not are_conjugate(reg_b, split_b, 4)
)

# Coordinate-exchange factor ambiguity.
tau1 = (1, 0, 3, 2)
tau2 = (2, 3, 0, 1)
diagonal = comp(tau1, tau2)
swap_coordinates = (0, 2, 1, 3)
swap_inv = inv(swap_coordinates)
ok3 = (
    conjugate_by(tau1, swap_coordinates) == tau2
    and conjugate_by(diagonal, swap_coordinates) == diagonal
    and comp(swap_coordinates, swap_inv) == id4
)

# Z/3 scalar-channel versus state-channel profile, plus idle fourth state.
pi3 = (1, 2, 0)
pi3_sq = comp(pi3, pi3)
id3 = identity(3)
residue_table = {id3: 0, pi3: 1, pi3_sq: 2}

ok4 = True
for k in range(9):
    pk = perm_pow(pi3, k, 3)
    if pk not in residue_table or residue_table[pk] != k % 3:
        ok4 = False

pi4 = (1, 2, 0, 3)
for k in range(9):
    zero3 = is_identity(perm_pow(pi3, k, 3))
    zero4 = is_identity(perm_pow(pi4, k, 4))
    if zero3 != zero4:
        ok4 = False

# Refutation: same Q/durations/identity residuals do not force conjugacy.
ok5 = word_ok and records_ok and (not are_conjugate(reg_a, split_a, 4))

# Negative control: identity alone does not separate, cycle type does.
identity_separates = (is_identity(reg_a) != is_identity(split_a))
cycle_separates = (cycle_type(reg_a) != cycle_type(split_a))
ok10 = (not identity_separates) and cycle_separates

results = [
    ("RW-037.C-1", ok1),
    ("RW-037.C-2", ok2),
    ("RW-037.C-3", ok3),
    ("RW-037.C-4", ok4),
    ("RW-037.C-5", ok5),
    ("RW-037.C-10", ok10),
]

for claim_id, ok in results:
    if ok:
        print("CHECK " + claim_id + ": PASS")
    else:
        print("CHECK " + claim_id + ": FAIL")

if not all(ok for _, ok in results):
    sys.exit(1)
```

```json
{
  "walk": "RW-037",
  "demand": "D-RW37: on finite state-carrying comparison networks, decide whether admitted observations give a presentation-invariant distinction between mark-level scalar transport and carrier-state transport; if not, produce finite non-identifiability witnesses. Literal geometric/internal containers are not presupposed.",
  "existing_representation": "Finite marked directed graph with rational/integer scalar edge records, optional nonnegative duration records, finite local state carriers, total edge maps, sequential composition, declared face-boundary residuals, and local bijective re-presentations; no spacetime, fiber, metric, connection, gauge or quantum primitive.",
  "branch_A": {
    "summary": "Use only existing finite permutation enumeration, scalar records, duration records, identity residuals and local-bijection conjugacy. Preserve relative invariants and exhibit the four-state R/S nonconjugacy witness plus coordinate-exchange and Z/3 storage-location witnesses.",
    "succeeds": "yes",
    "why": "D-RW37 explicitly permits a non-identifiability certificate when no presentation-invariant split exists. Existing operations produce such finite certificates without adding structure."
  },
  "branch_B": {
    "lost_distinction": "Identity-only and even scalar/state-typed observations do not canonically record how an isomorphic factor is allocated between scalar records and carrier maps, nor which product factor would deserve the label geometric rather than internal.",
    "separating_witness": {
      "s": "Single-loop presentation with scalar record c=1 reduced mod 3 and trivial singleton state.",
      "t": "Single-loop presentation with scalar record c=0 and a 3-cycle state permutation.",
      "q_equal": "Under Z/3-valued loop evaluation both send k traversals to k mod 3 and have identical zero/trivial set k congruent 0 mod 3.",
      "demand_differs": "None under any admitted observation; only the proposed unlicensed storage/factor tag differs."
    },
    "structure": "Tagged product carriers X_v = B_v x I_v with edge pairs (beta_e,g_e), factor-preserving local bijections, and a channel tag declaring B_v mark-level/geometric and I_v internal.",
    "comparison_maps": "Forgetful maps to scalar sums and identity residuals, plus factor-preserving local bijections; unrestricted coordinate exchanges are excluded only by the proposed tag.",
    "preserved_demands": [
      "RW-031 through RW-034 state/path separation demands",
      "RW-035 local-bijection identity and image invariants",
      "RW-036 nonnegative duration route-minimum records"
    ],
    "newly_satisfied_demands": [
      "A tagged report of which factor is mark-level/geometric and which is internal"
    ],
    "assumptions": [
      "Every carrier admits a nontrivial product decomposition",
      "One factor is privileged as geometric/mark-level",
      "The factor tag is operationally observable rather than supplied by stipulation"
    ],
    "information_lost": "Projection to identity residuals discards conjugacy and orbit structure; forcing a product split discards indecomposable and trivial-factor carriers; the privileged tag hides factor-swap ambiguity.",
    "succeeds": "no"
  },
  "preferred_branch": "A",
  "preferred_reason": "Branch A uses only admitted finite operations, preserves every inherited demand and supplies finite non-identifiability certificates. Branch B's only separating difference is a stipulated storage/factor tag rejected by AB-FAKE-ESCAPE and AB-IMPORT.",
  "seats_invoked": [
    {
      "seat": "Polina",
      "finding": "Rejected primitive geometric/internal containers and reframed the issue as mark-level scalar versus carrier-state transport."
    },
    {
      "seat": "Begemot",
      "finding": "Generated the R/S permutation pair, coordinate-exchange ambiguity and scalar-versus-state Z/3 storage witness."
    },
    {
      "seat": "Annushka",
      "finding": "Supplied the four-state cycle-type counterexample and the identity-only negative control."
    },
    {
      "seat": "Koroviev",
      "finding": "Found no necessity argument for a product split or privileged factor."
    },
    {
      "seat": "Pilate",
      "finding": "Detected the fake escape consisting solely of relocating an isomorphic factor between channels."
    },
    {
      "seat": "Margarita",
      "finding": "Kept both branches and declined to claim global minimality of the four-state witness."
    },
    {
      "seat": "Yeshua",
      "finding": "Observed that coordinate interchange preserves existing invariants without adding structure."
    },
    {
      "seat": "Master",
      "finding": "Restricted claims to finite permutation identities and explicit observation signatures."
    },
    {
      "seat": "Jeremy",
      "finding": "Provided executable finite checks including exhaustive conjugation in the symmetric group on four points."
    },
    {
      "seat": "Aphranius",
      "finding": "Recorded that host execution, not the proposal, supplies any receipt."
    },
    {
      "seat": "Levy Matvei",
      "finding": "Preserved provenance and left inherited unresolved c1..c8/E data unchanged."
    }
  ],
  "claims": [
    {
      "id": "RW-037.RW037.C-1",
      "status": "CHECKED",
      "text": "The four-state R/S generator pairs satisfy the displayed commutation and involution relations, generate four elements, agree on identity/nonidentity for every word, and have identical scalar and duration records.",
      "checker_covers": true
    },
    {
      "id": "RW-037.RW037.C-2",
      "status": "CHECKED",
      "text": "The generators r_a and s_a have different cycle types, and exhaustive conjugation over all 24 permutations of four points shows no local bijection carries r_a to s_a.",
      "checker_covers": true
    },
    {
      "id": "RW-037.RW037.C-3",
      "status": "CHECKED",
      "text": "Coordinate exchange interchanges the two binary translation factors while fixing their diagonal product, so a single diagonal-loop observation cannot identify a favored factor.",
      "checker_covers": true
    },
    {
      "id": "RW-037.RW037.C-4",
      "status": "CHECKED",
      "text": "The Z/3-valued loop evaluation can be stored either in a scalar record reduced mod 3 or in a state 3-cycle; adding an idle fourth state preserves loop-power identity while changing carrier cardinality.",
      "checker_covers": true
    },
    {
      "id": "RW-037.RW037.C-5",
      "status": "REFUTED",
      "text": "Identity/nonidentity residuals together with scalar records and durations determine the local-bijection conjugacy class of the loop action.",
      "checker_covers": true
    },
    {
      "id": "RW-037.RW037.C-6",
      "status": "PROVED",
      "text": "The constructions supply no metric, spacetime, connection, curvature, gauge group or quantum structure.",
      "checker_covers": false
    },
    {
      "id": "RW-037.RW037.C-7",
      "status": "PROVED",
      "text": "No inherited demand through RW-036 names or separates a derived geometric factor from an internal factor; the demonstrated distinctions are relative scalar/state, constancy and identity/conjugacy distinctions.",
      "checker_covers": false
    },
    {
      "id": "RW-037.RW037.C-8",
      "status": "ASSUMED",
      "text": "Finite carriers, total edge maps, local-bijective re-presentation semantics, scalar records and nonnegative durations are supplied definitions inherited from RW-031 through RW-036.",
      "checker_covers": false
    },
    {
      "id": "RW-037.RW037.C-9",
      "status": "OPEN",
      "text": "A future operational interface demand may license a narrow separation; none is then available and global minimality of the four-state countermodel remains unproved.",
      "checker_covers": false
    },
    {
      "id": "RW-037.RW037.C-10",
      "status": "CHECKED",
      "text": "Negative control: identity/nonidentity alone does not separate r_a from s_a because both are nonidentity, while cycle data does separate them.",
      "checker_covers": true
    }
  ],
  "imports_declared": [
    "Finite state carriers, total edge maps and local-bijective presentation semantics from RW-031 through RW-036",
    "Scalar Q records and nonnegative duration records from the inherited representation",
    "Finite permutation and cycle-type facts used by the checker"
  ],
  "operads": [
    {
      "name": "OP-COUNTERMODEL",
      "scope": "Four-state R/S nonconjugacy and coordinate-exchange examples",
      "evidence": "RW037.C-1, RW037.C-2, RW037.C-3",
      "open_obligations": "Global minimality over smaller carriers not proved"
    },
    {
      "name": "OP-FORGET",
      "scope": "Forgetting channel tags and conjugacy data when projecting to identity residuals",
      "evidence": "RW037.C-5 and Branch B comparison",
      "open_obligations": "Determine whether a future admitted observation survives the projection"
    },
    {
      "name": "OP-EXHAUST",
      "scope": "All 24 permutations on four points and words bounded to length 10, backed by verified commutation/involution reduction",
      "evidence": "Checker claims RW037.C-1 and RW037.C-2",
      "open_obligations": "Bounded enumeration is not universal impossibility outside the stated reduction"
    }
  ],
  "antibodies": [
    {
      "name": "AB-IMPORT",
      "scope": "Rejects unlicensed geometric spacetime or internal-fiber containers",
      "evidence": "RW037.C-6 and RW037.C-7",
      "open_obligations": "Future interface demand could license a narrower distinction"
    },
    {
      "name": "AB-FAKE-ESCAPE",
      "scope": "Rejects the scalar-versus-3-cycle storage-tag proposal as having no admitted demand difference",
      "evidence": "Branch B separating_witness and RW037.C-4",
      "open_obligations": "None within this walk"
    },
    {
      "name": "AB-UNDERDETERMINATION",
      "scope": "Records inequivalent four-state actions with identical identity-residual observations",
      "evidence": "RW037.C-1 and RW037.C-2",
      "open_obligations": "Stronger conjugacy observations separate this pair but do not name geometry"
    },
    {
      "name": "AB-NECESSITY",
      "scope": "Blocks necessity claims for a product carrier or privileged factor",
      "evidence": "Coordinate-exchange witness RW037.C-3",
      "open_obligations": "None within this walk"
    }
  ],
  "residuals": [
    "Literal geometric versus internal transport is not defined in the inherited calculus.",
    "Global minimality of the four-state nonconjugacy witness is open.",
    "Full conjugacy observations separate the R/S pair but still do not identify a geometric factor.",
    "A future interface-behavior demand may or may not license a narrow carrier-state separation.",
    "Noninvertible endomaps and basepoint-independent conjugacy retain the open RW-034 issues.",
    "Host receipt is pending; Lean was not executed.",
    "Inherited c1..c8/E data remain unresolved."
  ],
  "next_frontier": "Search for a finite interface-behavior demand invariant under local bijections and under carrier enlargement or quotienting, without importing spacetime or a fiber. If no such demand can be witnessed, retain storage/channel underdetermination rather than declaring geometric/internal separation.",
  "ledger_line": "RW-037 [A_suffices; host pending]: no invoked demand separates geometric from internal transport. Two order-4 exponent-2 actions on 4 states agree on Q, durations and all word identity residuals but differ in cycle type; coordinate swap hides factor tags. Z/3 loop evaluation can sit in Q mod3 or a 3-cycle state map. No geometry/gauge; future interface demand OPEN."
}
```