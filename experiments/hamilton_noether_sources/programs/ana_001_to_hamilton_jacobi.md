# U0 to Hamilton–Jacobi

program_id: hamilton-jacobi
role: program

This is a reading line over the folder as it stands. It does not edit the historical notes, and it does not add a Hamilton–Jacobi identity the notes do not already state.

## Start

The U0 comparison in [virtual work from primitive difference](../ana_001_to_dynamics/virtual_work_from_difference.md) is two maps, D: X → X → R and Z: R → Prop. They test whether a comparison registers as zero: N(x, y) := Z(D(x, y)), and A(x, y) := ¬N(x, y). The note's opening says that once one also specifies what varies, what is held fixed, and how a variation gives a signed scalar response, the same terms support two Hamilton–Jacobi forms. One composes attained finite costs. The other differentiates the action of a smooth family of trajectories.

The source reading named in that note uses the two archives at checkout `390666474738618844c1e81340a08f6ebf44ee05`. Genesis §§1–2, as cited there, distinguish a missing input, an empty word, a mark, and a supplied carrier, and record the comparison, zero predicate, and equivalence terms used for a report quotient. See [Genesis §§1–2](../../../atlas/papers/000_genesis/paper.md).

## Steps

1. Keep the zero test from §1. Supply N(x, x) for every x. For a base x and an allowed family v ↦ x_v, AllNull(x) holds exactly when Z(D(x, x_v)) for every allowed v. A report that keeps only the zero verdict does not recover a sign: with D(x, y) = y − x and Z(r) ⟺ r = 0, the changes from 0 to 1 and from 0 to −1 share a zero verdict and have opposite residuals.

2. Pass to attained cost on a time-layered comparison system (§3). Let S_k(x) be an attained least action among allowed histories from a supplied start to x at layer k, and let K_k(x, y) be the cost of an allowed edge. The finite least-cost edge-append recurrence is

$$
S_{k+1}(y)=\min_{x:\,x\to y}\big(S_k(x)+K_k(x,y)\big),
$$

with the minimum over reachable allowed predecessors. The note calls this the finite optimal-action form of Hamilton–Jacobi. Any allowed history splits into a prefix and a last edge. Replacing the prefix by a least-cost representative can only lower the sum, and an attaining prefix concatenated with an attaining last edge meets that bound. The report handed forward is the least cost at the predecessor together with the state needed to test the next edge. A particular minimizing history need not be retained to compute the next value. A path witness can be retained separately.

3. On the smooth unforced terms of §4, pass to endpoint comparison (§5). From a fixed initial event (a, q_0), suppose one smooth branch of stationary paths reaches each nearby terminal event (t, x) with t > a. Define S(t, x) as the action along that branch. The note's differential of this endpoint report is dS = p(t) · dx − H(t, x, p(t)) dt, and therefore the continuous endpoint equation

$$
\partial_t S+H(t,x,\nabla_x S)=0 .
$$

A terminal change (δt, δx) leaves the boundary expression δS = p(t) · δx − H(t) δt after the interior first variation drops on a stationary path. Conversely, on a smooth solution S, p = ∇_x S and ẋ = H_p, differentiating the endpoint equation in x and applying the chain rule gives ṗ = −H_x, and along the characteristic Ṡ = p · ẋ − H.

4. The note's one-step comparison with §3 stays on paper. For a compact fixed velocity set V, a C^1 function S, and a one-step cost h L(t, x, v) + o(h), a Bellman update that reproduces S(t, x) to o(h) yields S_t + sup_{v ∈ V}(∇S · v − L(t, x, v)) = 0. Where the velocity selected by the smooth Legendre branch attains the supremum, that restricted Hamiltonian agrees with the one in §4. The calculation checks the sign and the local equation of the finite update.

The equations of motion, the picture-sheet Hamiltonian flow, and the Noether example are the dynamics program. This line is the action equation.

## Terms

Parties to the finite recurrence agree on these terms from §3. The task is to minimize the cost of reaching y at layer k + 1. The comparison class is all allowed histories from the given start with that endpoint and time label. Cost is the sum of edge costs. Edge legality and incremental cost depend on information retained at the predecessor, and histories to x extend by any allowed edge x → y. The inner and outer minima are attained. These terms hold for a finite layered graph with finitely many histories and at least one allowed history to the requested endpoint. An unreachable endpoint can stay outside the value's domain.

Parties to the continuous endpoint equation agree on the unforced smooth terms and the local Legendre inversion of §4: an open real coordinate domain, L ∈ C^2, a C^2 path, and a local smooth solution v = v(t, q, p) of p = L_v. Paths are smooth in the terminal data and in the running time, enough to differentiate the moving-endpoint integral. The selected branch gives a single action value. The characteristic calculation uses S ∈ C^2.

## Checked and paper

The continuous endpoint equation is a paper derivation. The moving-endpoint calculation, the characteristic equations, and the one-step consistency calculation are on paper. The note says no physical trial of a force or virtual displacement was performed.

The finite least-cost edge-append recurrence is the part the note says Lean checks. Lean proves `best_append` for integer costs and arbitrary indexed history types with attained witnesses. That check lower-bounds every eligible continuation and produces an attaining continuation. The file is [VirtualWork.lean](../../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean). The note's reproduce-the-finite-checks paragraph names the pinned Lean 4.33.0 toolchain and twelve public theorems in that file. This program does not rerun that check and does not call the continuous form Lean-proved.

## Counterexamples

A report that drops an extension test is blocked. Two prefixes give the same report x with costs 0 and 1, but only the second permits the edge to y of cost 0. Keeping the report and its least cost 0 predicts total 0 while every allowed full history costs 1. The note's repair is to refine the report so that it preserves the extension test, or to retain the relevant history.

A non-differentiable pointwise minimum is blocked. A stationary branch may fail to minimize, so the least-cost recurrence and the stationary endpoint action in §5 require different selection terms. Distinct stationary paths can reach the same endpoint with different momenta and actions. If two smooth action branches agree at an endpoint and have distinct gradients there, their pointwise minimum fails to be differentiable where they exchange order. Existence of a globally smooth branch, convergence of the finite updates, and an interpretation of non-smooth solutions remain open in the note.

## Bound

This program does not derive Born probabilities, Everett's interpretation, Bell correlations, or physical laws from marks alone.

That sentence is the package bound in [the folder README](../archive/README.md). The historical sentence in [start_here.md](../archive/start_here.md) stays in place: the v5 work sits outside the shared repository, and the supplied papers were not edited. This program is new text beside that package.

## Sources

- [virtual_work_from_difference.md](../ana_001_to_dynamics/virtual_work_from_difference.md), opening and §§1, 3, and 5
- [VirtualWork.lean](../../../fm/lean/Math/MathematicalPhysics/VirtualWork.lean), cited finite check
- [Genesis paper §§1–2](../../../atlas/papers/000_genesis/paper.md), as cited by the virtual-work note
