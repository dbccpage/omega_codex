# Two-cycle L1 witness

Source: `omega_mathematical_atlas_20260808/worked_examples.md`, section G, and the `epic006_two_cycle` binding in that packet's `execution_receipt.yaml`. Copied 2026-12-06. This instance is not in `code/rust/functional/phi1.rs`.

## G. Degree-1 cochain obstruction: the mutation-killing two-cycle fixture

### Declared carrier

Orient the edges

\[
E=[01,12,02,23,03]
\]

on vertices (V=\{0,1,2,3\}), and let (d_0\alpha) evaluate head minus tail on each edge. The
edge cochain is

\[
\omega=(-2,-2,2,2,-2).
\]

The graph has two independent cycles. This matters: the one-cycle triangle used in Epic 003 cannot
kill the intended L1-versus-L2 mutation.

### Exact L1 primal certificate

Choose the potential

\[
\alpha=(0,-2,-4,-2).
\]

Then

\[
d_0\alpha=(-2,-2,-4,2,-2),\qquad
r=\omega-d_0\alpha=(0,0,6,0,0),
\]

so (Phi_1([\omega])\le6).

### Exact dual certificate

Let

\[
y_\star=(0,0,1,1,-1).
\]

Direct calculation gives (d_0^{\mathsf T}y_\star=0),
(|y_\star|_\infty=1), and

\[
\langle y_\star,\omega\rangle=6.
\]

Weak duality gives (Phi_1\ge6); together with the primal witness,

\[
\boxed{\Phi_1=6}
\]

with exact gap zero. This witness is called `y_star` (or `W_LP`), never (Xi).

### L2 mutation

The reduced-gauge normal equations give

\[
\alpha_{2}=(0,-\tfrac12,-1,-\tfrac12)
\]

and residual

\[
(-\tfrac32,-\tfrac32,3,\tfrac32,-\tfrac32),
\]

whose L1 mass is (9). The raw mass is (10). Therefore the required exact separation is

\[
\Phi_1=6\ne9\ne10.
\]

### Terminal

`COMPUTATIONALLY_DEMONSTRATED_EXACT` on this declared finite carrier. Exactness certifies the LP
instance, not that the graph represents an external problem adequately.

## Machine-readable binding

```yaml
epic006_two_cycle:
  vertices: [0, 1, 2, 3]
  edges: [[0, 1], [1, 2], [0, 2], [2, 3], [0, 3]]
  omega: [-2, -2, 2, 2, -2]
  primal_alpha: [0, -2, -4, -2]
  primal_residual: [0, 0, 6, 0, 0]
  dual_y_star: [0, 0, 1, 1, -1]
  phi_1: 6
  l2_alpha: [0, "-1/2", -1, "-1/2"]
  l2_residual: ["-3/2", "-3/2", 3, "3/2", "-3/2"]
  l2_residual_l1_mass: 9
  raw_l1_mass: 10
  exact_gap: 0
```
