# A counterexample to the uniform approximate-triple collision floor

**Statement.** There are three orthonormal bases $T=(R,H,K)$ of $\mathbb C^6$ and a unit vector $v$ such that the largest of the 108 absolute cross-probability discrepancies within $T$ is $14/591<1/40$, yet $C_T(v)=37454688212/220178010375<409/2400$.

**Holds on (terms).** Bases are ordered by columns, numbered from zero. For a fixed triple, the task is to minimize the mean collision probability over unit pure states. With $p_{rj}(x)=|\langle b_{r,j},x\rangle|^2$, the cost is $C_T(x)=\frac13\sum_{r,j}p_{rj}(x)^2$ and its minimum is $m(T)$. Each state has 18 readings. The triple has three transitions of 36 entries each.

**Discharges / extends.** Evaluating one state gives $m(T)\le C_T(v)$. This example refutes every uniform lower bound $m(T)\ge L$ with $L>409/2400$ on triples in the $1/40$ band. The conditional agreement lemma still applies whenever a lower bound on $C_T(x)$ is supplied for the state in question. [MUB-04](../paper/paper_claim_ledger.md#mub-04--a-tolerance-for-a-prospective-fourth-ray)

**Counterexamples / excluded scope.** The countermodel obstructs extending the exact-triple floor to all triples in that band. It supplies three bases and one state. In fact $p_{0,1}(v)=29/205$, with discrepancy $31/1230>1/40$. Thus the low collision cost is compatible with an individual reading outside the band. The fourth-basis question at $1/40$ remains open. A smaller uniform gap follows on imported symmetry and single-ray terms. [Remaining four-basis obligation](what_remains.md#the-fourth-basis-obligation)

**Lean / Rust / receipt pointers.** The replay below uses exact Rust arithmetic. The existing Lean lemma takes the floor as a hypothesis. The starting triple is the $\alpha=1$ boundary example from the deposited family. Only its displayed matrices are needed here. [Rust verifier](../implementation/code/rust/approximate_triple_floor.rs) · [Lean agreement lemma](../implementation/lean4/AgreementMargin.lean) · [Family and source credits](https://github.com/dbccpage/omega_codex/blob/f69dc2db5da356c757319a773618d48211a07051/atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper.md#L246-L273)

## Matrices and state

Write $\omega=(-1+i\sqrt3)/2$, $F_{jk}=\omega^{jk}$ for $0\le j,k<3$, and $\operatorname{circ}(a)_{jk}=a_{(k-j)\bmod 3}$. Put

$$
A=\operatorname{circ}(1,1,-i),\quad D=\operatorname{circ}(1,1,-1),\quad
P=\operatorname{diag}\!\left(\frac{-1+2i}{\sqrt5},
\frac{(1+i)\omega^2}{\sqrt2},\frac{(1+i)\omega}{\sqrt2}\right).
$$

$$
H=\frac1{\sqrt6}\begin{pmatrix}A&D\\D^*&-A^*\end{pmatrix},\qquad
K=\frac1{\sqrt6}\begin{pmatrix}F&F\\FP&-FP\end{pmatrix}.
$$

In the coordinate basis replace columns 2 and 3 by $(14e_2+e_3)/\sqrt{197}$ and $(-e_2+14e_3)/\sqrt{197}$ to obtain $R$. Take

$$
v=\frac1{\sqrt{205}}(-1+6i,-5+2i,5+4i,-2-4i,5+4i,1-6i)^{\mathsf T}.
$$

The verifier checks the Gram matrices and exact unbiasedness of $(I,H,K)$. Every column of $H$ or $K$ has entries $z,w$ of modulus $1/\sqrt6$ in positions 2 and 3. The rotation changes either corresponding probability by at most $28|\operatorname{Re}(\bar z w)|/197\le 14/591$. The replay checks all 108 entries and verifies attainment of that maximum. More generally, replace $(14,1)$ by real $(c,s)\ne(0,0)$ in the same rotation, normalizing by $\sqrt{c^2+s^2}$. The probability shift for entries $z,w$ in rows 2 and 3 is $\pm2cs\,\operatorname{Re}(\bar z w)/(c^2+s^2)$ because $|z|=|w|=1/\sqrt6$. Column zero of $H$ has $z=w=1/\sqrt6$. Hence the maximum internal discrepancy is exactly $|cs|/[3(c^2+s^2)]$. The collision sums below use the particular rotation $(14,1)$.

| Basis | Exact collision sum $\sum_j p_{rj}(v)^2$ |
| --- | --- |
| $R$ | $55964329/326189645$ |
| $H$ | $129563/756450$ |
| $K$ | $211157/1260750$ |

Averaging the three rows gives $409/2400-C_T(v)=2154060461/7045696332000>0$.

## Reproduce from the repository root

```sh
cargo run --locked --offline --manifest-path atlas/papers/006_quantum_mechanics_and_gravity/006_mub/implementation/code/Cargo.toml --bin verify_approximate_triple_floor
```

The normalized overlap is computed by taking the squared modulus of the inner product of the column numerators and dividing by their two squared norms. The field $\mathbb Q(\zeta_{120})$ represents the phases exactly. Squaring each real discrepancy gives a rational number for these matrices, so the maximum comparison uses rational ordering throughout.
