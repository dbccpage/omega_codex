# Finite quantum reasoning under an authority-null envelope

*Repository edition, 7 December 2026*

This note specifies four finite-dimensional constructions that can sit in one deliberation record: a pooled density operator, a graph Laplacian built from Hermitian tripotent rewrites, a maximum-entropy readout with a ridge observable, and a seeded measurement. Every construction named here returns an envelope whose authority effect is `none`. A numerical score, a fidelity, or a measurement receipt is not a kernel certificate.

The source specification mixed definitions, standard facts, and an uncompiled Mathlib Lean sketch, and it called the whole mixture verified. This edition separates those layers. A claim is a definition, a written identity, a Core Lean `v4.33.0` theorem (`import Init` only, zero Mathlib), a finite rational example, a standard fact used without proof, or an open obligation. The [claim ledger](paper_claim_ledger.md) is the index. The [change log](paper_change_log.md) records what changed from the 7 December source note. The longer filed notes and the archived uncompiled Mathlib sketch are listed in [docs](docs/README.md).

Nothing here is a claim about laboratory quantum hardware. The matrices are classical data. Dimension bounds such as $D \le 16$, $D = 2^m$, bond dimension $\chi$, and $D = 1024$ are instantiation choices from the source note, not theorems.

<a id="density"></a>

## 1. Pooled states

Let $\mathcal{H} \cong \mathbb{C}^D$ with $D$ finite. An ensemble of $K$ normalized vectors $\lvert \psi_a \rangle$ and convex weights $p_a \ge 0$, $\sum_a p_a = 1$, defines

$$\rho = \sum_{a=1}^{K} p_a \lvert \psi_a \rangle \langle \psi_a \rvert.$$

The density operators are the matrices satisfying $\rho = \rho^\dagger$, $\rho \succeq 0$, and $\operatorname{Tr}(\rho) = 1$. That set is written $\mathcal{D}(\mathcal{H})$. The formula above lands in $\mathcal{D}(\mathcal{H})$ because it is a convex combination of pure states. [QR01](paper_claim_ledger.md#qr01)

Write $\lambda_i$ for the eigenvalues of $\rho$, counted with multiplicity, and adopt $0 \log 0 = 0$. The von Neumann entropy is

$$S(\rho) = -\operatorname{Tr}(\rho \log \rho) = -\sum_{i=1}^{D} \lambda_i \log \lambda_i.$$

Then $S(\rho) \in [0, \log D]$. For a density operator, $S(\rho) = 0$ if and only if $\operatorname{Tr}(\rho^2) = 1$, which is the pure-state case. This edition uses that characterization and does not reprove it. [QR02](paper_claim_ledger.md#qr02)

Uhlmann fidelity is

$$F(\rho, \sigma) = \Bigl(\operatorname{Tr} \sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}}\Bigr)^2.$$

The source note requires $F(\rho, \sigma) \in [0, 1]$, $F(\rho, \rho) = 1$, symmetry, and $F(\lvert \psi \rangle\langle \psi \rvert, \lvert \phi \rangle\langle \phi \rvert) = \lvert \langle \psi \vert \phi \rangle \rvert^2$. Those are the standard properties. They are not proved in this folder. [QR03](paper_claim_ledger.md#qr03)

The quantum Jensen–Shannon divergence is the definition

$$D_{\mathrm{JS}}(\rho \,\Vert\, \sigma) = S\bigl(\tfrac12(\rho+\sigma)\bigr) - \tfrac12\bigl(S(\rho)+S(\sigma)\bigr),$$

and the note writes $d_{\mathrm{JS}} = \sqrt{D_{\mathrm{JS}}}$. Whether $d_{\mathrm{JS}}$ is a metric is not proved here. [QR04](paper_claim_ledger.md#qr04)

Along a discrete trajectory $t \mapsto \rho_t$, the source declares a speed $v_Q(t) = \sqrt{\mathcal{F}_Q(\rho_t, \dot\rho_t)}$ and a threshold $\theta_{\mathrm{crit}} = 2$. Crossing the threshold is defined to select the action `triggerSocraticElenchus` rather than `nominal`. Two cautions belong in the statement. First, $2$ is a parameter, not a derived constant. Second, the Bures line element is often written $\tfrac14 \mathcal{F}_Q\, dt^2$, so equating $\sqrt{\mathcal{F}_Q}$ with a unique geometric speed is a convention of this note. The action is diagnostic. It does not certify a kernel. [QR05](paper_claim_ledger.md#qr05)

<a id="orbits"></a>

## 2. Hermitian rewrites and orbit states

Let $r$ be a square matrix over $\mathbb{C}$. Call it tripotent when $r^3 = r$. Matrix multiplication gives the identity

$$(r^2 - r)^2 = 2(r^2 - r)$$

whenever $r^3 = r$. Indeed $r^4 = r \cdot r^3 = r^2$, so

$$(r^2 - r)^2 = r^4 - 2r^3 + r^2 = r^2 - 2r + r^2 = 2(r^2 - r).$$

If in addition $r = r^\dagger$, then $L_r = r^2 - r$ is Hermitian and

$$L_r = \tfrac12 L_r^\dagger L_r,$$

so $L_r$ is positive semidefinite. [QR06](paper_claim_ledger.md#qr06)

One family meets the hypotheses. On a basis, the swap of two distinct basis vectors is Hermitian, agrees with Pauli $X$ on that plane, and is zero elsewhere. Then $r^3 = r$, and $L_r$ is the combinatorial Laplacian of that single undirected edge. In dimension $4$, with the edge on the first two basis vectors, the eigenvalues of $L_r$ are $2, 0, 0, 0$. The rational check computes those four images. [QR07](paper_claim_ledger.md#qr07)

The source lifts each length-preserving invertible rewrite to an operator of this kind and sums them:

$$\hat L_S = \sum_l (\hat r_l^2 - \hat r_l).$$

That sum is the combinatorial graph Laplacian when each $\hat r_l$ is the swap of one undirected edge and each edge appears once. Under that hypothesis the quadratic form is the Dirichlet energy of the graph,

$$E_D(\psi) = \langle \psi \vert \hat L_S \vert \psi \rangle = \sum_{(\omega,\omega') \in E} \lvert \psi(\omega) - \psi(\omega') \rvert^2,$$

and $E_D(\psi) = 0$ if and only if $\psi$ is constant on each connected component. The zero modes are therefore spanned by the uniform states of those components, once each component vector is normalized. This is the usual spectral fact for a combinatorial Laplacian. It is not a Lean proof in this edition. The path on three vertices is the finite example: the all-ones vector is a zero mode, and the vector $(1,0,0)$ has positive energy. [QR08](paper_claim_ledger.md#qr08)

<a id="overlap"></a>

## 3. Overlap, equivalence, and counting

Let $X$ and $Y$ be nonempty subsets of a finite set of size $N$, and let $\lvert X \rangle$, $\lvert Y \rangle$ be their normalized uniform vectors. Then

$$\lvert \langle X \vert Y \rangle \rvert^2 = \frac{\lvert X \cap Y \rvert^2}{\lvert X \rvert \,\lvert Y \rvert}.$$

If $X$ and $Y$ are classes of one equivalence relation, they are equal or disjoint, so the squared overlap is $1$ or $0$. For one rewrite system whose connected components are the equivalence classes, the overlap of two normalized orbit states therefore decides whether the two seeds lie in the same class. The source called this the word problem for that uniform encoding. The $0/1$ alternative uses the partition. It is not a claim about two unrelated subsets, and it is not a claim about approximate tensor-network contraction. [QR09](paper_claim_ledger.md#qr09)

Let $\lvert \mathrm{All} \rangle = N^{-1/2} \sum_i \lvert i \rangle$. For the uniform state of a class $X$,

$$\lvert X \rvert = N \,\lvert \langle \mathrm{All} \vert X \rangle \rvert^2.$$

That is the counting identity in the source. The check evaluates it on a $3$-element set with a $2$-element class. [QR10](paper_claim_ledger.md#qr10)

Predicate filtering by an ancilla and postselection, and any contraction cost $O(L \chi^3)$, are left as descriptions from the source. This edition establishes no runtime bound. [QR11](paper_claim_ledger.md#qr11)

<a id="eqcm"></a>

## 4. The extreme readout

The extreme-quantum-cognition layer is the Romeo–Settino construction as used by the source note, restricted to what this edition can state exactly. There are $m$ coordinates $z_k$ with $\lvert z_k \rvert \le 1$. The source often takes each $z_k$ in $\{-\Delta, +\Delta\}$ for some $\Delta \in (0, 1]$.

Maximizing $S(\rho)$ subject only to $\operatorname{Tr}(\rho\, \sigma_z^{(k)}) = z_k$ has the product Gibbs state

$$\rho_0(z) = \bigotimes_{k=1}^{m} \tfrac12 \bigl(I + z_k \sigma_z^{(k)}\bigr)$$

as its Jaynes solution. For one qubit and $z = 1/2$, the diagonal entries are $3/4$ and $1/4$, they sum to $1$, and their difference is $z$. The uniqueness argument is not reproduced here. [QR12](paper_claim_ledger.md#qr12)

The source then evolves $\rho_0(z)$ by a unitary $e^{-i H(z) \tau}$ whose generator is $H_0 + H_I(z)$, with $H_0$ Hermitian and $H_I(z)$ Hermitian. The evolved state is called $\rho(z;\tau)$. No particular $H_0$ is selected in this edition, and no non-integrable spin chain is diagonalized.

Fix Hermitian observables $Q_1, \ldots, Q_M$ and weights $w \in \mathbb{R}^M$. Set $O_w = \sum_k w_k Q_k$ and

$$y(z) = \operatorname{Tr}\bigl(\rho(z;\tau)\, O_w\bigr).$$

If each $Q_k$ is Hermitian then so is $O_w$, and $y(z)$ is real and lies between the extreme eigenvalues of $O_w$. If the $Q_k$ are a Pauli basis normalized so that $\operatorname{Tr}(Q_k Q_{k'}) = 2^m \delta_{kk'}$, with $Q_M$ the identity, the source writes the spectral mean as the identity coefficient and the spectral variance as $\sum_{k \ne M} w_k^2$. That variance formula is tied to those normalization hypotheses. It is not checked on a general operator family. [QR13](paper_claim_ledger.md#qr13)

Given rows $x(z)$ and targets $t$, the ridge objective with $\lambda > 0$ has the unique minimizer

$$w = (X^\top X + \lambda I)^{-1} X^\top t,$$

because $X^\top X + \lambda I$ is positive definite. The finite example with rows $(1,0)$, $(0,1)$, $(1,1)$, targets $1, 1, 2$, and $\lambda = 1$ has solution $w = (3/4, 3/4)$. [QR14](paper_claim_ledger.md#qr14)

<a id="measurement"></a>

## 5. Measurement, Majorana relations, and unbiased bases

A POVM on the same finite space is a family $\{E_m\}$ of positive semidefinite matrices summing to the identity. The Born weight is $P(m) = \operatorname{Tr}(E_m \rho)$. On the event $P(m) > 0$ the Lüders update is

$$\rho_m = \frac{\sqrt{E_m}\, \rho\, \sqrt{E_m}}{P(m)}.$$

A seed $s$ may be recorded with the outcome so that a later run can replay the same sampling path. The seed makes the sampler a function of $(\rho, \{E_m\}, s)$. It does not remove the Born weights. [QR15](paper_claim_ledger.md#qr15)

A Majorana system, in the sense of this note, is a family of Hermitian matrices $\gamma_i$ satisfying

$$\{\gamma_i, \gamma_j\} = 2\delta_{ij} I.$$

The unitary $U_{ij} = \exp(\pi \gamma_i \gamma_j / 4)$ is then a defined braid candidate. This edition constructs no representation and establishes no topological invariant for it. [QR16](paper_claim_ledger.md#qr16)

Two orthonormal bases are mutually unbiased in dimension $d$ when every cross overlap has square $1/d$. A complete catalog has $d+1$ bases. Complete catalogs are a classical theorem for prime-power $d$. This note neither re-derives that theorem nor exhibits a catalog, and does not decide composite dimensions. In particular it does not assert a complete set in dimension $6$, and it does not assert that no fourth basis exists there. [QR17](paper_claim_ledger.md#qr17)

<a id="firewall"></a>

## 6. The authority envelope

An envelope pairs a payload with an effect. The effects used here are `none` and `kernelCertified`. The sketched constructor `executeSwarmBout` returns effect `none` by its type. The Lean declaration `swarm_never_mints_authority` assumes `eff = .none` and concludes that this `eff` is not `kernelCertified`. The assumption is the content of the conclusion. It does not say that every function one could write returns `none`.

The rational check makes the distinction concrete: one constructor tags `none`, and a second constructor can tag `kernelCertified`. A firewall for a larger program is a theorem about every relevant constructor, or a type that those constructors inhabit. Tagging a single bout is only the first of those. [QR18](paper_claim_ledger.md#qr18)

<a id="record"></a>

## 7. What a bout record contains

A bout record may carry the pooled state, its entropy, one orbit overlap, one readout value, the sign of that value, the trajectory action, and a measurement receipt. The sign is a comparison with zero. It is not an authority effect. The table below names the operator and the status of the claim. It does not say that the row has been verified in general.

| Layer | Operator | Status |
|---|---|---|
| Edge Laplacian | $L_r = r^2 - r$ for a Hermitian tripotent $r$ | Identity [QR06](paper_claim_ledger.md#qr06); one swap checked [QR07](paper_claim_ledger.md#qr07) |
| Orbit encoding | Uniform vector of a component, when each rule is one edge | Standard Laplacian fact; path on three vertices checked [QR08](paper_claim_ledger.md#qr08) |
| Overlap | Squared fidelity of two uniform states | Counting argument; one partition checked [QR09](paper_claim_ledger.md#qr09), [QR10](paper_claim_ledger.md#qr10) |
| Pooling | Convex combination of pure states | Definition [QR01](paper_claim_ledger.md#qr01) |
| Readout | Jaynes product state, unitary evolution, ridge observable | Example checked [QR12](paper_claim_ledger.md#qr12), [QR14](paper_claim_ledger.md#qr14); dynamics not selected |
| Trajectory gate | Compare $v_Q$ with $2$ | Parameter [QR05](paper_claim_ledger.md#qr05) |
| Measurement | Born weight and Lüders update | Definition [QR15](paper_claim_ledger.md#qr15) |
| Envelope | Return effect `none` from one constructor | Type of that constructor, not a global theorem [QR18](paper_claim_ledger.md#qr18) |

<a id="where"></a>

## 8. Where the pieces live

The checked Core Lean `v4.33.0` algebraic module (`import Init` only, `-DwarningAsError=true`, 8 public theorems, zero `sorry`, zero custom axioms) is [lean4/QuantumReasoningCore.lean](lean4/QuantumReasoningCore.lean). The uncompiled Mathlib specification sketch transcribed from the source note is archived beside the filed notes at [docs/quantum_reasoning_mathlib_sketch.lean](docs/quantum_reasoning_mathlib_sketch.lean) (outside Core Lean and Lake). The rational examples are [code/qr_finite.py](code/qr_finite.py), exercised with refusal controls by [code/tests/test_qr_finite.py](code/tests/test_qr_finite.py), and recorded in [evidence/qm_reasoner_verification_receipt.json](evidence/qm_reasoner_verification_receipt.json).

The filed planning notes, the Romeo–Settino note, the Rattacaso–Jaschke–Ballarin–Siloi–Montangero paper, and the internal research report stay beside this edition. Their bibliographic details are in [docs/README.md](docs/README.md).
