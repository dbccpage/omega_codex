# Finite action, quantum projection, and causal descent

*Companion experiment · working draft*

A five-qubit circuit gives two preparations that agree on every one- and two-qubit density matrix. One preparation has expectation $+1$ for each of five three-qubit observables. The other has expectation zero for all five. We derive the equality of the local reports from the circuit's phase sum, give a second proof with stabilizers, and ask which future measurements can be predicted from such a report. The result is a finite instance of projection obstruction in graph-state theory. [Graph-state theory](https://arxiv.org/abs/quant-ph/0307130) · [Claim ledger](paper_claim_ledger.md)

## 1. From a circuit to a doubled phase sum

The supplied terms are five labelled qubits, a tensor product, the computational basis, the Hadamard and controlled-$Z$ gates, and the order of circuit layers. Number sites from zero. For bits $x,y$, the Hadamard entry is $2^{-1/2}(-1)^{xy}$ and controlled-$Z$ multiplies $\lvert xy\rangle$ by $(-1)^{xy}$. On a simple graph $G$, apply $H$ at each vertex to the all-zero input, then apply controlled-$Z$ on each edge. Write

$$
q_G(x)=\sum_{\{u,v\}\in E}x_ux_v\pmod 2,\qquad
\psi_G(x)=2^{-n/2}(-1)^{q_G(x)}.
$$

Setting $S_G=\pi\hbar q_G$ modulo $2\pi\hbar$ gives $(-1)^{q_G(x)}=\exp(i S_G(x)/\hbar)$. A final layer of Hadamards produces the amplitude $2^{-n}\sum_x(-1)^{q_G(x)+x\cdot y}$ for outcome $y$. The denominator contains one factor $2^{-n/2}$ from each Hadamard layer. The sum is coherent. Changing a relative sign can remove an output even when the intermediate computational-basis probabilities are identical. Boolean circuit path sums have a wider literature. [Dawson et al.](https://arxiv.org/abs/quant-ph/0408129) · [Exact gate and sum comparison](code/tests/test_finite_projection.py)

For a retained region $R$, write $x=(a,z)$ with $z$ the outside word. The partial trace gives

$$
\rho_R(a,b)=\sum_z\psi_G(a,z)\overline{\psi_G(b,z)}
           =2^{-n}\sum_z(-1)^{q_G(a,z)-q_G(b,z)}.
$$

More generally, suppose finitely many histories reach each word and their amplitudes add as $\psi(a,z)=\sum_{\gamma\to(a,z)} c_\gamma e^{iS_\gamma/\hbar}$. Substitution in the partial trace gives

$$
\rho_R(a,b)=\sum_z\sum_{\substack{\gamma\to(a,z)\\ \eta\to(b,z)}}
 c_\gamma\overline{c_\eta}\,e^{i(S_\gamma-S_\eta)/\hbar}.
$$

The two histories in a summand share the same outside word. For complex phases the conjugate amplitude supplies the minus sign in the relative action. On the Boolean phases in this experiment, subtraction and addition coincide modulo two. The circuit gives a finite sum with a specified ordering of operations. Passing to a continuum path integral would require additional limiting data.

## 2. A five-cycle that hides every pair correlation

Let $G=C_5$ with edges $\{j,j+1\}$ modulo five. Compare the pure circuit state $\rho_G$ with $\tau=I_{32}/32$. Let $q_{\leq2}$ retain the complete density matrices of all five singletons and all ten unordered pairs. Define $K_j=Z_{j-1}X_jZ_{j+1}$ and $F_j(\rho)=\operatorname{Tr}(K_j\rho)$.

**Finite phase-obstruction theorem.** For each $j$, the two preparations have identical $q_{\leq2}$ reports, while $F_j(\rho_G)=1$ and $F_j(\tau)=0$. Consequently no function of the report recovers $F_j$ on any state family containing these two preparations. [Lean proof](lean4/FiniteProjection.lean)

**Proof from the action.** Let $A$ be the binary adjacency matrix across the cut, with rows indexed by $R$ and columns by its complement. Terms wholly outside $R$ cancel in the doubled phase. The part depending on $z$ is $(a\mathbin\oplus b)^T A z$. If $a=b$, all $2^{5-|R|}$ summands have sign $+1$, giving diagonal weight $2^{-|R|}$. For an off-diagonal entry, it suffices that the rows of $A$ are independent. Then some outside bit has nonzero coefficient, and flipping it pairs every term with one of opposite sign.

For a singleton the row has its two neighbors. Rotation and reflection reduce pairs to $\{0,1\}$ and $\{0,2\}$. In the first case the two rows have outside supports $\{4\}$ and $\{2\}$. In the second case they have supports $\{1,4\}$ and $\{1,3\}$. Each pair of rows is independent over $\mathbb F_2$. Thus every retained matrix equals $I/2^{|R|}$. Flipping bit $j$ changes $q_G(x)$ by $x_{j-1}+x_{j+1}$ modulo two. The two $Z$ factors of $K_j$ cancel that sign, so the circuit state is fixed by $K_j$. The operator flips bit $j$ and has zero trace, giving $F_j(\tau)=0$.

**Independent stabilizer argument.** The five $K_j$ commute, and their distinct central $X$ sites make the generators independent. The projector is $2^{-5}\prod_j(I+K_j)$. A term survives the trace over the outside precisely when its support is retained. A product indexed by vertices $S$ acts with an $X$ component on $S$ and a $Z$ component on vertices with an odd number of neighbors in $S$. If $|S|\ge3$, its support already has at least three sites. A singleton has its two neighbors as well. For two vertices the cut-row calculation above gives an outside site with an odd neighbor count. Only the identity therefore survives a one- or two-site trace. The independent binary Pauli calculation enumerates all 32 products including their phases. Opening the cycle by removing edge $\{4,0\}$ produces a weight-two stabilizer $X_0Z_1$, and the corresponding pair ceases to be maximally mixed. [Stabilizer calculation](code/finite_projection.py) · [Missing-edge control](code/tests/test_finite_projection.py)

The product of the five one-site marginals is $\Pi(\rho_G)=\tau$. For the single task of predicting $F_j$ on $\{\rho_G,\tau\}$, any real-valued predictor from $q_{\leq2}$ has worst-case absolute error at least $1/2$. Indeed, a predictor must output the same value $t$ on both states. The triangle inequality gives $1\le |t|+|1-t|$, and the constant $1/2$ attains the bound. The earlier Ising-ring paper asks a different question. It varies the full product state and measures maximum error over the observable family $\{K_j,X_j,Z_j\}_j$. Its degree-two result is approximately $0.6823278038$. Its Ising phase convention gives $-1$ for the cycle stabilizer at the specified time. Section 7.8 constructs a cycle cochain by evaluating $\rho-\Pi\rho$ on chosen observables. Here $q_G$ is a polynomial on basis words. Passing from it to that cochain uses the state, a retraction and an evaluation map. [Ising paper, §§7.8–7.9 and Theorem 7.12](../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Source audit](docs/sources.md)

## 3. Which future readouts descend?

For an initial report $q:X\to R$, an allowed intervention $U$ and a final readout $r$, write $T=r\circ U$. On the image of $q$, a function $f$ with $T=f\circ q$ exists exactly when $q(x)=q(y)$ implies $T(x)=T(y)$. The forward implication follows by substituting equal reports. For the converse, assign the common value of $T$ on each reached fiber. The Lean construction takes a representative for each report in the image, together with a proof that the representative produces that report. On a finite enumerated family one can take the first representative of each reached report. The induced map is unique there. [Constructive factorization proof](lean4/FiniteProjection.lean)

For $\Phi_\pm=(|00\rangle\pm|11\rangle)/\sqrt2$, each one-site state is $I/2$, while $\langle XX\rangle=\pm1$. The best possible worst-case absolute error of a real-valued predictor from these one-site reports on these two states is $1$, attained by zero. Apply CNOT and then $H$ on its control, reversing preparation. In site order **control, target**, the outputs are $|00\rangle$ and $|10\rangle$. A final one-site $Z$ readout now distinguishes the initial signs. In the Heisenberg picture, the decoder $D=(H\otimes I)\,\mathrm{CNOT}$ pulls the final $Z$ on the control back to $D^\dagger(Z\otimes I)D=X\otimes X$. This identifies the precise observable the initial one-site report lost. Dephasing the five-cycle in the computational basis likewise removes the three-site signal while preserving its small marginals. A local $Z_0$ phase flip preserves the entire small report and reverses $F_0$. [Bell decoder and dephasing tests](code/tests/test_finite_projection.py)

A classical control isolates what the factorization failure establishes. The uniform distributions on even and odd two-bit parity have identical one-bit marginals. CNOT writes parity on the target and makes it readable locally. The quantum experiment additionally exhibits a sign-dependent continuation of coherent amplitudes, including cancellation in the Walsh sum and the basis change $HXH=Z$. [Classical control and basis tests](code/tests/test_finite_projection.py)

## 4. Causal cuts and the relativistic question

Suppose a finite partial order specifies the allowed operations between two cuts. Disjoint tensor-factor maps commute. Swapping adjacent such operations preserves the composite channel; a sequence of permitted swaps does so by transitivity. The tests swap $X$ on site zero with $H$ on site one, and compare the two orders of $X$ and $H$ on the same site. Order independence of a physical circuit and sufficiency of its projected reports are separate conditions. Even a fixed Bell decoder can fail the latter.

Tomonaga's hypersurface formulation assigns evolution to local deformations of a spacelike surface. In the local interaction setting, commutation at spacelike separation is an integrability condition. The finite swap calculation illustrates the consistency question for a supplied ordering. An extension to a relativistic field theory would have to supply a net of local observable algebras, restriction of states to those algebras, a class of interventions and their compatibility across cuts. For a local algebra $\mathcal A(R)$, an initial report could be the restricted state $q_R(\omega)=\omega|_{\mathcal A(R)}$. For an evolution with Heisenberg map $\alpha$ and a final observable $B$, the predicted expectation is $\omega(\alpha(B))$. If $\alpha(B)\in\mathcal A(R)$, the restriction determines that expectation by evaluation. This sufficient condition uses only the algebra and the supplied map. Determining whether it holds for a particular field theory, cut and intervention requires a model of all three. [Tomonaga (1946)](https://doi.org/10.1143/PTP.1.27) · [Haag and Kastler (1964)](https://doi.org/10.1063/1.1704187)

A corresponding participation question is which distinctions a record retains for a later intervention or revision. The Chalmers manuscript's finite correspondence gate specifies further terms for translating between research domains. This experiment supplies an operational example of loss and later readout. A proposed correspondence with phenomenal acquaintance would need its own terms and evidence. [Finite correspondence gate](../../experiments/ana_000_to_chalmers/paper.md)

## Reproduction

From this directory, run the following commands with Python 3.12 and the repository's Lean 4.33.0 toolchain.

~~~sh
python -m unittest discover -s code/tests -v
lean lean4/FiniteProjection.lean
~~~

The Python checks use exact rational entries and a separate binary stabilizer calculation. Lean represents each density-matrix entry or expectation multiplied by 32, so the finite kernel calculations use integers. Its 180 ordered entries cover the five $2\times2$ and ten $4\times4$ reports. [Claim ledger](paper_claim_ledger.md) · [Retrieval record](docs/sources.md) · [Change log](paper_change_log.md)
