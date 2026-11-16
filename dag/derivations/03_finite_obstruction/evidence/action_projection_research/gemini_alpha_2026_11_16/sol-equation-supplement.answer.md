# Supplemental review of the four chunks

**Disposition:** The recovered TeX validates the main algebraic constructions, including the previously unreadable sum-of-squares identity and rational clock-overlap calculation. The largest correction concerns provenance: the **cited TFQM revision does contain the proper random-access quadratic condition and its parallelogram derivation**. It must not be evaluated using the earlier untracked snapshot. The remaining objections concern overstated scope, missing adapters, and confusing conditional constructions with selection of physical structure.

This review uses supplied source text and follow-up records. I performed no execution, proof checking, receipt authentication, or additional search. The earlier image-readability disclosures remain accurate historical disclosures; the annotations now permit mathematical review without claiming that those rasters were read.

## 1. Version and capacity-route corrections

### The cited TFQM source supersedes the working-tree comparison

At commit **`5938a7b5790900f4282162386898efcaea62b5b3`**, `CHSHNormAdmission.lean` defines
\[
\operatorname{InformationCausalityQuadratic}(E)
\iff
\left(\frac{E_{00}+E_{10}}2\right)^2+
\left(\frac{E_{01}-E_{11}}2\right)^2\le1.
\]

It explicitly says that **mutual-information IC is not formalized**, and that \(\sum E_{xy}^{2}\le2\) is not a substitute. The all-correlations-one local box satisfies IC while having \(\sum E_{xy}^{2}=4\).

Accordingly, **any criticism assigning that substitute condition, or absence of the later quadratic route, to the cited commit is withdrawn**. The untracked 255-line file at local HEAD `e45ed2…` is a separate historical source.

The pinned source supports this conditional chain:
\[
\texttt{Parallelogram}
\Rightarrow
\texttt{rac\_quadratic\_bound\_of\_parallelogram}
\Rightarrow
\texttt{InformationCausalityQuadratic}
\Rightarrow S^2\le8.
\]
The effect contractivity and unit-vector hypotheses remain essential.

### “Parallelogram is the first unestablished premise” needs route qualification

The pinned source also contains
\[
\texttt{SO2TwoModeReversibility}
\Rightarrow\texttt{UpperParallelogram}
\Rightarrow\texttt{Parallelogram}.
\]
Thus it already supplies an intermediate symmetry route. But its two-mode premise measures modes by a **sum of squared norms** and explicitly imports quadratic structure. It is not a derivation from primitive comparison.

The earlier Omega corrections stand, limited to their inspected current sources:

- `Recovery.law_of_upper_half` derives conservation from named premises.
- `Bridge.quadCapacity_conserves` constructs a quadratic model.
- DER-9203 constructs capacity using a supplied square-and-sum readout.
- None thereby uniquely selects that readout.

The accurate conclusion is: **the inspected routes retain an explicit quadratic-geometric admission; its location depends on the route.** No inspected cross-repository carrier/scalar adapter identifies TFQM’s real norm theorem literally with Recovery’s integer-capacity theorem.

The pinned file also proves conditional Born-readout results from three-sector squared-norm conservation and from restricted readout-family assumptions. Those must not be erased by saying “there is no derivation”; their substantial premises must instead remain visible.

## 2. Recovered algebra: confirmed results and one formula repair

### A. The previously unreadable CHSH identity is correct

Write \(a=n_{00},b=n_{01},c=n_{10},d=n_{11}\). G63 follows from
\[
\begin{aligned}
4(a^2+b^2+c^2+d^2)-(a+b+c-d)^2
={}&(a-b)^2+(a-c)^2+(a+d)^2\\
&+(b-c)^2+(b+d)^2+(c+d)^2.
\end{aligned}
\]
Adding the two fourfold column deficits gives exactly the displayed
\(8D^2-S_{\rm scaled}^2\). My earlier inability to check this identity is now resolved positively.

The preceding residual-capacity identity G60 is also correct over a rational vector space with the stated quadratic polarization, orthogonal unit-capacity axes, and correlations \(n_{xy}/D\).

However, these **column Bessel inequalities are a stronger specialization**, not Recovery’s generic RAC bit clause. The all-correlations-one table satisfies the latter but violates the column inequalities. The earlier distinction remains necessary.

### B. Signed Bell lift and fragment intervals check out

For deterministic
\[
S=a_0b_0+a_0b_1+a_1b_0-a_1b_1=\pm2,
\]
the lift \(q_c=(1+cS)/16\) has the required marginals and minimum cell
\[
\min q_c=\frac{1-2c}{16}.
\]
Thus the recovered values \(1/32\) at \(c=1/4\) and \(-1/80\) at \(c=3/5\) are correct.

The two triple distributions
\[
q_\pm=\frac{1+ca(b_0\pm b_1)+rb_0b_1}{8}
\]
are nonnegative exactly on
\[
[2c-1,1],\qquad[-1,1-2c],
\]
respectively. Their disjointness at \(c=3/5\) is correct.

The logical caution remains: **negativity of a chosen signed section alone does not exclude every positive lift**. The deterministic CHSH inequality supplies necessity here. DER-9159 already records why that distinction matters.

### C. Tree-RAC and rational IC certificate are sound

The recovered node and path identities justify
\[
G=D_K\oplus\bigoplus_{j=1}^{n}\varepsilon_j,
\qquad
P_n=\frac{1+c^n}{2},
\]
under independent boxes and input-independent error coins. Consequently,
\[
I_n=2^n\!\left[1-h_2\!\left(\frac{1+c^n}{2}\right)\right].
\]

The series and inequalities G109–G114 are correct, including
\[
\ln2<\frac{25}{36},\qquad
\frac{18}{25}(2c^2)^n\le I_n\le(2c^2)^n.
\]
For \(r=1+\delta>1\), the proposed
\(n=\lfloor1/\delta\rfloor+1\) gives \(r^n>2\), so it is a valid sufficient depth.

At \(c=3/4,n=3\),
\[
P_3=\frac{91}{128},\qquad
I_3\ge\frac{6561}{6400}>1,
\]
using eight data bits, seven boxes and one communicated bit. These arithmetic claims are confirmed. The tighter decimal enclosure remains a reported rational-certificate result whose detailed certificate was not replayed here.

Passing these trees is still distinct from all-task IC. The latter uses the separately admitted quantum realization, instruments, tensor copies, Born rule and entropy inequalities.

### D. Quantum realization and clock overlap are now checkable

Bob’s effects have trace one and determinant
\[
\frac{1-2c^2}{4}.
\]
Their positivity threshold and the value \(7/100\) at \(c=3/5\) are correct.

For the recovered clock matrix
\[
U=\frac15\begin{pmatrix}3&-4\\4&3\end{pmatrix},
\]
\(U^TU=I\), and
\[
e_0^T(U^2)^TU^3e_0=e_0^TUe_0=\frac35.
\]
**The earlier quarantine of this numerical overlap is therefore lifted.**

It does **not**, without a specified preparation/channel/measurement construction, establish the Bell response law \(c(h)=3c_0/5\). As previously noted, dephasing can preserve \(ZZ\) while shrinking \(XX\); visibility loss need not rescale an entire Bell table uniformly.

### E. G261 needs a typed correction

If \(t_\pm\) are nonnegative vertex potentials, the annotation
\(dt=t_+-t_-=w\) is incorrect. The intended reduction is
\[
t=t_+-t_-,
\qquad
dt=d t_+-d t_-=w.
\]
This repairs the formula without changing the clock-cone argument.

## 3. Claims that remain false or overstated

1. **“Result 001 resolves a classic limitation of cohomological contextuality.”**  
   Not established. Positive-cone membership records positive-lift feasibility exactly, but this does not produce a new complete cohomological invariant. In the Bell specialization, lineality is already zero, so pointedization changes nothing.

2. **Support-only diagnostics and “false positives.”**  
   Full-support \(p_{3/5}\) has positive cells \(2/5,1/10\) yet no positive joint. This confirms the limitation, but vanishing despite contextuality is a false negative *for contextuality detection*. The implication should be stated instead of relying on ambiguous terminology.

3. **General quantum selection by IC.**  
   The isotropic theorem remains properly scoped. The supplied primary-source follow-up now establishes the Pompili–Weilenmann bibliographic attribution and abstract-level claim; I retract the earlier reservation about their existence. Their detailed construction and proof were not inspected here.

4. **A completed Alpha “Result 004.”**  
   The supplied original Alpha document still labels Prompt 004 ready to run. Gemini’s answer is a subsequent reconstruction, not an answer already present in that Alpha snapshot.

5. **A genuine Pell amplification route in every pinned statement.**  
   One caution within the pinned source: `pell_conjugate_amplification_and_sqrt2_homogeneity` assumes its linearity equation for **all real** \(a,b\). Setting \(b=0\) already gives \(B(a)=aB(1)\). Its conclusion is valid, but under those quantifiers the bounded-defect argument is unnecessary and is not an independent integer-Pell bridge.

## 4. Strongest remaining candidates and evidence status

Relative to the **inspected repository material**, the strongest small candidates remain:

- **Pointed-cone reflection:** lineality, pointedness, lift equivalence and positive-map factorization, with explicit rational-linear types.
- **Independent parity-bias multiplication:** a probabilistic theorem connecting the reported decoder identity to bias \(\prod_j c_j\), without initially formalizing entropy.

The focused search supports investigating these candidates, not declaring equivalent results absent. Generic associativity and singleton-probe completeness are already reported Alpha declarations. DER-52 already covers necessary overlap agreement and a frustrated parity example; that should not be proposed again as new work. Its compatible *constraint families* must not be confused with one consistently chosen collection of local assignments.

Finally, the newly supplied DER-9161 build and active-gate results supersede earlier reservations that those gates were pending. They strengthen its reported integration evidence; they do not establish merge status or constitute executions performed in this review. No paper-audit count is asserted without the actual log. OWE-05 and IMG-03 remain unclosed by these formulas.

**Overall:** retain the conditional mathematics and explicit countermodels; correct the revision attribution and typed clock formula; narrow the capacity-boundary and coupling claims. Relative to inspected Alpha and repository sources, the contribution is chiefly reconstruction, integration and certificate presentation—not newly established foundational selection.