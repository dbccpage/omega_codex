### 1. Primitive-family compression

Let **(S)** be critical-strip Dirichlet GRH:

\[
L(\rho,\chi)=0,\quad 0<\Re\rho<1
\Longrightarrow \Re\rho=\tfrac12
\]

for every Dirichlet character \(\chi\). Let **(P)** assert

\[
L(s,\psi)\neq0
\quad\text{for every primitive }\psi,\quad
\tfrac12<\Re s<1.
\]

Then \((S)\iff(P)\).

* \((S)\Rightarrow(P)\) is immediate.
* For the converse, let \(\chi\) modulo \(q\) be induced by primitive \(\psi\) of conductor \(f\mid q\). Deflation gives
  \[
  L(s,\chi)=L(s,\psi)
  \prod_{\substack{p\mid q\\p\nmid f}}(1-\psi(p)p^{-s}).
  \]
  If \(\sigma=\Re s>0\), then
  \[
  |\psi(p)p^{-s}|\le p^{-\sigma}<1,
  \]
  so every added factor is nonzero. Thus a zero of \(L(s,\chi)\) in the strip is a zero of \(L(s,\psi)\).

Now suppose \(L(\rho,\psi)=0\), with \(0<\Re\rho<1/2\). For primitive \(\psi\),

\[
\Lambda(s,\psi)=\varepsilon_\psi\Lambda(1-s,\bar\psi),
\qquad |\varepsilon_\psi|=1,
\]

and \(\bar\psi=\psi^{-1}\) is primitive of the same conductor. In the open strip the conductor power is nonzero and the parity gamma factor
\(\Gamma((s+a)/2)\) is finite and nonzero. Hence the zero of \(L(\rho,\psi)\) is genuinely a zero of \(\Lambda(\rho,\psi)\), so

\[
L(1-\rho,\bar\psi)=0,\qquad \tfrac12<\Re(1-\rho)<1,
\]

contradicting (P). The primitive principal case causes no problem: its poles are at the strip boundaries, not at \(\rho\) or \(1-\rho\).

This is the MSS family reduction: before using the functional-equation lift, the imprimitive representative and inflated modulus can be erased; “primitive character,” with the family closed under inversion, suffices.

It is not equivalent merely by this argument to the target of `New.grh`, namely nonvanishing throughout \(\Re s>1/2\), except for the principal pole at \(1\). Strip-GRH says nothing about \(\Re s\ge1\). Deflation itself remains valid throughout \(\Re s>0\), so the distinction is the **domain**, not primitive versus imprimitive characters. Reflection only transfers \((0,1/2)\) to \((1/2,1)\). `New.grh` proves the stronger half-plane statement from the prime-error bound; `New.zeros_on_line` then derives the strip statement. No function-field analogy supplies the missing \(\Re s=1\) input.

### 2. What survives the lattice quotient

Let

\[
y_i^A=\sum_j A_{ij}y_j,\qquad A\in\mathrm{GL}_n(\mathbb Z).
\]

Then \(y\) and \(y^A\) generate the same \(\mathbb Z\)-lattice and are simultaneously \(\mathbb C\)-independent. At every conjugate metric,

\[
G_\sigma(y^A)=A\,G_\sigma(y)\,A^*,
\]

so

\[
\operatorname{covolSq}(y^A,\sigma)
=|\det A|^2\operatorname{covolSq}(y,\sigma)
=\operatorname{covolSq}(y,\sigma).
\]

`IndexLe` is likewise invariant. Given its witness \(u\) for \(y\), use \(uA^{-1}\) for \(y^A\). Unimodularity ensures that \(A^{-1}\) has integral entries, hence entries in `embValRing`, and

\[
(uA^{-1})y^A=uy,\qquad
\|\iota_p\det(uA^{-1})\|=\|\iota_p\det u\|,
\]

because \(\det A=\pm1\). The same function \(e\) and the same \(\delta\) work. Applying the argument to \(A^{-1}\) proves equivalence. The matrix witness changes; the predicate does not.

The exact interface audit is therefore:

* **`short_forms`:**
  * \(S\subseteq\texttt{integralRamified}\) and \(\operatorname{span}_{\mathbb C}S=\top\) are upstream set-level statements.
  * The per-generator norm bound cannot descend to every lattice basis.
  * The premise
    \[
    \forall i,\ y_i\in
    \operatorname{image2}(B\,\cdot)\,t\,\texttt{integralRamified}
    \]
    is automatically permutation-invariant, but the pinned interface supplies no closure under arbitrary integral combinations. This is an **absence of a closure receipt**, not a proof that the actual set is non-closed.
  * Its resulting `IndexLe` conclusion is unimodularly invariant.

* **`enough_forms`:** positivity, the cardinality cost for the unordered `Finset t`, the join of ranges, and its finrank lower bound are all basis-free. Nevertheless, \(t\) and its cardinality cannot be discarded before they produce the admissible family and index bound.

* **`IndexLe`:** invariant under \(\mathrm{GL}_n(\mathbb Z)\), as above.

* **`exists_family_covolumeSq_le`:** all exposed predicates are invariant: `LinearIndependent`, \(n\), the lower bound on \(n\), the bound on \(\delta\), `IndexLe`, and the all-\(\sigma\) covolume estimate. Its statement already factors through a lattice orbit.

* **`integral_forms_long`:** its independence/rank hypothesis, lower bound on \(n\), `IndexLe`, and covolume hypothesis are invariant; its conclusion contains no chosen basis.

The positive counterexample is

\[
y=(e_1,e_2),\qquad y_N=(e_1,e_2+Ne_1).
\]

The change matrix has determinant \(1\). Both bases generate \(\mathbb Z^2\) and have squared covolume \(1\), but in the standard metric

\[
\|e_2+Ne_1\|^2=N^2+1.
\]

Thus a fixed individual-length bound can hold for \(y\) and fail arbitrarily badly for \(y_N\). This is a genuine **positive negation receipt** for basiswise shortness. By contrast, non-invariance of the source’s particular `image2` set has not been proved.

Consequently the correct pre-Hadamard predicate is existential:

\[
\exists\,y\text{ a }\mathbb Z\text{-basis of }\Lambda,\quad
\forall i,\ y_i\text{ is admissible and short},
\]

not a statement about every representative. Before `covolumeSq_le`, only reordering is freely erasable; after it, shortness and provenance may be replaced by the invariant covolume certificate.

### 3. Sufficient API and falsifiable next step

A sufficient factorization is a `LongLatticeCert D n V δ` containing a rank-\(n\) lattice \(\Lambda\), complex-span dimension \(n\), \(n\le D.\texttt{rowDim}\), the existing lower bound on \(n\), basis-independent `LatticeIndexLe Λ δ`, and

\[
\forall\sigma,\quad
\operatorname{covolSq}(\Lambda,\sigma)\le e^V.
\]

Then provide:

1. `short_enough_to_cert`, using exactly `short_forms`, `enough_forms`, basis selection, and `covolumeSq_le`, with
   \(V=n(\texttt{mainHeight}-m\,\texttt{remainder}+\texttt{logB}\,\texttt{budget})\);
2. `integral_forms_long_cert`, obtained by choosing any lattice basis and applying the existing `integral_forms_long`.

No estimate is renamed or strengthened. At the producer call site, the first obligation packaged away is the explicit `exists_fun_fin_finrank_span_eq` choice, followed by the repeated `hy` membership bookkeeping; mathematically that selection remains inside the constructor.

This quotient is presently explanatory, since `exists_family_covolumeSq_le` already states only invariant properties. Measured compression requires compiled transport lemmas and a net glyph/declaration comparison including their cost.

The next falsifiable obligation is to compile

\[
\texttt{IndexLe }y^A\,\delta\;\leftrightarrow\;\texttt{IndexLe }y\,\delta
\]

for integral unimodular \(A\), followed by exact covolume equality. Failure of scalar-action compatibility or normalization would refute the proposed Lean API; success alone would not yet prove net compression.