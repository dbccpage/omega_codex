# The gauge interactions survive; the unqualified energy uniqueness does not

This continuation resolves the pending component audit of equations (16)–(17), PDF pp.59–60, and the energy-uniqueness sentence spanning pp.65–66. The four source pages were checked visually again. The original PDF and extraction remain unchanged.

**Result.** The eight cubic/quartic gauge coefficient groups agree with an ordinary normalized curvature-square expansion under the conventions below. They should be retained. This does not repair the separately identified missing quadratic cross term, derive the numerical couplings from Hopf geometry, or construct the displayed matter theory. The claim that second-order Euler–Lagrange equations uniquely select Yang–Mills is false without a restriction on the allowed dependence on curvature. Restricting to quadratic curvature is an additional hypothesis; it is not implied by derivative order.

## 1. Fix the comparison before judging a coefficient

Take real classical gauge components and

\[
F^a_{\mu\nu}=D^a_{\mu\nu}-D^a_{\nu\mu}+g C^a_{\mu\nu},
\qquad D^a_{\mu\nu}=\partial_\mu A^a_\nu,
\qquad C^a_{\mu\nu}=f^{abc}A^b_\mu A^c_\nu.
\]

Use the conventional invariant internal pairing and density \(-F^a_{\mu\nu}F^{a\mu\nu}/4\). Antisymmetry of the Lie bracket makes C antisymmetric in its spacetime indices. Raising indices uses a fixed diagonal metric in a local orthonormal frame. The finite-sum checks allow arbitrary diagonal weights, including Lorentzian signs. We are comparing the displayed local classical polynomial, not deriving a physical signature or quantization.

For the weak sector write the three real SU(2) components as a, b, N, with

\[
W^+=(a-i b)/\sqrt2,\quad W^-=(a+i b)/\sqrt2,
\qquad N=s_w A+c_w Z.
\]

Thus W− is the conjugate of W+. This choice fixes the charged-field sign convention for comparison with equation (17). A simultaneous change of charge/generator convention is possible, but cannot be made independently in different lines.

The formal source [GaugeActionInteractionChecks.lean](../../../../lean4/GaugeActionInteractionChecks.lean) uses the normalized product

\[
P(a,b;c,d)=\tfrac12(a-i b)(c+i d).
\]

It proves the normalization identity explicitly for a common divisor r satisfying r²=2, its real/imaginary parts, and its conjugation law. It also proves that averaging an ordered index pair with its exchanged pair leaves the weighted double contraction unchanged. The factors of two below are consequently visible rather than hidden in a coupling definition.

## 2. Both gluon interaction terms in equation (16) are correct

Expanding the square gives

\[
-\frac14 F^2=-\frac14(D-D^T)^2
-\frac g2(D-D^T)C-\frac{g^2}{4}C^2.
\]

In the contracted cubic term, exchange μ and ν in the second summand and use Cνμ=−Cμν. It becomes

\[
-g f^{abc}(\partial_\mu A^a_\nu)A^{b\mu}A^{c\nu}.
\]

The last square is

\[
-\frac{g^2}{4}f^{abc}f^{ade}
A^b_\mu A^c_\nu A^{d\mu}A^{e\nu}.
\]

These are the coefficients and contractions printed on p.59, with g=gs. `curvature_pair_expansion` and `antisymmetric_cross_sum` check the polynomial and the weighted finite-index exchange, respectively. The interpretation of C through the chosen Lie bracket is explicit written input.

The quadratic part still contains both contractions:

\[
-\tfrac12 D_{\mu\nu}D^{\mu\nu}
+\tfrac12 D_{\mu\nu}D^{\nu\mu}.
\]

The printed display omits the second. Correct cubic and quartic terms do not make that omission disappear. A gauge-fixing or integration-by-parts explanation requires its actual assumptions and must be reconciled with the manuscript's denial of gauge-fixing terms.

## 3. The six weak-sector interaction groups also match

For one index pair let

\[
(a,b,N)_\mu=(a,b,n),\qquad(a,b,N)_\nu=(c,d,m).
\]

The three bracket components are

\[
C^1=bm-dn,\quad C^2=nc-ma,\quad C^3=ad-cb.
\]

The cubic term is the contracted \(-g\,D^i C^i\). Substitution of the charged fields turns it into the three-term expression printed inside the parentheses on p.60:

\[
\begin{aligned}
K(N)={}&(\partial_\nu N_\mu)(W^{+\mu}W^{-\nu}-W^{+\nu}W^{-\mu})\\
&-N_\nu(W^+_\mu\partial^\nu W^{-\mu}-W^-_\mu\partial^\nu W^{+\mu})\\
&+N_\mu(W^+_\nu\partial^\nu W^{-\mu}-W^-_\nu\partial^\nu W^{+\mu}).
\end{aligned}
\]

The density is −igK(N). `weak_cubic_pair` proves the identity after exchanging and averaging the two indices; `symmetrized_contraction` justifies passing to the full contraction. Since K is linear in N and its derivative, N=swA+cwZ gives precisely −igswK(A) and −igcwK(Z). This establishes both the AWW and ZWW coefficients under the declared convention.

The C³ square gives

\[
-\frac{g^2}{2}\big[(W^+\cdot W^-)^2
-(W^+\cdot W^+)(W^-\cdot W^-)\big].
\]

The C¹ and C² squares give

\[
g^2\big[(N\cdot W^+)(N\cdot W^-)-N^2(W^+\cdot W^-)\big].
\]

`four_w_pair` and `neutral_four_pair` check the respective ordered-pair identities, including their factors. Inserting N=swA+cwZ produces:

| Source group | Coefficient and contracted expression | Assessment |
| --- | --- | --- |
| Four W, p.60:15 | −g²/2 times the first bracket above | Matches |
| ZZWW, p.60:16 | g²cw²[(Z·W+)(Z·W−)−Z²(W+·W−)] | Matches |
| AAWW, p.60:17 | g²sw²[(A·W+)(A·W−)−A²(W+·W−)] | Matches |
| AZWW, p.60:18 | g²swcw[(A·W+)(Z·W−)+(Z·W+)(A·W−)−2(A·Z)(W+·W−)] | Matches |

The last row is exactly the printed expression plus its Hermitian conjugate for real A,Z and conjugate W±. `neutral_quartic_mixing` checks the polynomial split and `charged_pair_conjugation` checks the relevant conjugation. Neutral mixing orthogonality is needed when diagonalizing the free kinetic sector, but the interaction expansion itself is an identity for the supplied sw,cw.

**Repair price:** retain these eight interaction groups. Restore or justify the missing quadratic cross terms. Supply the gauge algebra, invariant pairing, normalized fields and physical projection before asserting that the same expansion has been derived from the proposed Hopf action. These checks do not evaluate overlap integrals or establish any numerical coupling. The scalar and fermion interactions in equation (19) remain a separate construction problem.

## 4. Second-order equations do not select quadratic energy

The p.65:48–66:3 sentence is broader than the earlier claim about an invariant *quadratic* on curvature. Its stated selection criterion is gauge invariance and second-order Euler–Lagrange equations. Consider a compact Riemannian manifold, a connection with curvature F, a fixed positive invariant internal pairing, and λ>0. Put q=|F|² and

\[
E_\lambda[A]=\int(q+\lambda q^2)\,d\mathrm{vol}.
\]

This is a gauge-invariant, nonnegative energy. For a connection variation a, δF=dAa and δq=2⟨F,dAa⟩. Hence

\[
\delta E_\lambda[A](a)
=2\int\langle(1+2\lambda|F|^2)F,d_Aa\rangle\,d\mathrm{vol}.
\]

On a closed manifold, or for variations whose boundary term vanishes, the Euler–Lagrange equation is

\[
d_A^*\big[(1+2\lambda|F|^2)F\big]=0.
\]

F contains at most first derivatives of A; the displayed divergence takes one further derivative. The equation is nonlinear but still second order in the connection. Polynomial degree in curvature and differential order in the connection are different restrictions. An independent primary example of this general mechanism appears in [Kar, equation (8)](https://link.springer.com/article/10.1140/epjc/s10052-024-13603-x), where a nonlinear electromagnetic Lagrangian gives ∂μ(LF Fμν)=0. Our counterexample and its variation are derived above; they do not depend on accepting that paper's phenomenological conclusions.

The nonquadratic term is not a boundary term or an overall rescaling. On a trivial circle bundle choose a smooth one-form a with da nonzero somewhere and A=t a. Then

\[
E_\lambda[t a]=t^2 I_2+\lambda t^4 I_4,
\qquad I_2=\int|da|^2>0,\quad I_4=\int|da|^4>0.
\]

No constant multiple of the Yang–Mills energy has this t⁴ coefficient. The same construction works on a fixed nontrivial circle bundle: connections A0+tπ*a remain connections with the same Chern class. Their curvature energies have a nonzero fourth-degree leading coefficient whenever da is nonzero. For a contact connection, sufficiently small variations preserve contact on a compact base. Thus this alternative is not eliminated merely by fixing the Hopf bundle or restricting to a small contact-preserving interval.

A local Abelian reduction makes the derivative order transparent. For A=f(x)dy in a flat patch, the density is

\[
L(f')=(f')^2+\lambda(f')^4,
\qquad \frac{d}{dx}\big(2f'+4\lambda(f')^3\big)
=(2+12\lambda(f')^2)f''.
\]

The Lean module proves positivity and nonquadraticity of this density, its derivative, and the actual `HasDerivAt` chain-rule identity for the flux whenever u=f′ has derivative v=f″. For λ≥0 the coefficient 2+12λu² is strictly positive. These are actual real-calculus statements. The smooth connection, invariant norm, integration-by-parts and manifold realization above are written bridges; they are not yet a full Lean variational formalization.

**Repair price:** retract the unqualified uniqueness sentence, or restrict the admissible class explicitly. A defensible restricted statement concerns invariant bilinear forms on a specified Lie algebra and a density required to be quadratic in curvature, with its metric, contraction and normalization fixed. Even then, central Abelian factors and separate simple ideals require the pairing analysis already recorded. The quartic counterexample does not refute a theorem whose hypotheses explicitly forbid it; it shows that second-order dynamics do not supply that prohibition.

## 5. What this changes in the reconstruction

The nine pending assessments now have substantive answers: eight conventional interaction groups are retained conditionally, and one unqualified energy-uniqueness argument is rejected with an explicit alternative. The dependency graph keeps the original assertions and their source links; it records the revised assessments without turning conventional coefficient agreement into evidence for the manuscript's physical derivation.

The action still needs well-typed terms, a complete field assignment, the correct kinetic terms, and a proof or admission of its admissible class. A sound reconstruction can reuse the checked curvature expansion. It must pay separately for the restriction to that action and for the map from its fields to physical observables.
