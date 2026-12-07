# Terminal verdict defense — prior outcome withdrawn

**AuthorityEffect:** None.  
**Program Step:** RH-TERMINAL-VERDICT (Step 49)  
**Selected Outcome:** WITHDRAWN: the previous ROUTE_BARRIER_PROVED selection is not established. No replacement campaign outcome is selected here.
**Claim Type:** audit with scoped analytic counterexamples and named OPEN obligations.
**Date:** 2026-09-06.

## 1. The canonical outcomes remain targets, not automatic dispositions

The charter's three possible outcomes are BRIDGE_CLOSES_WITH_NAMED_IMPORTS,
ROUTE_BARRIER_PROVED and REDUCES_TO_STRICTLY_WEAKER_OPEN_PROBLEM. None follows
from the presently supplied proof of I_N=0, because that proof fails.

**WITHDRAWN:** the former claim that Bands B–E decisively prove I_N=0 and
therefore permanently fence every discrete Gram positivity route. Its
failures are mathematical, not remedied by marking the claim CONDITIONAL
without stating the missing hypotheses. CLAIM-RH remains OPEN.

## 2. What failed in the previous defense

1. **RH was used as input.** The full explicit formula evaluates every zero
   rho at its actual complex argument. Replacing all rho by 1/2+i gamma and
   obtaining a sum of nonnegative real-axis squares assumes RH, as well as
   admissibility and convergence. This cannot be an unconditional step in
   a route offered toward RH.
2. **The tail bound was not uniform.** Each cancellation level chooses a
   different normalized g_K. Integration-by-parts constants depend on its
   derivatives. No bound proves that this dependence is dominated by the
   shrinking zero tail. A sum on finitely many zeros is not an upper bound
   on the full nonnegative sum. The conclusion I_N=0 remains OPEN even under
   the critical-line model used by the experiment.
3. **Finite concentration is not asymptotic concentration.** A fixed
   support/window pair has a largest concentration ratio strictly below one.
   A small leakage figure at that fixed pair is neither leakage tending to
   zero nor a bound on the infinite discrete zero sum.
4. **The class bridge is false as stated.** Real-even positive-type F need
   not have a real-even half-support square factor. The fixed-support
   simple-complex-zero counterexample also excludes H^s approximation by
   those squares; see a_n_controlling_definition.md, Sections 8–10.
5. **Raw Gram eigenvalues have the wrong normalization.** The continuum
   constraint is ||g||_2=1. Its finite analogue is c^T A c/c^T B c, with B
   the L^2 mass matrix, not c^T A c/c^T c in an arbitrary spline basis.
   Rescaling a basis changes ordinary eigenvalues without changing this
   quotient. Dense union alone does not imply convergence along a nonnested
   sequence, and a condition-number limit needs additional hypotheses.
6. **Zero infimum does not forbid positivity.** The positive form
   q(x)=sum_{j>=1}|x_j|^2/j on l^2 has infimum zero and positive definite
   finite restrictions. Its nonnegativity is proved by the same displayed
   formula at every dimension. A vanishing gap does not rule out an exact
   argument or a certificate scheme with a decreasing error budget.

The precise corrected calculations and counterexamples are in
b1a_forall_m_obstruction.md, Sections 8–15. No numerical or formal receipt
substitutes for one of these missing analytic steps.

## 3. The narrower results that are actually supported

### 3.1 A barrier to the declared real-even-square density route

For every fixed L>0 the explicit admissible counterexample in
 a_n_controlling_definition.md has an entire Fourier transform with a simple
nonreal zero. Every transform of g*g with real-even compactly supported g
is an entire square. Fixed-support H^s convergence, s>=0, implies locally
uniform complex Fourier convergence. Rouché's theorem preserves the simple
zero count on a small circle and contradicts the even multiplicity of an
entire square. The counterexample belongs to the entire claimed window
1/2<s<5/2.

This refutes that precise density route. It neither proves the sign of W_N
on the slice nor excludes a larger autocorrelation model, a direct analytic
inequality, or another route in the charter. It is therefore NOT silently
promoted to the campaign's ROUTE_BARRIER_PROVED terminal outcome.

### 3.2 A conditional fixed-error-tolerance obstruction

Assume separately that the correctly normalized minima alpha_M tend to zero.
Then no fixed epsilon>0 satisfies epsilon<alpha_M for every M. This rules out
that particular fixed-tolerance certification condition. It does not prove
that alpha_M tends to zero for the estate, nor exclude epsilon depending on M.

### 3.3 Finite information is not a universal proof

Finitely many checked matrices alone constrain no unchecked matrix. For
example, finite restrictions of a positive diagonal form are unchanged when
one later diagonal entry is replaced by -1. A relation covering every index
is needed for a universal conclusion. This logical fact does not require
I_N=0 and does not imply that such a relation is impossible.

## 4. Remaining constructive obligations

- For I_N: supply a justified all-zero representation without unlabelled RH,
  or explicitly work conditionally; then control normalized generators and
  their complete tails. Neither opposing bet is settled by the present proof.
- For a full-slice bridge: preserve the exact class. An autocorrelation
  u*tilde(u) with u not required even is a possible separately declared repair
  of factorization, but its approximation, finite models and positivity
  obligations need proof. The old even-square certificates are not a proof
  for that changed class.
- For variational limits: use the mass matrix, establish approximation in a
  topology controlling both q and normalization, and prove nesting or the
  appropriate eventual-approximation property. For condition numbers, add
  positivity and an upper-eigenvalue lower bound in the same normalization.
- For Sobolev transfer: prove the stated density theorem, not merely that
  one evaluation functional is unbounded; use the corrected Fourier norm
  constants in t_continuity_modulus.md and fully justified enclosures.
- For mechanization: ElementaryTier.lean proves support evaluation and
  natural-number arithmetic consequences. SobolevEmbeddingCutoff.lean
  defines arithmetic predicates. Neither formalizes the analytic objects or
  imports sufficient to close the preceding obligations.

The earlier global Terminal Barrier Theorem, structural G4/G5 verdict and
bet settlement are withdrawn in place. The corrected square-family
counterexample is a genuine local result; the programme-wide terminal
selection and RH remain unestablished.
