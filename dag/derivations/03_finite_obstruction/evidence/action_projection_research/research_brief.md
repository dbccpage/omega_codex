# Research brief: action, reports, projection, and global compatibility

## The question

Can a precisely specified obstruction to recovering or assembling a system from reports illuminate a connection among classical action, wave phase, measurement contexts, and the limits of local descriptions? This is an open research program, not a claim that quantum mechanics or relativity has been derived from Omega Codex. A useful result would identify a mathematical object, a report, the information it loses, an independently checkable obstruction, and a second setting where the same theorem applies with a stated correspondence. Competing proposals can show that these phenomena require different notions of obstruction.

## Calculus, Lagrange, Hamilton, and Hamilton–Jacobi

At a point, the derivative is a linear map that approximates the change in a differentiable function: f(x+h)=f(x)+Df(x)[h]+o(||h||). The discarded remainder need not be a separate recoverable function or contain only quadratic terms. Integration is not a universal inverse: derivatives lose constants, and global reconstruction has domain and compatibility conditions.

For declared generalized coordinates q and velocities q-dot, a supplied Lagrangian L(q,q-dot,t) gives the action of a path, S[q]=integral L(q,q-dot,t) dt. The path is an input; the action is a number assigned to it, not automatically a sum over all possible paths. Under suitable regularity, p=partial L/partial q-dot and H(q,p,t)=p·q-dot-L, with q-dot expressed in terms of q,p. A singular Lagrangian needs additional treatment. For an appropriate Hamilton principal function W(q,t), the Hamilton–Jacobi equation is partial_t W+H(q,partial_q W,t)=0. These are different mathematical objects with specified relationships.

## Action and phase

In the standard path-integral formulation, a path contributes a complex weight proportional to exp(iS[path]/hbar); transition amplitudes involve combining contributions from paths with specified endpoints. Relative action modulo 2πhbar determines relative phase in that construction. The existence of an action alone does not select the exponential, Planck's constant, an integration measure, probability rule, or a quantum theory. See Feynman and Vernon, https://www.roma1.infn.it/~presilla/teaching/mqm/feynman.vernon.1963.pdf, and https://www.feynmanlectures.caltech.edu/II_19.html.

An L1 norm compares magnitudes; an L1 vector may retain signs or complex phases. A particular report can lose them. For example, the vectors (1,1)/sqrt(2) and (1,-1)/sqrt(2) have the same coordinate-wise squared-magnitude report (1/2,1/2), yet a measurement in the plus/minus basis distinguishes them. The L1 and L2 norms of (1,1) are 2 and sqrt(2); this numerical difference by itself neither proves interference nor derives Bell non-gluing.

## MIT paper and the independent review

The paper is Winfried Lohmiller and Jean-Jacques Slotine, *On computing quantum waves exactly from classical action*, Proceedings of the Royal Society A 482 (2026), DOI https://doi.org/10.1098/rspa.2025.0413. The local review addresses the published single-branch assertion, while leaving the paper's kernel-based superposition theorem open under the stated qualifications. In the review's setup—positive smooth density, real phase, constant positive mass, no vector potential—write a=sqrt(rho), psi=a exp(iW/hbar). If the classical Hamilton–Jacobi and continuity equations hold, substitution leaves the Schrödinger residual (hbar²/(2m)) exp(iW/hbar) Δa. A classical branch is exact under these supplied assumptions precisely when Δa=0. A normalized stationary Gaussian supplies a nonzero residual; exact kernel branches do not by themselves establish normalization, composition, domains, or convergence for a propagator. This is the reviewed case, not a verdict on every claim in the paper.

The review's Lean identity uses supplied algebraic derivations and derivative rules rather than constructing continuum solutions. Its files in `theory_of_finite_quantum_mechanics/education/computing_quantum_waves_from_classical_action/` were untracked at the time of inspection; do not attribute their bytes to its HEAD. Byte-preserved copies of [README.md](sources/tfqm_review_readme.md) (SHA-256 4c3229799209a0acb37af4a2b4d8af78c8bbfb006a8213c698e8511f3d529e2e) and [quantum_waves_from_classical_action.md](sources/tfqm_review_expanded.md) (SHA-256 462e418db9cc22291ee5e1ec1b9d83c414a9bae0691d7f7dbb97c40aba9dc181) are kept here as source evidence; their relative links refer to their original location. The repository HEAD was e45ed2e133920aa3790af8c5e072ee9829898490; a recovered predecessor referenced by the review is 2ce578f002f994975ec16f465e69c60ffac420e2.

## Projection, retraction, and obstruction

For a report p:X→Y, two states in the same fiber p(x)=p(x') are indistinguishable by that report. A section s:Y→X satisfies p∘s=id on its domain; the resulting endomap R=s∘p is idempotent, but generally R(x)≠x. Thus reconstruction of a representative is not recovery of the original. Existence of a set-theoretic section does not ensure continuity, naturality, operational accessibility, or compatibility with dynamics. An obstruction must specify what reconstruction is demanded and what structure is preserved.

The archived Omega Codex paper `atlas/archive/001_projection_obstruction/000_projection_obstruction/projection_obstruction.md` (SHA-256 154cc6e37c382c717179b977c94c9870711b6839ff0e65d254c96425514191c9; source revision b9f1a6697cef3f195a8654859a53aa6c5a63b416) investigates product-state retractions, normal residuals, local/global reports, and repair. Its mathematical claims require their own assessment. TFQ-0600 links to `ProjectionObstruction.Factorization.retract_idempotent` and `leftover_with_still_picture`; the actual Lean file is a Boolean two-field model. It establishes an idempotent projection and a hidden leftover in that model, not the general differentiable density-operator theorem described in some surrounding prose. TFQ-0607 separately gives results for a supplied abstract operator-space interface. Neither proves the proposed bridge to action, Bell, or relativity.

## Bell and relativity as separate tests

In a finite Bell scenario, one can ask whether specified context-wise outcome distributions admit one joint distribution whose marginals reproduce them. Under the particular local-hidden-variable and measurement-setting assumptions, Bell inequalities constrain these distributions, and quantum predictions can violate those constraints. A phase-blind report, pairwise overlap, or a difference of norms is not by itself a Bell violation; the contexts, marginals, locality and measurement assumptions, and actual numerical witness must be explicit.

In relativity, proper time is calculated along a worldline using a supplied spacetime metric. Two clocks that follow different worldlines can accumulate different proper times. Coordinate descriptions alone do not constitute a physical discrepancy, and a specific two-hours-versus-forty-years comparison needs a metric and worldlines. A structural analogy with incompatible reports is a question to formalize, not a derivation of relativistic geometry or elapsed time.

## Questions for a falsifiable research competition

1. Specify an ambient object, reports, and a reconstruction or dynamic-closure requirement; distinguish inability to identify a state from inability to construct any compatible state.
2. Give a finite exact example and counterexample; state whether the obstruction is a fiber ambiguity, a nonzero residual, or a no-global-section result.
3. Give two distinct applications with an explicit assumption-preserving map, and show what the abstract statement actually proves in each.
4. For an action or phase application, account for relative phase, interference, units and the role of the exponential. For Bell, give contexts and a checked marginal or inequality witness. For relativity, give the metric, worldlines and observable clock comparison if used.
5. Identify existing Lean theorem signatures and Rust checks exactly. If an analytic or physical bridge is missing, label it supplied or open. Suggest a smallest Lean/Rust check and a mutation that would falsify the proposed claim.

This brief is the common problem statement for independently generated proposals. Model arguments are hypotheses until their proofs and computations are independently checked.

## Independent proposals and reciprocal critique

Participant A, GPT-6 Astra at xhigh, proposed dynamical sufficiency of a report, an elliptic residual and harmonic reconstruction, cycle defects for phase potentials and parity contexts, and a conditional-product tree as a negative control. [Prompt](astra_proposals.prompt.md) · [Complete answer](astra_proposals.answer.md) · [API receipt](astra_proposals.json)

At the user's direction, participant B used Codex GPT-6 Astra at max in place of Fable. It received the same prompt bytes in an independent context. It proposed dynamic sufficiency, cycle holonomy, a Laplacian reconstruction defect, and a negative control distinguishing signed reconstruction from positive feasibility. Some inline math delimiters in the sealed response render incorrectly. The answer is preserved byte for byte. [Prompt](debate-r1-b.prompt.md) · [Complete answer](debate-r1-b.answer.md) · [Codex run record](debate-r1-b.json)

Both proposal sets contain research arguments for independent formal and executable checks.

In the first reciprocal critique, A advanced B2 (cycle holonomy) and B4 (signed reconstruction and positive feasibility). B advanced A1 (report dynamics) and A3 (cycle defects and parity contexts). Both exposed limits to stronger versions of the claims. In particular, support can become full before positive joint feasibility returns, a particular signed section can have negative mass when another lift is positive, and the diffusion estimate needs nonnegative time. [A critique](debate-r2-a.answer.md) · [A prompt](debate-r2-a.prompt.md) · [A receipt](debate-r2-a.json) · [B critique](debate-r2-b.answer.md) · [B prompt](debate-r2-b.prompt.md) · [B run record](debate-r2-b.json)

Both final-round prompts use the same round-two snapshot and the same four selected proposals. B's sealed critique later added clarifications about the regularity and units of the diffusion example and the distinction between the incidence report and the tree restriction. Those additions are preserved in the sealed critique. The nominations and selected proposal texts are unchanged.

The final reviews nominated B4 and A1 on side A, and B2 and B4 on side B. The adjudication selects B4 first and B2 second and points to their scoped Lean and Rust evidence. [A final answer](debate-r3-a.answer.md) · [A final prompt](debate-r3-a.prompt.md) · [A API receipt](debate-r3-a.json) · [B final answer](debate-r3-b.answer.md) · [B final prompt](debate-r3-b.prompt.md) · [B Codex run record](debate-r3-b.json) · [Adjudication](adjudication.md)

The merge review checked all six debate records, the shared prompt snapshots, and the three API settlements. [Receipt review](receipt_review.md)

The subsequent [Gemini / Alpha source assessment](gemini_alpha_2026_11_16/README.md) preserves the user-supplied document, its equations, Sol 6.1 chunk reviews and Astra assessment against current source snapshots. The independently checked Bell-fragment extraction is [DER-9161](../../bell_fragment_boundary/README.md). Further research suggestions have no derived status from the model replies alone.
