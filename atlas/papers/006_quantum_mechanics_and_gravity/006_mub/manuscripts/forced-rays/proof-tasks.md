# Two proof tasks for a forced-ray proof of N(6) = 3

Use Jeremy Carroll’s [eight-page edition](paper-with-mub.pdf), [Grassl, Theorem 2](https://arxiv.org/pdf/quant-ph/0406175v2#page=6), the [fixed-cap replay](../../verification/kits/seed-2312-fixed-cap/README.md), and the [pinned CWT global proof](https://github.com/JoeyT1994/NoFourMUBS/blob/ab10f340db18562797139a8e8cd2abc72aaf9fb4/PROOF.md). The target is a shorter global proof with an independently checkable certificate. Cite every imported theorem and say which existing exclusion it replaces.

The two-product route now covers two complete Fourier–Diţă tiles. A Fourier-centered box of component radius 1/200 covers normalized ordered reference matrices at maximum column distance at most 1/500, and the full 3/2000 collar on $[-1/2048,1/2048]^2$. That witness uses unions of phase boxes. The first task below specifically asks whether every completion hits the prescribed eight neighborhoods. [Certified two-product route](local-replacement/region-pairs/README.md)

## Fugu — turn Fourier transport into a usable numerical radius

Fix the coordinate basis I and normalized Fourier matrix F. Let W be the two-pager’s eight explicit rays. Let U be the union of open balls of radius 1/128 about W for the phase-invariant distance min over phases of ||x−λy||. The overlap gap is (3√3−5)/6. Moving two unit rays by less than r changes their squared overlap by less than 4r, so U is safe.

Give a specific rational c>0 and a reproducible proof that for every orthonormal basis B=(b_k) flat relative to I whose six rays all miss U,

    max over j,k of abs(|<f_j,b_k>|² − 1/6) ≥ c.

An exact infeasibility certificate, certified interval subdivision with an exhaustion check, or an analytic inequality is acceptable. Handle equality at the boundary of U. If this avoidance domain is empty, prove that instead. Grassl’s classification and compactness already give qualitative separation. A numerical optimizer, a qualitative minimum, or citing global quartet exclusion does not supply the desired certificate.

Once c is proved, show coverage for every normalized reference matrix H whose ordered representative satisfies max_j ||h_j−f_j|| < c/2. A basis unbiased to H then has Fourier residual < c by the squared-overlap perturbation bound. Compare the resulting region to the Fourier boundary needed by the global seed cover, using the same metric or a proved conversion. Return a certified smaller region if that is all the proof yields.

## Astra — prove the covering theorem for the witness method

Fix the first basis I by a common unitary. For a normalized 6-by-6 complex Hadamard H let C(H) be the orthonormal bases unbiased to I and H. Produce a finite, checkable cover of all admissible H up to equivalence and a local witness for each piece S. You may import the pinned CWT coverage and reconstruction lemmas with their exact hypotheses. Give the map from their charts, seeds, equivalences and boundary conventions to your pieces. Account explicitly for Fourier and Tao and for every chart seam. Using the existing global exclusion as the premise would make the argument circular.

For each S, exhibit finitely many pairs of ray regions (U_i,V_i) and certified positive margins. Prove, for every H in S and B,C in C(H), there exist the same index i, x in B intersect U_i, and y in C intersect V_i. Every x in U_i and y in V_i must have abs(|<x,y>|²−1/6) at least the stated margin. Empty completion classes can be discharged by proving emptiness. Different charts and region pairs may use different signs of the overlap defect. The single-set witness is the special case U_i=V_i.

Start by closing a previously uncovered chart using only these inputs. Supply a machine-readable accounting of covered and unresolved pieces with hashes, certified inequalities and a reproducible checker. An uncovered boundary or a surviving conservative candidate must be reported. State exactly which CWT classification or pair-of-cliques exclusions the new certificate dispenses with, and compare the verification work at the same scope.

A weaker global target is sufficient for a quartet. For a hypothetical four-basis family, prove that at least one of its six transitions lands in a certified class. The transition identities require the same intermediate monomial when a basis occurs in two edges. A proof may use local witnesses on just the resulting landing classes. The conditional four-basis theorem consumes precisely such a landing and a local exclusion. [Quartet landing](local-replacement/region-pairs/QuartetLanding.lean)
