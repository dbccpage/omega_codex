# What remains for complex dimension six

The two open goals use the same local exclusion in different ways. The independent proof asks **where a hypothetical quartet must land**. The Lean witness asks **which entry of two completing bases violates unbiasedness once the Fourier reference pair is given**. [Program DAG](../derivations_dag.md)

## Independent Omega proof of $N_{\mathbb C}(6)=3$

**Statement.** Prove the open `landing` term of `noFourOfTransitionLanding`. Given four pairwise mutually unbiased bases $B_0,\ldots,B_3$, exhibit $r<s$ and a permitted change of coordinates carrying $(B_r,B_s)$ into a region with a proved quartet exclusion. Apply the same ambient transformation to all four bases. The other two then complete the selected pair. [Landing theorem](../manuscript/forced-rays/local-replacement/region-pairs/QuartetLanding.lean#L5-L19)

**Holds on (terms).** The bases are complex and six-dimensional. The Fourier–Diţă cover supplies one eligible region. Every supplementary region used by the landing proof needs its own local exclusion.

**Discharges / extends.** A local proof of landing supplies the input currently obtained from the Cárdenes Wuttig–Tindall triple classification. The existing composition lemma then rules out four bases. The tensor-product construction supplies three. [Local proof route](../derivations_dag.md#goal-local-fourier)

**Counterexamples / excluded scope.** For unitary basis matrices, the six transitions $U_{rs}=B_r^*B_s$ obey $U_{rs}U_{st}=U_{rt}$. This identity also holds for arbitrary unitary bases. A proof using it must bring in mutual unbiasedness to force a transition into an excluded region. The seven-basis Route C result takes a separate landing term.

**Lean / Rust / receipt pointers.** First seek a quartet-specific inequality or finite certificate that establishes landing while respecting the shared bases. The size of any supplementary atlas is open. A computation budget would require an estimate for that remaining cover. [Open landing obligation](../derivations_dag.md#next-ray-cover)

## End-to-end Lean witness for the Fourier family

**Statement.** For two ordered orthonormal bases $B,C$ individually unbiased to the standard basis and the same normalized Fourier-family basis, prove in Lean that some original column indices $i,j$ satisfy

$$
\left|\,|\langle b_i,c_j\rangle|^2-\tfrac16\,\right|>\tfrac1{40{,}000}.
$$

Start on the 51-label reflected tile $[-7/128,-5/96]\times[11/96,15/128]$ in turns. [Tile bounds](../../../fm/lean/MUB/ReflectedSlices.lean#L31-L34)

**Holds on (terms).** Under its parameter and matrix-collar terms, `slice_collar_no_four_mub_of_ray_cover` takes `hroot` for the five root arcs, `hray : CertifiedRay sliceS sliceHconj labels rootArcs`, and `hclique` for the checked adjacency masks. Its conclusion is `¬ HasFourMUBExtension H`. Lean already excludes the physical corner $[0,1/64]^5$. [Corner exclusion](../../../fm/lean/MUB/ReflectedSlices.lean#L215-L229) · [Slice theorem](../../../fm/lean/MUB/ReflectedSlices.lean#L254-L271)

**Discharges / extends.** Cover the entire phase domain $[0,1]^5$ for the actual rays, verify the concrete clique masks, and prove the strict physical gap for each omitted cross edge, including shared labels. Use the ordered assignments in `crossGapOfCliques` to recover the witness in the original bases. Then extend across all 725 active tiles and transport the indices through the Fourier symmetries. [Indexed gap lemma](../manuscript/forced-rays/local-replacement/ForcedRay.lean#L68-L85)

**Counterexamples / excluded scope.** Accept the authentic 51-label fixture. Recompute the digest of a false one-label cover whose graph passes the clique check, and require rejection at physical ray coverage. This tests the inference from a finite graph to actual completing rays. At $(1/2,0)$ an eligible ray misses both published label lists in their original coordinates, so the global proof must transport the bases before assigning labels. [Fixture](../code/tests/fixtures/local-witness/reflected.txt) · [Transport and counterexample](../manuscript/forced-rays/local-replacement/fourier-witness.md)

**Lean / Rust / receipt pointers.** The Rust geometry and gap checks use the same deposited input. On the reflected tile, compare five-dimensional replay with the four-dimensional projection that checks both branches for the fifth phase. Record terminal cells and elapsed time separately. On both published examples the projected verifier visited fewer terminal cells and took longer. [Replay receipt](../manuscript/forced-rays/local-replacement/fourier-witness-replay.md) · [Projection comparison](../manuscript/forced-rays/local-replacement/paper.tex#L338-L356)
