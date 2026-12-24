# When does classical action give an exact quantum wave?

Jeremy H. Carroll · Research manuscript 0.3 · 20 November 2026

The [full paper](paper.md) asks which real potentials on a line allow direct classical branches to solve the Schrödinger equation for every point source at sufficiently short times. For a stationary $C^4$ potential and a locally uniform initial momentum density, the answer is exactly the potentials of degree at most two. The proof tests only the ray launched from rest at each source. It permits an amplitude that varies with position.

## Reading the paper

| Start here | What it establishes |
| --- | --- |
| [Theorem 3.1](paper.md#point-source-classification) | The flow Jacobian supplies two tests. The first detects the fourth derivative of the potential. The second excludes a genuine cubic. |
| [Quartic example](paper.md#a-point-source-in-a-quartic-potential) | A regular central ray has an exact defect proportional to time squared. A fixed smooth weight can cancel it at a chosen time. |
| [Gaussian comparison](paper.md#gaussian-error) | A normalized prepared state has an exactly computable wave distance and a sharp initial error rate. |
| [Dirichlet box](paper.md#the-box-as-a-propagator) and [finite step](paper.md#a-common-energy-at-the-potential-step) | Reflection, source normalization, total energy and matching are tested independently against two published examples. |
| [Appendix A](paper.md#endpoint-check) | An independent endpoint-action calculation checks the two short-time coefficients. |

The [claim ledger](paper_claim_ledger.md) identifies what is proved, checked, supplied, reported or open. Its [YAML counterpart](paper_claim_ledger.yaml) gives each claim’s terms, dependencies, evidence and limit. The [change log](paper_change_log.md) identifies the additions to the merged working draft.

## Reproducing the evidence

For the downloadable edition, extract the ZIP with its folders intact. The root `REPRODUCTION.json` gives the exact Omega revision and each file’s SHA-256. The package includes the reviewer’s Newton-flow calculation, both Cargo manifests and lockfiles, the three test fixtures, and the cited Lean sources, imports and receipts. [Reproduction instructions](TEST_READY.md)

The experiment includes a [copy of the Rust crate](code/rust/Cargo.toml) with the two paper-specific test files and its own dependency lock. Both this copy and the [workspace crate](../../../../code/rust/src/classical_action_wave/Cargo.toml) read the same historical DAG fixtures. The [reproduction guide](TEST_READY.md) gives both Cargo commands along with the symbolic checks and figure instructions. The [source map](source_map.yaml) locates the original Lean derivations, receipts, TFQM revision, earlier notes and publisher PDF.

The direct-branch classification is a written theorem. Equality of an all-branch propagator for a general potential remains open here.
