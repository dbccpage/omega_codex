# Final release review, v6.9.26

This is an AI-assisted mathematical, software and publication review. It is not
journal acceptance, an independent referee report, or a proof of every program.
The canonical manuscript is `projection_obstruction.md`; the six-page journal
companion gives a focused account of the signed-cycle result. The external
standalone receipt binds the exact ZIP tested after final assembly.

## Scientific review

The review followed the entire manuscript, including its proofs, embedded Python,
references and supplemental formalization. The main distinctions are preserved:
an affine-chart statement is coordinate dependent; a product retraction is not a
nearest-product projection; the edge tally is not the global trace norm; observer
visibility depends on declared observations; numerical candidates are not certified
primal/dual optima; and physical Hilbert-space assumptions are not derived here.

The local `24 g^2 t^2` remainder follows from the displayed derivative estimates.
Higher matrix Taylor terms retain their norm remainder. The fixed-model finite
onset certificate does not imply a uniform cutoff for arbitrarily large systems.
The pure-state orthogonal-sector calculation requires site-factorized input;
the counterexample for internally entangled clusters remains explicit.

At cancellation the linear-entropy coefficients were independently reconstructed
from the four Hamiltonian amplitudes through eighth order. This checks the tilted
initial state, vanishing quartic term and eighth coefficient, separately from the
rational cosine-remainder proof. The certified continuous endpoint is `2658/4096`;
the next grid value exceeds one percent. The two computations have distinct roles.

The signed-cycle proof counts the even-degree odd-multiplicity subgraph in a
moment. At the shortest changed-cycle length only a simple cycle can contribute.
Distinct cycle monomials prove generic attainment for independent positive bond
magnitudes. Tied magnitudes can cancel. The ring formula and two independent exact
endpoint calculations give square `1/8` and hexagon `-1/32` gaps. The sufficient
Hoeffding design costs grow as `4^ell`; no universal sampling lower bound is claimed.

The square counts remain historical Qiskit Aer simulations with synthetic noise.
All counts and simultaneous intervals are checked. The hexagon is exact ideal
arithmetic. The million-site results use proved local measurement reductions;
they are not full million-qubit state-vector simulations or hardware experiments.

## Stack repairs and review coverage

- The five recent claim groups are explicit in both ledgers, the dependency inventory
  and the producer/independent-verifier disposition maps. Their general written
  proofs are not silently counted as executable theorem certificates.
- The Taylor ledger's initial state and endpoint were corrected. A fixed-edge
  witness check was hardened against substring forgeries and nonfinite values.
- All retained files receive format, identity and role review. Python sources and
  notebook cells are parsed; all CSV/JSON records are read and checked through the
  relevant exact/statistical replays. The portable suite exercises unit, negative,
  mutation and integration cases. Seven notebooks' 32 code cells run in sequence.
  Interactive widget behavior is not a browser-tested claim.
- Historical contracts and score records retain their exact raw histories, with
  separate current-source bindings. They are not newly assigned L4 scores. Parked
  and historical Lean files retain their explicit limitations. Fresh compilation
  covers the 20 supplemental declarations and three sign-product declarations.
- Both `.tex` manuscripts (`projection_obstruction.tex` and `docs/physical_review_a/manuscript.tex`) are regenerated from `.md` with Pandoc 3.7.0.2, and both PDFs (`projection_obstruction.pdf` and `docs/physical_review_a/manuscript.pdf`) are rebuilt with Tectonic 0.17.0 (`--untrusted --only-cached --keep-logs`, `SOURCE_DATE_EPOCH=1794700800`, `FORCE_SOURCE_DATE=1`), passing `build_paper_artifacts.audit_log()` with zero missing characters and zero overfull boxes over 10pt; `docs/physical_review_a/cycle_comparison.pdf` retains the upstream `TFQM/main@8a8c0e14e` ReportLab vector figure (`reportlab` is absent on this host, while `cycle_comparison.csv` is tested by `code/tests/test_figures_match_claims.py`).
- In Omega Codex, Rust numerical pilots (`code/rust/entropy_taylor.rs`, `code/rust/graph_state_timing.rs`) and republication/PRA/QPU Python drivers (`code/republication/`) are consolidated under `code/`, with the prepared 117-circuit QPU protocol (`docs/republication_evidence/qpu_protocol.md`, `qpu_plan.json`, `code/republication/qpu_experiment.py`) retained as an unexecuted hardware design pilot and covered in `code/tests/test_republication_review_regressions.py` (alongside `verify_evidence.py` and the Rust pilot CSV invariants). Both Rust pilots compiled offline against sibling `anomalon`'s `linear_algebra` (`hermitian_eigen.rs` SHA-256 `b5a6ee9d...`) and reproduced `entropy_sweep.csv` and `graph_state_timing.csv` byte-for-byte (LF-normalized).
- Both rebuilt PDFs and `cycle_comparison.csv` match the updated SHA-256 digests in `docs/pdf_build_receipt.md`; Poppler page-image inspection was run on the upstream `8a8c0e14e` base, while the local Tectonic 0.17.0 rebuild verified compilation, log glyph/margin checks, and page counts (84 and 6).
- The sibling inventory is moved out of the introduction. Stale references and
  scope statements are repaired. The bibliography distinguishes primary literature,
  contextual companion notes and private historical sources. Substantive use of
  ChatGPT/Codex is disclosed; a fully integrated Omega Engine is not claimed.

The full portable suite is the release gate. Eleven native integration tests are
deliberately deselected because the external host is not included. The native
profile and a whole historical Lean rebuild are not claimed. Test coverage for
the exact ring module is separately scoped; no whole-package 100% coverage or
mutation-adequacy claim is made. Hashes establish custody, not mathematical truth.

## Reproduction

Follow [the package guide](../README.md) to verify before regenerating manifests.
The external `standalone_verification.json` records final archive identity,
commands, exit codes, run times and test totals. The checks can support a Zenodo
preprint release; PRA selection and peer review remain separate judgments.
