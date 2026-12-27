# Assessment — the `openai/math` repository as a primary source

Companion to ledger entries C-15, C-17, C-18, C-23 and A-21.
Fetched and inventoried 2026-12-26. Rule applied throughout: the
repository is a **source, not an authority** — existence of a document
is established by fetching it; correctness of its contents is not
established by its existence, and no proof in it was independently
verified in this pass.

## What was fetched

1. **Repository inventory (GitHub API, 2026-12-26).** The repository
   `github.com/openai/math` exists and is public. Its `preprints/`
   directory listing runs to at least 887 entries (100 on the first
   API page, 787 on the second; the listing was not exhausted). Its
   recursive git tree exceeds the API's return limit (truncated at
   54,906 entries), of which 53,086 are `.lean` files, predominantly
   under `lean/ComparatorChallenges/`. A full clone was attempted and
   abandoned at ~510 MB fetched (superseded by the direct fetches
   below); the partial clone was deleted. GitHub code search requires
   authentication (HTTP 401), so **no inventory of Lean
   formalizations of the tensor-geometry papers was established** —
   recorded as not checked, not as absent.
2. **The blog's eight cited preprints all exist** as directories
   under `preprints/`, including: `Euclidean-geometry-in-the-
   asymptotic-spectrum-of-tensors-November-24-2026`,
   `Arithmetic-tensor-geometry-December-11-2026`,
   `The-matrix-multiplication-exponent-is-nine-fourths-November-24-
   2026`, `An-exponential-bound-for-sunflowers-November-24-2026`,
   `VP-and-VNP-are-different-November-23-2026`,
   `The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-
   December-11-2026`. Further related directories exist
   (`Matrix-Multiplication-Nine-Fourths-October-2-2026`,
   `The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-
   symmetric-powers-December-19-2026`, two `The-Quasi-Riemann-
   Hypothesis` entries, `Adelic-comparison-for-tensors-and-Hodge-
   filtrations-December-11-2026`,
   `Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-
   December-14-2026`, among hundreds of others).
3. **The three named papers were downloaded as PDFs** from
   `raw.githubusercontent.com/openai/math/main/preprints/<dir>/
   paper.pdf` and text-extracted (`pdftotext`):
   - *Euclidean geometry in the asymptotic spectrum of tensors*
     (OpenAI, November 24, 2026): 861,799 bytes, ~49,237 words.
   - *Arithmetic tensor geometry* (OpenAI, December 9, 2026 per its
     first page; directory dated December 11): 1,113,805 bytes,
     ~67,410 words.
   - *The matrix multiplication exponent is nine fourths* (OpenAI,
     November 24, 2026): 1,075,142 bytes, ~62,567 words.

## What the three papers actually contain (read, not verified)

- **Geometrization.** The Euclidean-geometry paper states, as its
  Theorem 1.1 ("Euclidean prices"), exactly the assignment the blog
  relies on: costs for tensors with indices placed in a real Hilbert
  space, a binary wire costing the distance, and a bit shared among
  finitely many sites costing "the mean width of their convex hull,
  normalized to give a segment its length" (for a triangle, half the
  perimeter). So the blog's geometrization premise (ledger C-15) is
  **not an invention of the blog**: it is the stated main theorem of
  the cited preprint. Its proof (~49k words) was **not** verified in
  this pass; C-15's disposition therefore stays UNRESOLVED, with the
  provenance corrected from "asserted without citation" to "stated
  as Theorem 1.1 of the fetched preprint; correctness unverified".
- **Nine fourths.** The nine-fourths paper states Theorem 1.1:
  `ω_F = 9/4` over every field `F`, for formal arithmetic circuits.
  Its abstract says the upper bound "was known" and that the lower
  bound is proved by showing a smaller exponent "would compress
  tensor networks enough to violate a lower bound for testing
  whether the entries in each of several independent lists are
  distinct". The body repeatedly routes the argument through a
  **strict-saving hypothesis** and a tripod exclusion ("Under the
  strict-saving hypothesis such a tripod cannot occur"; "Propagation
  of equality on a tripod"). Whether that hypothesis is discharged
  inside the paper was **not** determined in this pass. Ledger
  C-17/C-18 stay UNRESOLVED; the blog's one-line "appeal to an
  OpenAI contradiction argument" is, against the primary source,
  an argument of ~62k words whose load-bearing hypothesis structure
  is as just described — present, not absent; unverified, not
  verified.
- **Arithmetic tensor geometry.** States "Theorem 1.1 (Planar
  spectral functionals and the two-error bound)" and applies the
  wire-cost framework (half-perimeter costs) to Diophantine
  approximation. Read at the level of abstract and theorem
  statements only; nothing in it was checked.

## Consequences for this package

- The blog's references [1]–[9] resolve to real documents. The
  earlier provenance label "UNVERIFIED — no such papers in the
  public record" is **withdrawn** and replaced by: documents exist
  and were fetched; their mathematical correctness is UNVERIFIED.
  (Ledger C-23 carries this correction.)
- No disposition in Part I of the ledger changes class because of
  this fetch: C-15, C-17, C-18 remain UNRESOLVED, now with the exact
  location of the unproven premises (Theorem 1.1 of the geometrization
  preprint; the strict-saving route of the nine-fourths preprint).
- Obligation O-1 is sharpened, not discharged: a real verification
  pass over those two preprints — or over any Lean formalization of
  them, whose existence in the repo this pass could not inventory —
  is the decisive next step, and it is a large one (~112k words of
  proof text for the two papers alone).
