## D.1 Executive conclusion

Ultra's REFUTED label rules out calling the present output of `generalize.py::anti_unify` a theorem-family generator. It does not, by itself, rule out using `anti_unify` inside Muse's bounded `SameProfile` experiment as a candidate proposer, provided the experiment supplies externally everything the packet says `anti_unify` lacks: a named family, typed substitution application, reconstruction, a cost model, and a verification hook.

The existing Aleph approach should be experimentally challenged in one particular respect: the identification of a detected anti-unification pattern with a generator `F[theta_i]` for theorems, claim (2) `T_i = F[theta_i]`, as distinct from proof-term compression claim (1) `P_i = G[sigma_i]`. It should not be continued under that identification, and it need not be abandoned as a candidate-generation component.

In particular, `WeightProfile.lean`'s `SameProfile`, stated by cross-multiplication without division, is not an IRNF instance per the packet. A bounded experiment on `SameProfile` therefore cannot claim satisfaction of `nf.derivation.irnf`, whose protected skeleton includes carrier, primitive weights, total mass, and gcd factor, and whose `verification_status` is `absent`. Name-matching `SameProfile` to IRNF is refused.

## D.2 Established research

All references below are marked unverified: none was opened in this call, per the packet instruction that a remembered but unopened reference must be marked unverified.

- "A Note on Anti-Unification" — Gordon D. Plotkin, 1970. No DOI/arXiv supplied here. Unverified. Matters because anti-unification classically produces a least general generalization for first-order terms under syntactic substitution; that is a statement about term patterns, not about typed theorem families, kernel reconstruction, or cost.
- "Transformational Systems and Applied Partial Functions" — John C. Reynolds, 1970. No DOI/arXiv supplied here. Unverified. Matters because it is the other classical source for anti-unification / generalization; again, the classical result does not by itself supply dependent typing, proof reconstruction, or a description-length account.
- "Minimum Description Length Principle" literature, e.g. Jorma Rissanen, 1978, "Modeling by shortest data description," Automatica. DOI not supplied here. Unverified. Matters because a generator claim in the packet requires positive cost delta: `Decode(B,i)` equivalent to declaration `i` with `B = (G, Theta, C, R)`. A pattern without a cost account cannot discharge that.
- Equality saturation / e-graphs, e.g. Max Willsey et al., "egg: Fast and Extensible Equality Saturation," Proc. ACM Program. Lang. 2021, arXiv:2104.05068 (unverified). Matters only as a named starting point in the packet for proof-producing rewriting with equivalence checking; not adopted here, and not evidence that `anti_unify` candidates are equivalences.

No survey is offered. The relevant established point is narrow: anti-unification gives a syntactic generalization operation; turning it into a theorem-family generator requires additional typed, semantic, and economic obligations that the classical operation does not state.

## D.3 Comparison against Aleph

What should be kept, per the packet at revision `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb`:

- `detect.py::bucket_pairs` and `generalize.py::anti_unify` as candidate generation only. The packet notes `bucket_pairs` walks `itertools.combinations` at line 631 and `max_pairs_per_bucket` bounds emission, not the loop; candidate generation is not verification.
- `production.py::pack_records` / `unpack_records` for the C0 storage account: shared DAG, string table, literal encoding, smallest encoding that unpacks to the same canonical records. This discharges record reconstruction for storage, not mathematical equivalence. The packet states `search` sets `verified_pairs` to 0.
- `production.py::verification_report` distinctions: `digest_only` is not `full_verification`; `independent_process` is not `independent_implementation`.
- `inventory.py::canon_module`, `dependency_fingerprint`, and `ir.py::DeclRecord` / `exact_key` / `type_key`: binder names are erased from trees and kept in binder lists, so structural identity after erasure must not be confused with kernel identity.

What is missing for a generator claim, exactly as Ultra and the third recorded response state:

- No substitution application: `anti_unify` returns a pattern; nothing in the packet shows applying a typed substitution `theta_i` to a generator `F` to reconstruct `T_i`.
- No typing discipline: the function is first-order and untyped, while `DeclRecord` trees contain sorts, pi, lambda, let, and de Bruijn variables whose well-typed instantiation is a kernel obligation, not a syntactic one.
- No cost model: no comparison of `|G| + sum |theta_i| + |C| + |R|` against the unpacked baseline, of the kind `pack_records` performs for bytes but which has not been stated for theorem families.
- No verification hook: no kernel replay or mathematical-equivalence check attached to a candidate pair. `verification_report` can express that these are false; it cannot make them true.

What would duplicate an existing function: re-implementing byte-level sharing inside a putative theorem generator would duplicate `pack_records`; re-implementing digest checking would duplicate `classify_shards` / `resume_reuse_decision`; re-implementing candidate enumeration would duplicate `bucket_pairs`. A proposal must say it calls `anti_unify` for proposals and `pack_records`/`unpack_records` for the storage account, and name the obligations neither discharges: typed instantiation and equivalence.

## D.4 Mathematics

Definitions (stated, not executed):

- A theorem-family generator for a family `{T_i}` is a tuple `B = (F, Theta, C, R)` with `F` a typed generator term, `theta_i` a typed substitution, `C` a checker, and `R` a reconstruction, such that for every `i`, `C` accepts and `R(F[theta_i])` is kernel-equivalent to `T_i`, and total cost is less than the cost of listing the `T_i` separately.
- `anti_unify(t1, t2) = (g, sigma1, sigma2)` in the first-order sense: `g` is a least general generalization with `g[sigma1] = t1`, `g[sigma2] = t2` syntactically, for first-order terms `t1, t2` over a signature with variables.

Counterexample to "present `anti_unify` output is a generator" (proof by inspection of the stated signature, not by execution):

Take any two `DeclRecord` type/body trees `t1, t2` that differ only in a binder name. Binder names are erased from trees per the packet, so `t1 = t2` as trees and `anti_unify` returns `g = t1` with identity substitutions. The output carries no `theta_i` distinguishing the declarations, no typing derivation, and no cost. Hence the output alone does not satisfy the definition above: there is no `F`, no typed `Theta`, no checker `C`, and no reconstruction obligation discharged. This refutes the identification of present output with a generator. It does not refute using `(g, sigma1, sigma2)` as input to a further typed instantiation and checking stage, because that further stage is precisely what is missing.

Separate note on `SameProfile`: cross-multiplication `SameProfile(a,b) <-> a1*b2 = a2*b1` (schematically, for weight pairs) is a relation, not a primitive representative. Pairs `(2,2)` and `(1,1)` satisfy the cross-multiplication relation, but `WeightProfile.lean` does not state a gcd-1 primitive representative, per the packet. Therefore `SameProfile` is not an IRNF instance: IRNF's protected skeleton includes gcd factor and primitive weights, which `SameProfile` does not supply. Any formula here is stated, not executed; no Lean proof is claimed in this response.

## D.5 Positive example

Bounded positive use, consistent with Muse's proposal and not claimed as run: take the `SameProfile` declarations in `fm/lean/Aleph/0.4.4.0.143.WeightProfile.lean` as the named family. Feed pairs of their `DeclRecord` trees to `anti_unify` purely to propose a common pattern `g` with substitutions `sigma1, sigma2`. Then, outside `anti_unify`, attempt typed instantiation: check that `g[sigma_i]` is well-typed in the kernel sense and reconstructs the original record via `unpack_records` after `pack_records`, and record byte cost. If reconstruction and typing succeed for the named family and cost is positive, `anti_unify` has served inside the experiment as proposer. The generator, if any, is the augmented tuple `(g, typed Theta, checker, reconstruction)`, not `anti_unify`'s raw output. This example is a design, not an executed result.

## D.6 Negative example

Obstruction: let `t1, t2` be trees that are syntactically anti-unifiable at first order but whose differing subterms occur under a pi-binder with different sorts, or under de Bruijn indices that shift under substitution. First-order anti-unification, being untyped and binder-insensitive beyond the erased tree representation, can return a pattern `g` whose instantiations `g[sigma_i]` are not well-typed kernel terms, or are well-typed but not the original declarations once binder lists from `DeclRecord` are restored. The failing assumption is that syntactic least general generalization over erased trees lifts to typed generalization over kernel terms. A second, packet-level obstruction: even if instantiation succeeds, identifying the resulting `SameProfile` pattern with IRNF fails, because IRNF requires a gcd-1 primitive representative and protected gcd factor that `SameProfile` does not state. Name match is not contract satisfaction.

## D.7 Bounded experiment

Not run. No execution is claimed.

- Inputs: the `SameProfile`-related declarations from `WeightProfile.lean` as exported `DeclRecord`s (via the existing pipeline), plus `anti_unify` from `generalize.py` and `pack_records`/`unpack_records` from `production.py`. No Math corpus, no estate re-run.
- Algorithm: (1) enumerate candidate pairs with `bucket_pairs` under an explicit pair cap and a wall-clock bound well under the 6-hour `DEFAULT_RUNTIME_BUDGET_S`, recording that the cap bounds emission, not the combinations loop; (2) run `anti_unify` on each pair to obtain `(g, sigma1, sigma2)`; (3) attempt typed substitution application and kernel-level reconstruction of each original record, restoring binder lists; (4) compute cost: packed bytes via `pack_records` versus raw record bytes, plus pattern and substitution sizes; (5) emit a `verification_report` with `record_reconstruction`, `kernel_replay`, and `mathematical_equivalence` set only if actually checked.
- Expected outputs: a table of candidate pairs with status in {reconstructed-and-typed, syntactic-only, ill-typed instantiation, cost-negative}, and byte counts. No claim of IRNF satisfaction; `SameProfile` is treated as its own bounded family.
- How to check: `unpack_records(pack_records(records))` equals canonical records; kernel replay of reconstructed declarations; independent re-derivation of `SameProfile` by cross-multiplication.
- Success: at least one pair reconstructs with typed substitutions and positive cost delta, with all four verification flags honestly reported. Failure: all candidates are syntactic-only or ill-typed, or cost delta is non-positive. Either outcome is informative; failure refutes the augmented-generator hypothesis for this family, not the usefulness of `anti_unify` as proposer elsewhere.
- Resource bound: single module, pair cap stated in advance, timeout enforced via `budget_exhausted` with an explicit small `budget_s`, no resume across runs (`resume_reuse_decision` requires all four digests equal).

## D.8 Recommendations

- repair existing implementation: Stop describing `anti_unify` output as a theorem-family generator in documentation and reports; relabel it as a first-order candidate proposer. This is a naming/claim repair, not a code change to the algorithm.
- continue existing implementation: Keep `pack_records`/`unpack_records` and `verification_report` distinctions as the storage and honesty layer; do not let byte-level compression (C0) be cited as evidence for shared laws (C4).
- prototype an alternative: Run the bounded `SameProfile` experiment in D.7 with typed instantiation, reconstruction, and cost supplied externally to `anti_unify`.
- investigate a mathematical obstruction: Determine whether typed anti-unification over `DeclRecord` trees with binder lists restored has a least general generalization at all for the `SameProfile` family, or whether dependent typing forces a set of incomparable generalizations.
- defer pending evidence: Any corpus-scale generator claim over the 45,527 declarations or the 190,773 Math files, pending the bounded experiment and a stated cost model.
- reject: Reject the identification of `WeightProfile.lean` / `SameProfile` with `nf.derivation.irnf`, and reject treating `digest_only` or same-process round-trip as mathematical equivalence.

## D.9 Claim classification

- "The present output of `anti_unify` is a theorem-family generator": REFUTED. Basis: D.4 counterexample by inspection of the stated first-order, untyped signature and absence of substitution application, cost model, and verification hook in the packet. No execution claimed.
- "Ultra's REFUTED label rules out using `anti_unify` as a proposer inside a bounded `SameProfile` experiment with externally supplied typing, reconstruction, cost, and checking": REFUTED as a reading of the label. The label targets the identification of present output with a generator; it does not logically exclude a component use. Classification of the label's scope is SUPPORTED by the packet text; the success of such an experiment is UNRESOLVED.
- "`WeightProfile.lean`'s `SameProfile` is an IRNF instance / satisfies `nf.derivation.irnf`": REFUTED. Basis: packet statement that the file states `SameProfile` by cross-multiplication, does not state a gcd-1 primitive representative, and is not an IRNF instance; IRNF `verification_status` is `absent`.
- "An augmented pipeline (anti_unify + typed instantiation + reconstruction + cost) yields a generator for the `SameProfile` family with positive cost delta": UNRESOLVED. No experiment was run; no measurement made.
- "C0 subtree/byte sharing is evidence for C4 shared laws": REFUTED as stated in the packet's conjectural list; byte compression via `pack_records` does not entail theorem-family generation. The reported 49.85% four-module figure is MEASURED only in the packet's preserved baseline, not measured here, and is not re-claimed.
- Non-claims: No PROVED Lean theorem is asserted; no CHECKED execution is asserted; no MEASURED figure is newly asserted; no corpus-scale claim is made; no authorization to change architecture, add a normal-form contract, or launch a corpus run is asserted or implied.