## D.1 Executive conclusion

The unrestricted strong claim is false, and the corpus-specific claim is unproved.

Unrestricted form: for arbitrary Lean declarations there is a substantially smaller set of generators, laws, and normal forms $T_i=F[\theta_i]$ reconstructing them up to mathematical equivalence, with positive net cost. This is refuted by counting and by obstruction witnesses already in the packet: a normal form that erases a distinction $q$ still needs cannot be decoded back to $q$, however small it is; and most binary strings, hence most syntactically varied declaration families, have no substantially shorter generator-plus-substitution description at all.

Corpus-specific form: the 45,527 extracted Aleph declarations, or the 190,773 awaiting Math files, admit such a system $B=(G,\Theta,C,R)$ with positive cost delta. This is **UNRESOLVED**, not supported by the reported measurements. The 49.85% Ball figure is storage reduction on 172 records by `pack_records`/`unpack_records` in `production.py`: $P_i=G[\sigma_i]$ at the level of shared subtrees and string tables. It is not $T_i=F[\theta_i]$, it is not C4 shared laws, and `search` in the production payload sets `verified_pairs` to 0. Storage reduction treated as discovery is the central confusion to reject.

Recommendation in one sentence: **continue the engineering repairs, abandon the inference from Ball compression to mathematical compression, and experimentally challenge — do not assume — the existence of law-level generators for this corpus.** Do not preserve the architecture out of courtesy: the piece to abandon is the claim, implicit in any roadmap reading, that `detect.py` candidate pairs plus `generalize.py:anti_unify` plus a packed archive constitute evidence for normal-form contracts. They do not discharge kernel replay or mathematical equivalence, by the packet's own `verification_report` distinctions.

## D.2 Established research

All references below are **unverified** — remembered, not opened in this call, per the packet instruction. No DOI/arXiv claim here should be cited without checking.

1. **"egg: Fast and Extensible Equality Saturation" — Willsey, Nandi, Wang, et al., 2021, arXiv:2104.01523 (unverified).** Equality saturation with e-graphs represents many equivalent terms in one structure and extracts a cheapest representative under a stated cost. Matters here because it is an existing system doing a large part of the stated job — equivalence-class compression with extraction — but only relative to rewrite rules already supplied and proved sound. It does not discover laws, and extraction cost is not reconstruction of mathematical content. Aleph's `anti_unify` is first-order syntactic; an e-graph would be a different, stronger mechanism, not a duplicate.

2. **"LeanDojo: Theorem Proving with Retrieval-Augmented Language Models" — Yang, Swope, et al., 2023, arXiv:2308.10637 (unverified).** Matters because Lean interaction, premise retrieval, and kernel checking already exist as infrastructure. Any Aleph claim of "verified" pairs must go through the Lean kernel, not through digest agreement in `production.py`. `verification_report` already encodes this: `digest_only` is not `full_verification`.

3. **Higher-order unification undecidability — Huet, 1975, "A unification algorithm for typed lambda-calculus," Theoretical Computer Science (unverified).** Higher-order pattern unification is decidable in restricted fragments; full higher-order unification is undecidable. Matters because `anti_unify` over Lean terms with binders, dependent types, and de Bruijn trees cannot in general decide whether two declarations are instances of one law. Syntactic anti-unification succeeds on shape; semantic instancehood is the hard problem.

4. **Kolmogorov complexity / incompressibility — Li & Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*, 1997 (unverified); Chaitin, 1966 (unverified).** Most strings of length $n$ have Kolmogorov complexity $\ge n-c$. Matters as the counting core of D.4: "substantially smaller generators" cannot exist for arbitrary families. Compression is a property of a specific corpus, never a general theorem about Lean terms.

5. **Minimum description length — Rissanen, 1978, "Modeling by shortest data description," Automatica (unverified).** Matters because MDL is the honest cost model the packet gestures at: total cost = cost of $G$ + cost of $\Theta$ + cost of residuals $R$. Ball's 49.85% counts only packed bytes against raw bytes for 172 records; it does not charge for a law library, a checker, or failed candidates. A smaller form that is harder to check can lose under MDL even while winning on storage.

6. **Anti-unification — Plotkin, 1970, "A note on inductive generalization," Machine Intelligence 5 (unverified).** Least general generalization exists for first-order terms. Matters because `generalize.py:anti_unify` inherits exactly this scope: first-order, syntactic, binder-name-erased (per `DeclRecord` in `ir.py`). It does not produce dependent-type laws, and its output satisfying a normal-form contract in `omega_engine_normal_forms/index.yaml` is a separate obligation.

No survey is offered. Each item above is used at exactly one point below.

## D.3 Comparison against Aleph

**Keep.** The production repairs at revision `e4afcfd7cca6c6d459a4a60961d7b9e7e8027dfb` are sound engineering and should be kept as engineering: `budget_exhausted` (6-hour runtime budget, no calendar deadline), `resume_reuse_decision` (all four digests must match), `verification_report` (digest-only $\ne$ full verification; independent process $\ne$ independent implementation), `package_ownership` (absent lakefile $\Rightarrow$ empty package, honestly), `classify_shards` (missing/mismatched JSONL refused), `_save_state` atomic replace. `canon_module`/`dependency_fingerprint` in `inventory.py` correctly keep `A.«B.C»` distinct from `A.B.C` and keep completeness (`closure_status`) outside the digest. `pack_records`/`unpack_records` round-trip is a real, checkable property.

**Missing.** (i) Any mathematical equivalence checker: `verified_pairs = 0` in the reported run. (ii) Kernel replay as a gate on candidate laws: `verification_report` names it; nothing in `detect.py`/`generalize.py` discharges it. (iii) A bound on the `itertools.combinations` loop at `detect.py` line 631: `bucket_pairs`' `max_pairs_per_bucket` caps emission, not enumeration — the packet states this and the architectural review records it. This is an intractability hole, not a detail. (iv) Contract evaluators: `nf.derivation.irnf` has `verification_status: absent` and no bound local evaluator; `nf.change.bqnf` likewise, with `BqnfValidator::evaluate` returning `Unsupported` for MAX/MIN per the review's reading. A detected pattern is not a satisfied contract. (v) A cost model charging for $G$, $\Theta$, $R$, and checking, per MDL above.

**Would duplicate.** Do not build a second `anti_unify`, a second `canon_module`, a second fingerprint, or a second packer. A proposal must say which existing function it calls — `bucket_pairs`, `anti_unify`, `pack_records`, `verify_archive` — and which obligation that function does not discharge. In particular, calling `pack_records` does not discharge equivalence; calling `anti_unify` does not discharge instancehood under dependent types; calling `dependency_fingerprint` does not discharge completeness.

**Existing systems doing the stated job.** Lean's kernel already decides definitional equality for elaborated terms — that is the Kernel IR view, already present. Equality saturation (egg, unverified above) already does equivalence-class sharing given sound rules. What neither does — and what Aleph has not shown — is *discovery* of the rules/laws themselves with a positive MDL delta on this corpus. That gap is the whole question.

## D.4 Mathematics

No formula below was executed in this call. The pigeonhole theorem is proved here; the undecidability statement is sketched and labelled accordingly in D.9.

**Definitions.** Let $X$ be a set of declarations (or terms), $q:X\to Q$ a protected question (a function whose value must be recoverable), $N:X\to Y$ a normal-form map, and $D:Y\to X$ a decoder.

**Theorem (obstruction / fiber constancy is not decoding).** If there exist $x,y\in X$ with $N(x)=N(y)$ and $q(x)\ne q(y)$, then no decoder $D$ satisfies $q(D(N(z)))=q(z)$ for all $z$. A fortiori $D\circ N\ne \mathrm{id}_X$ if also $x\ne y$.

*Proof.* $N(x)=N(y)$ implies $D(N(x))=D(N(y))$, hence $q(D(N(x)))=q(D(N(y)))$. If $q$ were recovered from $N$, both would equal $q(x)$ and $q(y)$ respectively, contradicting $q(x)\ne q(y)$. $\square$

This is trivial, and that is the point: it is exactly the packet's claim (3), $N(x)=N(y)$ while $q(x)\ne q(y)$, and it refutes any reading of fiber constancy (`Factors`, `Descends` in `0.2.3.1.1.TransformationDescent.lean`) as a total decoder. `Descends` is `Factors` of $p$ and $p\circ t$; `quotientStep` is an endomorphism of `Image p`. Replacing one by the other changes the statement. The compression-experiments note already says this; the theorem above is why it matters.

**Counting counterexample to the unrestricted claim.** Fix $n$. There are $2^n$ binary strings of length $n$, but fewer than $2^{n-k+1}$ descriptions (generator + substitution + residual) of length $<n-k+1$ over a binary alphabet. Hence some family of $2^n$ declarations — e.g., $2^n$ pairwise $q$-distinguished constant declarations — admits no encoding with saving $k$ bits for every member. "Substantially smaller generators for the mathematics in these files" is therefore not a theorem schema; it is a contingent property of a specific, redundant corpus. For the Aleph corpus it is **UNRESOLVED** (D.9), because redundancy of the 45,527 declarations at the *law* level has not been measured — only subtree sharing at the *storage* level has been reported, on 172 records.

**Undecidability obstruction (sketch, not executed).** Semantic equivalence of Lean propositions — "these two theorems state the same mathematical content" — is undecidable in general: given a Turing machine $M$, form propositions $P_M$ = "$M$ halts" expressed in Lean; deciding equivalence of $P_M$ with `True` decides halting. Therefore no algorithm over `DeclRecord` trees can certify all mathematical equivalences, and any `search` that claims `verified_pairs > 0` must restrict to a decidable fragment (definitional equality checked by the kernel, or equality under a stated, proved-sound rewrite system) and say so. Syntactic similarity from `anti_unify` mistaken for equivalence is precisely the failure mode this blocks.

**Cost-raising compression.** Let $c_{\text{check}}(N(x))$ be kernel checking cost of the normal form. Nothing guarantees $c_{\text{check}}(N(x)) \le c_{\text{check}}(x)$; a shared-DAG packed form can be smaller in bytes and more expensive to elaborate, unfold, or replay. The reported Ball account measures bytes, not checking time. A compression that destroys $q$ (Theorem above) or raises $c_{\text{check}}$ has negative mathematical benefit regardless of its byte count.

## D.5 Positive example

`WeightProfile.lean` (`0.4.4.0.143.WeightProfile.lean`): `SameProfile` is stated by cross-multiplication, without division. Two weight profiles $w, w'$ are identified iff $w_i w'_j = w_j w'_i$ for all $i,j$ — proportionality, checked in integers, no floating-point approximation, no division. Here the normal-form idea genuinely works at the law level: the equivalence is *stated* in the file, the check is decidable arithmetic, and the protected question $q$ = "are these profiles proportional?" is preserved exactly because cross-multiplication is the definition, not an erasure. This is $T_i = F[\theta_i]$ in miniature: one law (proportionality), many instances, exact reconstruction of the equivalence class.

Caveat, per the packet: this file does **not** state a gcd-1 primitive representative and is **not** an IRNF instance. `nf.derivation.irnf` lists gcd factor in its protected skeleton and arbitrary positive scalar multiples in its erased structure, with `verification_status: absent`. So `WeightProfile` is a positive example of a *checked equivalence*, not evidence that IRNF contracts are satisfied. A name match is not contract satisfaction.

## D.6 Negative example

The append obstruction, `0.8.1.0.8.PartitionAppendObstruction.lean`: `no_partition_append_decoder`. Assumption that fails: that a partition normal form $N$ which is fiber-constant (respects the equivalence) therefore admits a decoder appending partitions — i.e., that `Descends`/`Factors` gives a total decoder. By the Theorem in D.4, if $N$ identifies two partitions that $q$ (the append behaviour) distinguishes, no decoder exists, and the Lean file proves the relevant instance. The packet's note adds the symmetric guard: this obstruction is not a reason to delete `combine_normalizeColumn`, and the converse is also refused. Both directions of over-reading are errors.

A second, naming-level witness from the same note: `finSum_eq_period` equates a sum with `CyclePeriod.period` for `CyclePeriod.C1`; it does not mention `FiniteCochain`. Identifying those carriers because both are "period-like" is syntactic similarity mistaken for equivalence — exactly what `anti_unify` on erased-binder trees will happily propose and what only kernel replay against a stated equivalence can refuse.

## D.7 Bounded experiment

Not run. No execution is claimed.

**Inputs.** The pilot fixture named in the packet: the 12 definitional equalities from `fm/aleph_ir/pilot/Aleph_IR_NF.md` (as quoted by the architectural review; counts not recomputed here), plus the 172-declaration four-module Ball set if available under the same revision. Cap: declarations $\le 200$, bucket size $\le 50$ per bucket.

**Algorithm.** (1) Run `detect.py:bucket_pairs` with instrumentation counting *combinations enumerated*, not just pairs emitted, under `max_pairs_per_bucket` set to a fixed value (e.g. 100). (2) For each emitted candidate, run `generalize.py:anti_unify`; record the proposed $F[\theta]$. (3) For each proposal, attempt kernel replay: elaborate $F[\theta_i]$ and check definitional equality with the original `DeclRecord` type/body trees via the Lean kernel; record pass/fail. (4) Compute MDL delta: packed bytes (`pack_records`) vs. raw bytes, *minus* bytes for the law table $G$ and residuals $R$, *plus* measured kernel-check time ratio.

**Expected outputs.** A table: enumerated vs. emitted pairs; candidates proposed; candidates kernel-verified; byte delta; check-time delta. `verified_pairs` reported honestly, including zero.

**How to check.** Independent re-run of `unpack_records` round-trip; kernel exit status per candidate; `verification_report` with all four booleans set from actual checks, not defaults.

**Success.** At least one candidate law with positive MDL delta *after* charging for $G$, $R$, and checking, and with kernel replay passing — evidence (not proof) for the corpus-specific claim on this fixture.

**Failure.** Zero kernel-verified laws, or positive byte saving with negative MDL/check-time delta, or enumeration blowup (enumerated $\gg$ emitted) confirming the `detect.py:631` hole. Any of these refutes the strong reading on this fixture.

**Resource bound.** 1 hour wall clock, single process, $\le$ 200 declarations, bucket cap as above, abort on enumeration $>10^6$ combinations in any bucket. This bound is the point: the experiment must measure the enumeration the current cap hides.

## D.8 Recommendations

- **continue existing implementation** — `production.py` repairs (`budget_exhausted`, `resume_reuse_decision`, `verification_report`, `package_ownership`, `classify_shards`) and `pack_records`/`unpack_records` round-trip. Sound, checkable, honestly scoped.
- **repair existing implementation** — `detect.py`: bound or instrument the `itertools.combinations` enumeration at line 631, not only emission. Until enumerated $\le$ a stated bound, corpus-scale `search` claims are unsafe.
- **reject** — the inference from the 49.85% Ball storage figure (172 records) to C4 law-level compression, and any roadmap text that treats `verified_pairs = 0` runs as evidence for normal-form contracts. Name the piece: the claim, not the packer.
- **investigate a mathematical obstruction** — for each proposed contract (`pdnf`, `irnf`, `bqnf`), state $q$, $N$, and prove or refute $q$-preservation in the style of D.4 before any corpus run. `irnf` and `bqnf` currently have `verification_status: absent`; `bqnf` non-claims already refuse policy use and transport guarantees.
- **prototype an alternative** — equality saturation with proved-sound rules and kernel-checked extraction, as a *competitor* to `anti_unify`-only discovery, on the D.7 fixture. Do not adopt egg (unverified reference) without opening it.
- **defer pending evidence** — any corpus-scale claim about the 190,773 Math files, and any claim that the 45,527 declarations admit $B=(G,\Theta,C,R)$ with positive delta. Evidence required: D.7-style kernel-verified laws with charged MDL.

## D.9 Claim classification

- **PROVED** — The obstruction theorem in D.4: if $N(x)=N(y)$ and $q(x)\ne q(y)$, no decoder recovers $q$ from $N$. Proof given in D.4. This is a proof actually given here.
- **PROVED** — The counting bound in D.4: some families of $2^n$ declarations admit no encoding saving $k$ bits for every member. Standard counting, given in D.4. Hence the *unrestricted* "substantially smaller generators" claim is **REFUTED** as a general schema.
- **REFUTED** — "Ball storage reduction (49.85%, 172 records) is evidence of C4 shared-law compression." Refuted by the packet's own distinctions: `pack_records` round-trip is $P_i=G[\sigma_i]$ storage; `verified_pairs=0`; no kernel replay or mathematical equivalence reported. The 49.85% figure itself is **MEASURED by others, not by me** — I did not re-run it, and per instructions it is not labelled MEASURED here.
- **SUPPORTED** — `WeightProfile.SameProfile` by cross-multiplication is an exact, decidable proportionality check preserving $q$. Supported by the packet's description of the Lean file; I did not open or compile the file, so not PROVED or CHECKED by me.
- **SUPPORTED** — `no_partition_append_decoder` is an obstruction to partition-append decoding, and `Descends`/`quotientStep` are distinct statements. Supported by the packet's citations of the Lean files and compression note; not re-proved here.
- **UNRESOLVED** — Whether the 45,527 Aleph declarations admit a law-level generating system with positive charged MDL delta. No kernel-verified law count exists in the packet (`verified_pairs=0`); D.7 is the experiment that could move this.
- **UNRESOLVED** — Whether `pdnf`/`irnf`/`bqnf` contracts are satisfied by any detected pattern. `irnf` and `bqnf` have `verification_status: absent` in the packet; `pdnf` is `draft` contract status despite `established` theory status.
- **CONJECTURED** — The undecidability sketch in D.4 as applied to a *specific* formalisation of "mathematical equivalence" for Lean declarations. The halting reduction is standard in shape but the encoding into Lean propositions was not executed or formalised here; hence CONJECTURED, not PROVED.
- **CONJECTURED** — That equality saturation would outperform `anti_unify` on the D.7 fixture. Reference unverified; no experiment run.

**Non-claims.** I claim no execution, no measurement, and no Lean compilation in this call. I do not claim the Aleph corpus is incompressible — only that incompressibility of arbitrary families refutes the unrestricted claim, and that the corpus-specific claim currently has zero kernel-verified witnesses in the packet. I do not claim `pack_records` is incorrect; its round-trip property is the strongest checked thing in the packet, and it is about storage. I do not recommend abandoning the production repairs. I recommend abandoning one specific inference — storage $\Rightarrow$ laws — and subjecting the remaining corpus claim to the bounded, kernel-checked experiment in D.7 before any further architectural commitment.