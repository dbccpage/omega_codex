# Anomalon | What survives a change of presentation?

**Verdict.** The strongest idea in the fourteen documents is that a system can learn which differences to retain by discovering how a future use defeats a present summary. The largest gap is deciding when that lesson applies somewhere else. Someone who supplies the correct correspondence between two presentations may already have done the hard part. A system that learns must be able to recover the part of that correspondence it needs, or give a reason why it cannot.

This review follows the arguments across the fourteen uploaded Markdown files. File references use their original line numbers, counting from 1. The review distinguishes a proposed test, an author’s report, a direct mathematical argument, a finite rerun and a Lean check. I scanned the full texts for claims and corrections, examined the arguments and code relevant to the foundation, and independently checked selected results. I did not reproduce every embedded program, timing, external theorem or match score.

## What changes in the foundation

| Earlier formulation | Where it falls short | Revision |
|---|---|---|
| Find what a report erased. | Correct per interpretation can still mean unusable by the reader. | Include every possible interpretation in the cases. Give the reader only the evidence it actually receives. |
| Find two incompatible outputs. | Different valid proofs can satisfy one statement. Even pairwise agreement can mislead. | Check for a common acceptable output across every case sharing an observation. |
| Group by all protected observations. | A static grouping may break on substitution. There can be several incomparable solutions. | For exact observations prove closure under the protected continuations. For several acceptable outputs require a separate leastness argument. |
| Add an observation that separates all bad pairs. | A perfect probe can be the answer in disguise. | Specify who can obtain it, from what source, under which alignment and at what cost. |
| Reuse a successful repair on the next corpus. | A cached verdict can become wrong even when the underlying strategy still works. | Transfer the procedure, its conditions and a counterexample to misuse. Check the new payload under the new agreement. |

### The decisive counterexample and its repair

`v006.md` CM1 gives reports `r = 001` and `s = 011` on two separate triples. The target on the first triple is `q = 010`. For bridge `b`, the reader sees `P_b(i) = (r[i], s[b(i)])`. Enumeration gives the following. The middle column lists observations in role order.

| Bridge | Reports | Recover q if the bridge is known? | Read s at partners of roles 0 and 1 |
|---|---|---|---|
| 012 | 00, 01, 11 | Yes | 01 |
| 021 | 00, 01, 11 | Yes | 01 |
| 102 | 01, 00, 11 | Yes | 10 |
| 120 | 01, 01, 10 | No | 11 |
| 201 | 01, 00, 11 | Yes | 10 |
| 210 | 01, 01, 10 | No | 11 |

Restrict attention to the four successes. With `012`, report `00` means answer 0. With `102`, the same report means answer 1. This refutes the passage from `∀ b ∃ decoder_b` to `∃ decoder ∀ b` even if every allowed bridge is good. It leaves the per-bridge claim intact.

For a good bridge the missing bit is `t = b⁻¹(0)`, either 0 or 1. On input `(u,v)` return 0 if `u=1`, otherwise return `t` if `v=0` and `1−t` if `v=1`. Constant metadata fails, so one bit is optimal among unrestricted fixed bridge labels. The label count alone gives no source.

**A realizable repair under additional access.** Allow a query at a named first-side role `j` returning `s[b(j)]` under the current bridge. On the four good bridges query 0 once. It returns exactly `t`. On all six, audit the bridge before receiving a particular target by querying 0 and, if the answer is 1, querying 1. The table gives the complete rule. Three possible reusable outcomes require at least two binary replies in the worst case. There is no lower bound here on every per-instance answer. An input beginning with 1 already forces answer 0. The query access, orientation of roles, stability of the bridge and authenticity of replies are extra assumptions. CM1 alone grants none of them.

This also gives a negative control for learning. Keep the successful bit 0 from `012` and reuse it under `102`. At role 1 the resulting answer is wrong. Carry the query procedure across and run it again under `102`. The correct bit is now 1. **The useful invariant is a way of finding a distinction whose value changes.**

### What survives in general

Let `X` be the cases the auditor must consider. A case can include an unobserved bridge. Let `V` be what the reader sees and `A(x)` the acceptable outputs. For every realized report `r` form the intersection of `A(x)` over all `x` with `V(x)=r`. One fixed decoder exists exactly when every intersection is nonempty. Necessity follows by taking the decoder’s answer. Sufficiency chooses a common answer per realized report. The general Lean proof uses choice. For finite, explicitly listed, decidable outputs, intersect and return an actual survivor. A typed refusal must not be included among acceptable answers unless the agreement permits it.

With singleton answer sets a pair suffices. With `{1,2}`, `{0,2}`, `{0,1}` the three pair intersections are nonempty and the full intersection is empty. Each partition that merges just one pair is adequate and irreducible. A least adequate partition would merge all three and fail. Even finite witnesses are conditional in general. If case `n` accepts all natural numbers greater than `n`, every finite subfamily has an answer while the entire family has none.

For exact outputs with a bridge label, draw an edge between two bridges whenever some common report would require different answers. Include loops. An adequate label must separate each edge. Conversely, separating them makes equal labeled reports demand equal outputs. Thus a loop prevents any repair by bridge labels alone. Without loops the finite minimum label count is the chromatic number, provided arbitrary labels are allowed. With several acceptable outputs a forbidden group can require three or more bridges. A graph of pairwise conflicts then loses information.

The general common-answer and exact label conditions, three-case failure and blind first move are [checked in Lean](AnomalonTransfer.lean). The minimum-label corollary, infinite example and acquisition bound are direct arguments. The [independent rerun](anomalon_checks.py) covers the six bridges, the conditional query procedure and selected Symbol Game and synthesis claims.

## Claim review by source

### 1. `aleph_and_witnessed_choice.md` · lines 15–34, 67–95, 114–128, 206–211

**Keep.** A collision refutes any decoder confined to the same report. The document correctly asks for a stronger argument against a class of competitors.

**Tighten.** For a separation by collisions, supply one admissible winning construction correct on the entire domain. For each competitor exhibit a clash on everything it can observe. The pair can depend on the competitor. For XOR, a reader of only the first bit loses `00/01`, a reader of only the second loses `00/10`. No distinct pair defeats both projections at once. This argument does not defeat a reader of both bits. A class constrained by time may fail despite injective observations, so collisions alone are an incomplete method for those lower bounds.

**Repair.** Keep the decoder on realized reports. An empty input domain with a singleton report type and empty answer type has no total decoder on the entire report type. Equal fibers imply the same distinctions up to recoding on the images. Integer maps `x` and `2x` have different images. Adjoining `q` to the report is a mathematical upper bound. It can cost the entire solution to construct.

### 2. `v000.md` · lines 716–737 and 849–872

The starting language gives no rule interpreting the proposed judgments. That licenses “underdetermined by this start.” The text already cautions against reading this as a formal undecidability result. Its stronger suggestion that significance needs two differently judged inscriptions imports a contrast requirement. Name the intended task first. Separating alternatives needs contrast. Issuing one positive warrant may not.

### 3. `v001.md` · lines 1062–1105 and 1410–1417

The singleton positive judgment correctly defeats the universal two-candidate requirement. Its host supplies a judgment, so it cannot establish a foundation without supplied interpretation. Two criteria requiring 0 and 1 of one unindexed answer conflict. Returning both with indices answers a revised demand. Keep the old demand in the record. A witness, a warrant to infer and permission to act are three distinct commitments.

### 4. `v002.md` · lines 570–601 and 755–776

One can apply a recognition rule repeatedly without tracking a particular persistent bearer. Reapplying the same rule across contexts still needs a justification of scope. Removing the words for comparison can make a claim inexpressible in one language. It cannot show the claim false in every extension. Treat analogies to perception and model behavior as hypotheses. Record what the recognition procedure consumes and which variations leave its verdict unchanged.

### 5. `v003.md` · lines 160–173 and 242–277

In symmetric local presentations the presence of a contrast can transfer even when its orientation is unknown. With all bijections permitted on two size-`n` displays there are `n!` candidate correspondences. A designated endpoint pair leaves `(n−1)!`. This says how much ambiguity remains under those assumptions. A reusable criterion, a particular checker and a persistent bearer require separate evidence. Ask which distinctions among the candidate correspondences actually change the required output.

### 6. `v004.md` · lines 155–175, 195–223, 263–273 and 317–347

**A local logical reversal.** Line 221 calls a nonconstant verdict across renamings invariant. Invariance means constant on each orbit. Independent permutations of the two sides carry any bijection to any other. Hence there is only one orbit and the final constant-verdict conclusion survives. Mark one endpoint on each side and restrict the permutations to fix the marks. For `n≥2` there are now two orbits, according to whether the marks meet. A nonconstant invariant can separate those orbits. This supplies a repair within that family of markings. It gives no absolute cheapest symmetry breaker. Read the no-contrast warning in light of the singleton in `v001`.

### 7. `v005.md` · lines 178–234, 282–288 and 313–355

For conventions on a common domain, a consequence decodable through each convention separately is constant on the equivalence closure of the union of their kernels. Each equality propagates along a chain. Conversely, being constant on each kernel defines a decoder on that convention’s image. Seeing aligned reports simultaneously instead retains the intersection of kernels. A hidden convention is a third situation. Identity and bit flip are both injective, yet the unlabeled bit 0 can require either original bit. Also, the positions in `AB` and `AC` are available only under a reading convention. Record which reading, comparison and indexing rules the user of the representation receives.

### 8. `v006.md` · lines 347–441, 542–557 and 594–640

**Keep the collapse at its stated scale.** With all bijections between equally sized finite sides and a collision in the second report, any first-side pair merged by the first report can be sent to that collision. Consequently recovery for every known bijection forces the target to factor through the first report. The converse ignores the second report. Restricting bridges or making the second report injective removes this proof. The six-row analysis above adds the hidden-bridge question.

**Repair CM3 and CM4.** The two examples with gap 2 really have component sizes `3+1` and `2+2`. Both full collision graphs are disconnected because 4 is isolated in X. Connectivity differs if the vertices are just the two nonsingleton blocks and adjacency means overlap. Define the graph. The inference from `x=y` and `x=0` fixes `y` in one direction. For genuine pruning on both sides, take allowed values `{0,1}` and `{1,2}` and impose equality. Both reduce to `{1}`. The shared equality and common comparison of values are supplied. This illustrates mutual constraint without deriving the joint language.

**The closing question in v006.** Lines 594–640 test independent relabeling of outcomes as a proxy for an unknown bridge. These are different operations. Relabeling changes the names of visible outcomes. Re-pairing changes which observations occur together. On a full product of bare labels the independent permutation action is transitive, so an invariant output with fixed labels is constant. Structured reports can instead expose invariant local properties. Neither case settles every possible account of reciprocal constraint. In particular, the anchor procedure above assumes a joint query and cannot derive it from bare reports.

### 9. `0_aleph_38_initial_prompt.md` · lines 29–72, 117–131, 185–206 and 1072–1133

The opening challenge is sound. Appending 1 to 0 and 1 gives 01 and 11. The original counts agree and the new counts differ. The quotient proof later in the prompt works for exact, jointly comparable answers with no constraints on the decoder. The bit formula requires a finite nonempty quotient and fixed-width binary codes. Under a composition demand one must include all protected contexts or prove stability separately.

For a counterexample to turning this into a computational saving, the parity of 38 independent input bits has just two answer classes. A deterministic exact algorithm with only coordinate reads must inspect all 38 bits on every path. Flip an unread bit to see why. A 38-character alphabet buys a wire convention. Grammar, parsing, operation semantics and access to observations are further resources. An aspiration to discover new summaries or remove exponential work remains a challenge to meet.

### 10. `0_aleph_38_synthesis.md` · lines 136–150, 339–346, 789–882, 922–944, 1090–1137 and 1286–1302

Preserve the distinction between refusal, obstruction and exhausted search. Preserve the cost vector and the requirement to invalidate changed assumptions. The following are concrete repairs to the proposed design. They have not been applied to any upstream source.

| Location | Weakness or counterclaim | Required behavior |
|---|---|---|
| 1392–1411 | A relative `.calculus` import assumes a package layout. The excerpt alone is insufficient as a standalone run. | Declare the modules, versions and entry point. Report actual runs separately from proposed runs. |
| 1858–1874, 2723–2735 | A ternary alphabet requested through length 6 is capped at 4 in the equivalence search. A full capped sweep visits 121 words versus the requested 1,093. Larger alphabets get a cap of 3. The receipt interpolates the requested bound. | Record the exact completed range, alphabet, mode, exclusions, stopping reason and work. An unfinished sweep cannot certify the requested range. |
| 2632–2643 | A cache hit returns `answer_digest` as a value. A digest cannot reproduce a proof, an integer or a prior refusal. | Retain or retrieve the typed outcome, verify binding to the current input, run, demand, dependencies and checker, and replay. Return a miss if only a digest remains. |
| 2479–2534 | Passing one CHSH orientation is a necessary test in the general local-realizability request. The narrower field `local_compatible_on_chsh` must stay narrow. | Mark the full request unresolved, produce a valid local mixture or exhibit a separating inequality. Use exact arithmetic for a mathematical certificate. |

For the last row take binary settings and outcomes `a,b ∈ {−1,1}`. Let `E=(1,1,−1,1)` in order 00, 01, 10, 11 and put `P(a,b | x,y)=(1+ab E_xy)/4`. The table is normalized, nonnegative and has uniform marginals. The tested combination `E00+E01+E10−E11` is 0. The combination `E00+E01−E10+E11` is 4, while every one of the 16 local deterministic assignments gives absolute value 2. Convex mixtures cannot reach 4. The independent checks use exact fractions. This challenges the sufficiency of one orientation for a general table.

**Linear result.** For feasible `Ax=b` over a field in finite dimension, with all scalar linear probes of the unknown allowed, the least number for exact recovery of `Qx` is `dim Q(ker A)`. Indeed the restriction of the probe map to `ker A` must have kernel contained in the kernel of the restricted `Q`. Rank gives the lower bound. Take coordinates of the ambiguity in a basis of `Q(ker A)`, extending coordinate forms to the output space, for the upper bound. If only coordinate reads on the input are permitted, let `A=0` and `Q(x)=x₁+x₂` on rational pairs. One arbitrary linear probe suffices but two coordinate reads are required. Always state which operations can be learned or purchased.

### 11. `1_gemini_neon_high.md` · lines 3990, 4065 and 5723–5844

The later correction to the seam calculation is valuable. For a pattern of length `m>0` take a saved suffix of the left block and prefix of the right block, width `k≥m−1`. Form their concatenation and let `c` be the actual saved left length. Add to the two internal counts only matches starting at `i` with `i<c<i+m`. Any crossing match uses at most `m−1` letters on either side. Counting the entire window can count internal matches twice. Using `k` as the cut fails when the left side is short. For pattern 01 and width 2, `0|10` crosses once, `0|01` has one internal match. Both totals are 1. Explicitly handle zero-width suffixes since Python’s `w[-0:]` returns the whole word.

The closing challenge is `(1010)^N` for pattern 101. For positive `N` it is `(10)^(2N)`, with one match at each starting 1 except the last. At `N=10¹²` the answer is **1,999,999,999,999**. This is a direct count.

### 12. `1_gemini_neon_xhigh.md` · lines 1543–1602 and 1621–1634

This submission supplies the strongest transferable mathematical argument of the four. Fix a nonempty pattern `p` of length `m` and count overlapping occurrences. For each incoming matched proper-prefix length `s`, the block summary `T_w(s)` gives the outgoing length and number of completions. Composition threads the state and adds counts.

**Proof with the implications in order.** Equal maps give equal counts in all left and right contexts by composition. If the maps differ at `s`, prepend `p[:s]` to reach that state. Different counts are exposed with an empty suffix. For equal counts and outgoing lengths `j>k` append `p[j:]`. The longer state completes a match. From the shorter state even the longest available prefix plus the suffix has length less than `m`. Thus different maps have a separating context. The original arrow captions are reversed relative to the displayed equivalence.

Every exact composable summary must distinguish all unequal maps. It may still retain extra distinctions. This proves coarseness by contextual behavior and leaves storage cost, discovery cost and runtime to be measured. Strict improvement over borders needs alphabet qualifications. For a unary alphabet and pattern `000`, the output count from state 2 already reveals the word length, and the borders plus internal count also identify length.

**The bounded-search trap is real.** For `0001`, retaining prefix 2, suffix 3 and internal count passes through word length 5. At length 6, `000` and `001000` agree on that summary. Prepending 0 gives counts 1 and 0. For the closing challenge `1001`, placing 1 on both sides of `00` versus `000` gives counts 1 and 0. A successful bounded search can propose a rule. The contextual argument is what establishes it for every word.

### 13. `1_hy.md` · lines 9–23, 114, 193–210 and 1109–1171

The early grammar accepts single-bit literals. Multi-bit literals require the later amendment or explicit concatenation. The submission withdraws the incorrect interchange of `101` and `1001` for pattern 101. Their internal counts already differ. The revised pair `1001` and `10001` gives equal weighted maps for that pattern, which proves interchangeability under all such contexts by the previous argument. Keep the grammar revision in the replay record. The author labels the initial rehearsal unrun. The independent check here covers the pair, without certifying the proposed toolchain.

### 14. `1_solarmini.md` · lines 507–529, 811–826 and 905–954

Separate a stale reuse test from a test of an updated summary. Blocks `0110` and `0100` share endpoints and count of 01, yet their counts of 010 differ. Recomputing that count already separates them. A genuine failure for endpoints plus current count of 010 uses `01` and `011` followed by 0. The counts become 1 and 0.

The nonoverlap objection survives. For pattern 00 and positive fixed border width `k`, strings of `2k` and `2k+1` zeros share borders and nonoverlapping count. Appending 0 separates them. A scanner retaining whether a zero is pending plus the count repairs this demand. For the closing 0101 challenge, `10` and `1010` share the proposed width-2 summary. Appending 1 gives 0 and 1. The proposed interchangeable use fails. Width 3 suffices. There are **20 normalized weighted shapes versus 71 border shapes**, a reduction of 51 under that counting convention. The reported 24-pattern race is an author-reported comparison. A gain over its ablation does not establish transfer to another problem family.

## Direct comparison with the repository

At revision `b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a`, `omega_engine/alephir/aleph_ir/infrastructure/corpus.py` already stores a substantial part of the distinction the foundation needs. Its `factor` replaces constant names with slots while preserving repeated use and universe arguments. Its `restore` reverses that operation with the residual names. Its `mine` explicitly charges the names and checks the round trip. The repository README classifies structural matches as syntactic leads. This boundary is correct.

I used the expression encoding at `fm/lean/AlephIR/ExportIR.lean` lines 26–60 to construct three trees by hand. The [repository check](anomalon_corpus_check.py) extracts the pinned definitions without importing the current working tree. The following results combine that isolated run with independent Lean checks.

| Operation in `∀ n : Nat, op 0 n = n` | Same pattern | Tree recovered with names | Lean verdict |
|---|---|---|---|
| `Nat.add` | Yes | Yes | Proved |
| `Nat.max` | Yes | Yes | Proved |
| `Nat.mul` | Yes | Yes | Refuted at 1 |

The reusable construction `twice` proves `op 0 (op 0 n) = n` by using the law twice. A valid local witness instantiates it for addition and maximum. A shape-based reuse for multiplication would be unsound. The proposal for Omega is to infer the sufficient law from the failed substitution, search for a witness under the new hypotheses and replay the exact conclusion. The law was supplied by hand here. Finding useful hypotheses that are weaker than a full restatement of the target remains open. The checks did not run the exporter, `mine`, a database ingest or cross-corpus learning.

## Independent checks and limitations

Run the first two checks from the file directory. The third requires a trusted checkout containing the pinned commit.

```sh
lean AnomalonTransfer.lean
python3 anomalon_checks.py
python3 anomalon_corpus_check.py /path/to/omega_codex
```

Lean 4.35.0 accepted eleven named theorems and two instantiations using `import Init`. The file prints dependencies for each. The general existence results use classical choice. Some results also use propositional extensionality or quotient soundness. No placeholders or new axioms are declared. The auxiliary proof file supplies its own small specification. It makes no change to the engine.

Python constructs the 30 nonempty binary patterns of lengths 1–4 and 511 words through length 8. It compares weighted maps with literal counts under reaching prefixes and separating completions, checks composition and two seam widths on all 31 × 31 pairs of words through length 4 per pattern, and runs the named counterexamples. It also closes the reachable **normalized** states under appending either letter. Subtract the count of row 0 from every row and retain every outgoing state. Adding a common offset before extension adds the same offset to every extended row, so renormalization is well-defined. Starting at the empty word, closure under both letters covers every binary word for each fixed pattern. No bounded inference about arbitrary pattern lengths is needed.

| Pattern length | Number of patterns | Normalized weighted shapes | Border shapes |
|---|---:|---:|---:|
| 1 | 2 | 1 | 1 |
| 2 | 4 | 5 | 5 |
| 3 | 8 | 11 | 19 |
| 4 | 8 | 19 | 71 |
| 4 | 8 | 20 | 71 |

These numbers omit the absolute count on both sides. A complete unbounded counter still needs that count. The results support a precise form of representation learning worth pursuing. They supply no end-to-end measurement of Omega, no proof of a universally minimal IR and no evidence that every demand admits a shorter computation.

**AuthorityEffect: None.** [Revised foundation](the_anomalon_project_foundation_question.md) · [Earlier foundation](the_anomalon_project_foundation_question_v1.md) · [Next model prompt](Anomalon-frontier-prompt.md)

