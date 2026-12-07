**DER-11 gives a yes for the recorded verdict, not for its justification.** At packet snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`, the relevant span is `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md:37–48` (DAG statement `dag/derivation_dag.json:11374`). Follow `S0_lean_core_host` along `OWE-01 —supplies_terms→ DER-05 —derives→ DER-11`; `OWE-01` also supplies the host directly to `DER-11`. Lean’s types and equality are supplied terms. DER-11 refines the quotient-factorization result to a test on a supplied finite list \(H\):

\[
\exists D\ \forall x\in H,\ D(q(x))=F(x)
\quad\Longleftrightarrow\quad
\forall x,y\in H,\ q(x)=q(y)\ \Longrightarrow\ F(x)=F(y).
\]

Necessity follows by applying the same decoder to the same report. For sufficiency, use decidable report equality to find the first match in the list and return its answer, with a fallback if there is no match. Fiber constancy makes the choice of first match immaterial on the image. The packet’s structured negative-witness list is empty, but the cited passage gives a counterexample to extending correctness off the list: for identity report and question on `[0]`, changing the identity decoder at \(5\) to return \(6\) passes the same test. The `RetentionAndRefusal` Lean receipt is verified; the registered Rust check has **no current execution receipt**.

**TFQ-0519 specifies what a lift would have to preserve.** The guide revision is `5f82485f643f6ed0be130d170f2d2ecac7887490`; the repository excerpts are at `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`. In `dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md:1–16,26–31,35–40`, the header says `MSSN_SN`, `OPEN_OBLIGATION`, parent `TFQ-0518`. The law for a specified answer is \(F'\circ u=F\). Under `OldImageLaw`, recovering \(x\) at \(u(x)\) and then applying \(F\) proves that law on the old image. For an operation one needs the further square \(T'(u(x))=u(T(x))\); iterating it gives \(F'(T'^k(u(x)))=F(T^k(x))\). The dossier cites [`ProtectedAnswerTransport.lean` at `be848a5c3858ec1babe9201464bfc3cb66a2413a`, L222](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/ProtectedAnswerTransport.lean#L222) for that preservation step, L240 for the canonical transition lift, and L250 for the Boolean-answer criterion. A canonical commuting lift does not verify arbitrary future transitions. In particular, a coordinate projection need not recover the old leaf at all; it is DER-11’s *answer-specific* test that applies to it.

### Reader 1 — Does this leaf record any `CLASSIFIED` pattern?

Use the 16 original records of ball 2312 as \(H\). In constructing the decoder one may inspect `tree.json` and `normal_form.patterns[*].status` in the leaf archive. At query time the reader sees only the retained coordinates of \(a=b_1b_2b_3b_4\), numbered from the left. The answer \(V(a)\) is one iff **at least one** status in that leaf is `CLASSIFIED`.

My tally from the supplied status rows is:

| \(b_3\) | Addresses in order | Number `CLASSIFIED` in each | Total (`EXCLUDED`, `CLASSIFIED`) |
|---|---|---|---|
| 0 | `0000 0001 0100 0101 1000 1001 1100 1101` | `0 0 0 0 0 0 0 0` | (28, 0) |
| 1 | `0010 0011 0110 0111 1010 1011 1110 1111` | `4 1 4 4 2 4 2 2` | (164, 23) |

That accounts for 215 decisions. It is the **individual positive counts** in the second row, not just their sum of 23, that prove \(V(a)=b_3\) on \(H\).

Here are all 16 **projection masks** (`1` means retain that position):

| Cannot decode \(V\) | Can decode \(V\) |
|---|---|
| `0000` | `0010` |
| `0001` | `0011` |
| `0100` | `0110` |
| `0101` | `0111` |
| `1000` | `1010` |
| `1001` | `1011` |
| `1100` | `1110` |
| `1101` | `1111` |

For every mask on the right, return the coordinate that came from position 3. For example, mask `0010` applied to leaf `0010` reports `1`, correctly: pattern `"9"` there is `CLASSIFIED`. **One pair defeats the entire left column:** leaf `0000` has only pattern `"0"`, `EXCLUDED`; leaf `0010` has four `CLASSIFIED`. Even keeping all of positions 1, 2 and 4 gives `000` for both.

The source comparison is `atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md:45–59`, “MUB(6), reading a verdict.” The inspectable archive test is `atlas/archive/000_genesis/code/tests/test_witness_tower.py:113–145`: it matches tree names to leaf addresses, checks ball number, uniqueness, pattern counts and all 16 addresses, then forms the set of answers in each projected fiber.

### Reader 2 — Which pattern, and what certifies it on this cell and branch?

Let `E` denote `experiments/product_paper_ripper/mub6_classification/evidence`. This reader may use the address to open a member of `E/b2312/leaves.tar` (supplied SHA-256 `ad8ec568ed2b72dc2fd96878b770d9685d6dba8948902fc0c27a2a5697fec48a`). These are leaf-local pattern keys:

| Address | Exact archive member | `CLASSIFIED` keys | `EXCLUDED` count |
|---|---|---|---:|
| `0010` | `leaves/1_0_0_1_0.json.gz` | `"9"`, `"11"`, `"13"`, `"15"` | 12 |
| `0011` | `leaves/1_0_0_1_1.json.gz` | `"17"` | 23 |

Thus `(0010,"9")` and `(0011,"17")` are inspectable **recorded** witnesses. The third-bit report alone cannot select even a valid local key: the two sets are disjoint, and `"9"` in `0011` is explicitly `EXCLUDED`. Different counts alone would not have ruled out a shared key. The full address distinguishes the records and permits lookup in this fixed archive; lookup is not an independent check of the status.

**The first geometric evidence missing from the address is the authenticated cell enclosure.** The bits tell which four closed half-intervals to take, not whether the certified child ball contains that cell. The supplied “Closed-cell containment for seed 2312” check uses `E/b2312/seed-chart.json` (seed element 2312’s `theta0, Mth, r, o, k`), the split endpoints in `tree.json`, and the actual leaf center and `radius`, not its `label_radius`. With seed and leaf centers \(t,s\), common frame \(M\), normalized cell center \(c\), and leaf radius \(R\), the check is
\[
Md=t-s+rMc,\qquad h=R-r>0,\qquad h^2>d\cdot d .
\]
The cell’s circumradius is \(r\), so this margin suffices for the whole closed cell. The supplied account reports all 16 original containment checks passed.

**Same-address negative control.** In `leaves/1_0_0_0_0.json.gz`, halve `radius` from `0x1.47ae147ae148cp-4` to `0x1.47ae147ae148cp-5` on the unpacked input. The address is still `0000` and the stored status lookup is unchanged. The original/altered replay cited at `E/b2312-replay.json` reports that coverage fails after halving. A related control has an immediate algebraic check: setting \(R=r\) gives \(h=0\); the local geometry verifiers report `cell_not_contained` for that control. Failure withdraws the enclosure justification; it does **not** prove an opposite MUB verdict.

After containment, the checker still needs the correct horizontal and transposed-column side roots, their orientations, continuation over the child, and evidence that the child follows the intended parent branch. The supplied continuation test bounds each row by \(A+(B+C\rho)\rho<\rho\), \(\rho=1/64\); the excerpt ends at the heading “Matching parent and child branches,” not a worked branch match for pattern `"9"`. Independent classification also needs the Stage C preconditions, the complete column-pattern cover, and the actual branch inequality or certificate for the selected pattern (and the exclusions to reproduce the complete list). The geometry receipt reports **zero normal-form leaves replayed**; the separate upstream replay records eight empty and eight classified leaves. Those are different checks.

Reproduction commands from the repository root, **not executed here**:

```sh
python3 -B -m unittest discover -s atlas/archive/000_genesis/code/tests \
  -p test_witness_tower.py -k test_seed_2312_coordinate_projections
python3 -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/python/check_parity.py --ct-seed-geometry
```

Precisely what the successful projections transport is the truth of **“this original seed-2312 leaf has a pattern marked `CLASSIFIED`.”** Neither a pattern selector nor a successful geometry-and-branch replay follows from that Boolean. Another ball requires checking its own records, report fibers and geometric coverage. A claim for all admissible reference pairs additionally needs a cover of those pairs with valid branch and pattern checks throughout; enumerating every four-bit word of this one seed does not supply it.