**DER-11 gives a test for reading an answer, not for updating it.** At atlas revision `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`, the canonical card is `dag/derivations/01_pregenesis/der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md:37–48`; the DAG statement is `dag/derivation_dag.json:11374`. On a supplied list \(H\), a question has a decoder from reports exactly when histories in \(H\) with equal reports have equal answers. With decidable report equality and a fallback, `decodeFin` takes the first match, without choice. Under that criterion, reordering the **lookup list** does not change an attained answer. This does not say that reordering **filings within a history** preserves their IDs.

The shared term follows `OWE-01 —supplies_terms→ DER-05 —derives→ DER-11`: the Lean 4.33.0 type-theoretic host `S0_lean_core_host` is supplied, and the finite decoder refines DER-05’s quotient factorization. The structured negative-witness list is empty, but the card gives a countermodel: on the list `[0]` with identity report and question, identity and a decoder that changes only \(5\mapsto6\) both pass. Agreement on that list proves nothing at 5. The packet records a verified Lean receipt for `RetentionAndRefusal`; the registered Rust check **lacks a current execution receipt**.

**TFQ-0519 adds the update test.** The guide revision is `5f82485f643f6ed0be130d170f2d2ecac7887490`; the supplied repository excerpts are at `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`. In `dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md:1–7,11–16,26–31`, the header is `MSSN_SN / OPEN_OBLIGATION`, parent `TFQ-0518`. For old and target steps \(T_e,T'_e\) for the same event, the two checks are
\[
F'\circ u=F,\qquad T'_e\circ u=u\circ T_e.
\]
Together they give \(F'(T'_e(u(x)))=F'(u(T_e(x)))=F(T_e(x))\). The read law alone does not give the first equality. Lines 37–50 pin the proof references to `lean4/ProtectedAnswerTransport.lean` at `be848a5c3858ec1babe9201464bfc3cb66a2413a`: `retraction_transport_law` at L101, `commuting_square_preserves_transported_answer` at L222, `canonical_transition_lift_commutes` at L240, and `snCarrier_transition_counterexample` at L400. These are proof anchors in the excerpt; the filing proof and its replay are below.

### The card and the two questions

Liv and Tom file for distinct keys \(L=\langle\texttt{.liv},7,\texttt{.privateReview}\rangle\) and \(T=\langle\texttt{.tom},7,\texttt{.privateReview}\rangle\). The **old question** is `joint 7 .privateReview h`: does each person’s latest filing on their key stand as a `.keep`? The **target question** is `bothStand 7 .privateReview m`: do both keys have a current keep ID?

Take the old *decision card* to be \(m=\mathrm{retain}(h)=(n,c)\), where \(n=h.\mathrm{length}\) is the next ID and \(c(q)\) is `some id` for a latest `.keep` on \(q\), otherwise `none`. Use a tagged target with
\[
u(n,c)=\mathrm{card}(n,c),\quad r(\mathrm{card}(n,c))=\mathrm{ok}(n,c),\quad r(z)=\texttt{NON_DESCENT}.
\]
Thus \(r(u(x))=x\) on successful reads. This recovers the **card**, not the entire log: `retain` forgets, for example, filing days. If the old state is to be the entire history, `old(h)` with reader `ok(h)` gives the literal tagged embedding instead. The worked syntax contract is in `education/003_mssn/reading_guide.md:28–36`.

On `card(n,c)` the target reads `c(L).isSome && c(T).isSome`. This agrees with the old answer on every translated sheet: `reads_stance` identifies each individual bit with `stands` (`fm/lean/U0/DecisionMemory.lean:66–82`).

### Hand replay: same read, different withdrawal

Start empty. File the two day-1 `.keep`s in the indicated chronological order, then submit the **same** event \(e=\langle 2,L,\texttt{.withdraw 0}\rangle\). A `.keep` is admitted; a `.withdraw j` is admitted only if the current ID **on its own key** is `some j`. A rejection leaves the sheet unchanged (`DecisionMemory.lean:9–41`). The two filed orders are witnessed at lines 84–93 and 102–111.

In the triples below the fields are `(nextId, current L, current T)`; an integer in a current slot means `some` of that integer, and `–` means `none`. All other keys are empty.

| Day-1 filings in order | Card before | Old / target answer before | Liv’s `.withdraw 0` | Card after | Joint answer after |
|---|---|---|---|---|---|
| Liv `.keep` #0, Tom `.keep` #1 | `(2,0,1)` | `true / true` | admitted | `(3,–,1)` | `false` |
| Tom `.keep` #0, Liv `.keep` #1 | `(2,1,0)` | `true / true` | rejected | `(2,1,0)` | `true` |

The first row supplies a concrete \(x\): reading \(u(x)\) recovers `(2,0,1)`. The admitted withdrawal is itself filing #2, so the counter becomes 3. In the second row #0 belongs to Tom, not Liv; nothing is filed.

**Erase the IDs.** Permit the receiver to see only `(nextId, Liv stands, Tom stands)` and the incoming event, with no history lookup. Both rows report `(2,true,true)`. AND decodes the present question correctly. But a target step on that single report and \(e\) would have to return `(3,false,true)` for the first row and `(2,true,true)` for the second. Even the required *answer bit* differs. In DER-11 terms, the present question is constant on this report fiber; neither admission nor the post-withdrawal question is. Erasure is not an embedding of the decision card.

**Keep the IDs.** Permit the receiver to read all per-question current IDs and `nextId`, and to apply the actual `update` at `DecisionMemory.lean:43–49`. On acceptance it writes `some n` for a keep or `none` for a withdrawal, increments \(n\), and leaves other keys alone. On rejection it changes nothing. Write \(v(h)=u(\mathrm{retain}(h))\) and \(T'_e(\mathrm{card}(m))=\mathrm{card}(\mathrm{update}(m,e))\). The inspectable square is
\[
v(\mathrm{advance}(h,e))
 =u(\mathrm{retain}(\mathrm{advance}(h,e)))
 =u(\mathrm{update}(\mathrm{retain}(h),e))
 =T'_e(v(h)).
\]
The middle equality is `retain_advance` (lines 51–64): `accepts_iff_allowed` (33–41) makes both sides take the same branch; on success the proof checks the filed key and every unchanged key separately. This is why the full receiver produces **both** after-cards in the table. The square iterates for finite lists of these filings (76–82). Even with this exact reader, replacing `update` by a no-op would still pass every initial read and fail on the first row.

**At \(z\)** there is no old card against which to test Liv’s citation. My receiver returns `NON_DESCENT` and leaves \(z\) in place; that is distinct from rejecting a citation on a readable sheet. If a *total Boolean* counterpart \(F'_d\) is required, use the card answer on a successful read and a declared default \(d\) at \(z\). Both Boolean defaults satisfy \(F'_d\circ u=F\); neither is an old answer discovered at \(z\). The image law gives neither permission to add \(z\) nor a required transition there.

So the full card **with the specified updater** passes; the bits and counter pass only the read. No commands were executed for this answer. The table is a calculation from the supplied definitions, not a run of an external receiver. Such a receiver still needs its own admission and transition checks. TFQ-0519 explicitly leaves arbitrary future steps open, notes that the external Python `S6Descent` class is outside the checkout, and treats \(s_6=1\) as an issued check, not its successful outcome.