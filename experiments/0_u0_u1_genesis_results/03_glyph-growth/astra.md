**DER-07 prices responses, not spellings.** At atlas snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`, the statement span is `dag/derivation_dag.json:11191–11191`. Follow the shared term `S0_lean_core_host` along `OWE-01 —supplies_terms→ DER-06 —derives→ DER-07`: OWE-01 supplies the Lean 4.33.0 type-theoretic host, DER-06 supplies the four-field regime and its observation-kernel account of collapse, and DER-07 uses that separation test. A separate edge, `OWE-03 —supplies_terms→ DER-07`, supplies `S5_additive_cost_target`. Neither the host nor the additive tariff is inferred from the inscription `<>`.

DER-07 gives the cost-one insufficiency on `R2L4`. Its weighted uniqueness claim fixes **two items** and requires `phiSum4 ≤ φ(1)`, with \(\phi(1)\ge1\) and \(\phi(k)>\phi(1)\) for \(k\ge2\). The unary mark is then unique up to regime isomorphism, with the corresponding F result. The packet’s `negative_witnesses` field is empty, but its statement contains a scope counterexample: set \(\phi(1)=0\) and drop the length-two restriction. Then `[newForm 1, newForm 1, newInst 0 [0]]` marks endpoint 0 at arity weight zero and has **two** forms, not one. It does not beat the two-item minimum; it shows why arity weight alone is a different test. The packet reports a verified Lean receipt for `lean4/MinimalSeparation.lean`, including `rt01_zero_unary_weight_three_item_countermodel`. Despite the `LEAN4_AND_RUST_VERIFIED` status detail, its warning says **no native Rust check is registered for DER-07**.

**TFQ-0514 and the question.** The supplied guide revision is `5f82485f643f6ed0be130d170f2d2ecac7887490`; the repository excerpts are at `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`. The dossier span is `dag/derivations/05_mssn_sn/tfq_0514_sn3_cost_two_unary_mark.md:1–48`. Its header (1–7) says `MSSN_SN`, `SOURCE_RECORD`, UUID `b6c3cbd8-ff69-500b-933a-29bcc3cbf6a1`, parent `TFQ-0513`. Its claim and fence (13–18, 28–33) concern an admitted four-constructor grammar. Its proof references (39–45) point into `atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/` to `Minimality.lean::cost1_insufficient_general`, `Minimality.lean::mu2_unique`, and `MinimalityF.lean::mu2_unique_F`; it also lists the Genesis Rust enumerator `minima.rs::min_responses`. The supplied span contains the proof **locators**, not the Lean bodies. Below is a hand proof and replay; I did not run Lean, Rust, or a parser. Testing the fixture `S3Separation.cost_floor == 2` would not prove the floor.

The question is: *when must the reporter enlarge the alphabet, and does the archived two-item floor force such an enlargement?*

### Controls: what the receiver can distinguish

The sender knows which of three outcomes occurred. The receiver sees one report, with no timing, position, or other side channel. If \(E\) is the sender and \(D\) the reader, correctness requires \(D(E(i))=i\); thus the three outcomes need three distinguishable reports.

* **Exactly one glyph.** Retaining `a` and adding \(k\) types gives at most \(1+k\) reports. For \(k=0\) or \(1\), two outcomes must collide. For \(k=2\), send `a`, `b`, `c` respectively. The minimum is **two fresh types in one enlargement**, giving \(g(1)=3\) in this run.
* **One complete word, starting again from `a`.** Send `a`, `aa`, `aaa` respectively; \(D(w)=|w|\). The minimum is **zero fresh types**, since zero works and the cost is nonnegative. The receiver gets the end from the **complete-word input**: one delivery returns one word. This is not a claim about an unframed stream. For example, the two successive reports (`a`, `aa`) and (`aa`, `a`) both flatten to `aaa` if the boundaries are erased.

The source span for these controls and the Genesis comparison is `atlas/archive/000_genesis/docs/sn_mssn_witness_tower.md:13–46`. The MSS `word` start accepting these spellings is distinct from the run making just `a` available, and distinct again from the S(n) `sn_presentation` start, where even bare `a` fails.

### Ledger 1 — admitted items for the actual separation

Let \(p=\texttt{<a>}\) and \(q=\texttt{<ab>}\) denote the demanded **opaque data**. Reading L has \(p,q\); F also retains a third datum \(r\). The builder may refer to an admitted datum in constructing a tuple. The observer, by contrast, must distinguish \(p,q\) by a permitted context: put the tested datum in an argument hole, hold the other arguments fixed, and test for the instance. Reading the lengths of the endpoint *names*, or testing their addresses, is not this observation. In particular, Genesis `<ab>` is one opaque token, not the local S(n) two-glyph parse (`education/002_sn/reading_guide.md:1–47`, especially 24–28).

The responses are `NewDatum`, `NewForm`, `NewInst`, `NewRuleAll`. Here is the ordinary separation, without any requirement that the final facts be invariant under endpoint exchange:

| Step, in order | Items charged | New-form arity charged | Observation on \(p,q\) |
|---|---:|---:|---|
| S(2): no forms, no instances | 0 | 0 | Identical empty profiles |
| `NewForm(1)`; call the fresh form \(U\) | 1 | 1 | \(U(\square)\): false, false |
| `NewInst(U,[p])` | 1 | 0 | \(U(\square)\): **true, false** |
| **Total response** | **2** | **1** | Separated in both L and F |

Nothing old is renamed or removed. For the lower bound, the empty response fails. A datum or an all-rule alone supplies no distinguishing instantiated form. A form alone has no facts, and an instance alone has no declared form to instantiate. This exhausts the one-item possibilities.

At length two, the needed form and its tuple use both slots. A nullary form has no argument hole; under an arity-sum bound of one the form must therefore be unary. Its sole tuple must mark an endpoint. The closest miss is in F: insert \(U(r)\) instead, at **exactly the same cost**, and \(U(\square)\) returns false on both \(p\) and \(q\). Marking \(q\) instead of \(p\) succeeds and is the endpoint-exchanged isomorphic solution. Thus the refined minimum is \(\mu_2=(2,1)\). Item count alone does **not** force a unary mark: a binary form \(B\) and fact \(B(p,q)\) also cost two items, and \(B(\square,q)\) separates. That repair costs \((2,2)\) under the refinement.

### Ledger 2 — fresh glyph types in an explicit encoding

Use a transport alphabet \(G=\{\texttt{a}\}\) and one complete word per response item, delivered in order. Here is a decoder for the needed fragment, **agreed before the replay**. The installer has the S(2) state and a local reference table \(d_0=p,d_1=q\), also \(d_2=r\) in F. Lengths 1–3 keep their report readings. In a response position:

* Length 4 declares a fresh unary form. Since there are no forms yet, its slot is 0.
* Length \(5+i\) inserts `NewInst(0,[`\(d_i\)`])`. Reject if \(d_i\) is absent or slot 0 is not a declared unary form.

| Task or replay step | Payload (each word delivered whole) | Fresh types | Increment |
|---|---|---|---:|
| One-glyph control | one of `a`, `b`, `c` | `b`, `c` | 2 |
| Complete-word control, alternative run | one of `a`, `aa`, `aaa` | none | 0 |
| S(3) declaration | `aaaa` | none | 0 |
| S(3) instance at \(d_0\) | `aaaaa` | none | 0 |
| **S(2) → S(3) replay total** | **two words, in that order** | **none** | **0** |

The decoder learns the operation from the agreed length table and the form reference from allocation order. The regime observer subsequently uses \(U(\square)\), **not** the transport decoder. No `U`, brackets, index digits, or spaces are transmitted. Framing and the decoder are supplied operations in this encoding, not discoveries made by inspecting `a`; their setup has zero price under the declared *fresh-type* metric. The two executed admissions are still charged in Ledger 1. If instead a fresh in-band terminator `#` is used, `aaaa#aaaaa#` costs **one** fresh type for that spelling. If installation or delivery has a separate tariff, one must also pay the decoder setup and two frame deliveries.

**Remaining proof obligation.** Zero is attained for this framed encoding; it is not a finding that the native S(n) parser already implements this decoder. To force \(k>0\) new glyph types, fix the old inventory, preserved readings, allowable encoders and readers, boundary conventions, operations, and their prices. Exhibit a preserving separation with \(k\) fresh types, and rule out **every permitted separation with fewer**—including other spellings, other forms and tuples, and longer responses if allowed. Neither a failed spelling of \(U(p)\) nor the proved two-item floor supplies that lower bound.