## Audit basis

**Question.** What does receiving the two-byte mark `<>` establish at four separate levels: bytes, grammar, a two-place comparison, and an actual reciprocal encounter?

**Revisions and source spans**

| Material | Revision / digest | Exact supplied span |
|---|---|---|
| Local OWE-05 packet | `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` | Packet and depth-two cluster |
| OWE-05 canonical card | blob SHA-256 `31983d067decc3f5b372c610cb18b483aeb87e8ad2845e6501cd4cc6ddab1b82` | `dag/derivations/owe_05_occurrence_license/warrant_to_quantum.md`, lines 3–13; negative witnesses at lines 11–12 |
| Named guide | `5f82485f643f6ed0be130d170f2d2ecac7887490` | No guide line span was supplied |
| Repository excerpts | `4b4a7047869b1e378c9a4c0eeb54175c83df56a5` | `paper.md` 28–44; `sn_guide.md` 1–33; MSS-N `README.md` 1–17; `U0_CURRENT.md` 22–79 |

The supplied material does not establish that these revisions represent one identical tree state. No TFQ-0514 dossier, header, or cited proof was supplied, so I do not attribute any evidence to it.

**Participants.**

- \(R_0\): reader receiving only `<>`.
- \(R_S\): reader receiving `<>` plus the S(n) Ground grammar.
- \(R_M\): reader receiving `<>` plus the MSS-N starts `raw_glyphs` and `word`.
- No encounter parties are named, and no participant transcript is supplied. The \(a,b\) and Boolean endpoints below are model presentations, not identified people; two presentations could concern one person.

**Permitted observations and operations.** The supplied source distinguishes **mention**, **supply**, **designate**, **accept**, **retain**, and **operate**. Here a reader may inspect the supplied bytes, apply an explicitly selected grammar start using full-length matching, and retain the result. Both grammar documents state `AuthorityEffect: None`. These operations do not create provenance, an actor, an occasion, temporal order, exterior authority, or an encounter.

No command, parser, Lean checker, or receipt verifier was executed. The byte and finite-relation calculations below are manual. The grammar outcomes are the expected outcomes expressly supplied in the question; the productions needed for an independent executable replay were not included.

## OWE-05 term traversal and evidence status

OWE-05 is **OWED / OPEN**. The closest available traversal is:

```text
OWE-05 --holds_on--> pg_r_gap_diamond_to_root_terms
```

It stops there. The depth-two cluster reports:

```text
shared_terms: []
edges: []
included_dependencies: []
discharged_by: []
```

Thus there is no dependency edge to follow without inventing one. The inspectable unresolved term is:

```text
pg_r_gap_diamond_to_root_terms
```

The warning is explicit: it remains `OPEN_PROOF_OBLIGATION`; no formal proof or discharging node exists. The card also reports no Lean source, no Lean receipt, and no verified execution for this obligation. References to checked conditional slices in the passage do not discharge the root occurrence licence.

The two negative witnesses are:

> “Two equal acceptance laws remain equal after any common law-only encoding. The separately prepared plus and minus states can be distinguished perfectly by the plus effect.”

> “A distinction discarded by the acceptance report cannot reappear in a fixed downstream readout without an additional preparation input.”

Therefore, processing only an identical byte or parse report cannot recover an omitted preparation or history. Provenance or occurrence records would be additional input.

## What each reader receives

Manual byte calculation:

```text
'<' = ASCII 60 = 0x3c
'>' = ASCII 62 = 0x3e
packet = 3c 3e
length = 2 bytes
```

`OPEN` below means that the required evidence was not supplied, not that the proposition was disproved.

| Level | \(R_0\): mark only | \(R_S\): S(n) Ground supplied | \(R_M\): MSS-N starts supplied | Licensed conclusion |
|---|---|---|---|---|
| **Bytes** | Present: `3c 3e`, length 2 | Same bytes | Same bytes | A present two-byte packet, not its history |
| **Parse** | **OPEN**: no grammar, input type, or start | **ACCEPT** as one opaque Ground token | `raw_glyphs`: **ACCEPT** as a raw sequence; `word`: **REJECT** under exact full-length matching | Grammar-relative syntax only |
| **Two-place comparison** | **OPEN** | **OPEN** | **OPEN** | No carrier, endpoints, fixed question, comparison, or zero test was supplied |
| **Occurrence** | **OPEN** | **OPEN** | **OPEN** | No actor, occasion, provenance, or reciprocal performance was supplied |

Two printed bytes do not thereby become two semantic endpoints. Likewise, two accepted raw glyphs do not become parties to an encounter.

## Terms under which the places can be exchanged

A common primitive cut requires independently supplied terms:

1. Presentations \(a,b\) and a fixed question or term set \(T\).
2. A comparison \(D_T(a,b)\) and a zero predicate \(Z_T\).
3. A settled verdict \(\Delta_T(a,b)\), with absent or inconclusive checks left open.
4. Labels \(q_T(x)\in\{0,1\}\) satisfying
   \[
   \Delta_T(x,y)=q_T(x)\operatorname{xor}q_T(y)
   \]
   wherever the comparison is settled.
5. An exchange \(s(a)=b,\ s(b)=a\) preserving the comparison:
   \[
   \Delta_T(s(x),s(y))=\Delta_T(x,y).
   \]

This is a simultaneous exchange of endpoint names. It supplies no “first,” “next,” or filing direction; those require a separate temporal or orientation model.

The source’s encounter example keeps the participant’s words distinct by question: the participant calls both touches **“wet,”** but answers **“yes”** at one fingertip and **“no”** at the other when asked whether a film seems to spread. Those results coexist because they concern different terms \(T\).

For two parties actually to say, “I witness you, and you witness me,” the model needs both directed performances under the same stated terms and occasion:

\[
W_T(o,a,b)
\qquad\text{and}\qquad
W_T(o,b,a).
\]

It also needs evidence connecting each performance to the relevant party. No supplied transcript records either party saying those words, so they cannot be attributed here.

## Inspectable positive proof

On `Bool`, define:

\[
R(x,y)\iff x\operatorname{xor}y=1.
\]

| \(R\) | false | true |
|---|---:|---:|
| **false** | 0 | 1 |
| **true** | 1 | 0 |

This gives:

- false diagonal entries, hence irreflexivity;
- both off-diagonal directions;
- invariance when `false` and `true` are exchanged simultaneously;
- an abstract reciprocal relation \(R(a,b)\land R(b,a)\).

Writing a Boolean relation as

\[
(r_{FF},r_{FT},r_{TF},r_{TT}),
\]

irreflexivity forces \(r_{FF}=r_{TT}=0\), while off-diagonal inhabitedness requires \(r_{FT}\lor r_{TF}=1\). Of the 16 relations, exactly three remain:

```text
D2     = (0,1,0,0)
D2rev  = (0,0,1,0)
S2Bool = (0,1,1,0)
```

Adding \(r_{TF}=0\) selects `D2`; adding symmetry \(r_{FT}=r_{TF}\) selects `S2Bool`.

On `Unit`, the sole pair is \((u,u)\). Irreflexivity requires \(R(u,u)=0\), while inhabitedness would require it to be 1. Thus an opaque singleton Ground token does not itself supply an inhabited irreflexive cut.

This is a manually inspectable finite proof, not a Lean discharge of OWE-05.

## Closest breaking cases

### One missing reverse edge

Change one bit of `S2Bool`:

```text
D2 = (0,1,0,0)
```

It remains irreflexive and inhabited and proves its witnessed endpoints distinct, but:

```text
R(a,b) = true
R(b,a) = false
```

Exchanging endpoints produces `D2rev`, not the same relation. One oriented witness therefore does not establish exchange symmetry, a reverse witness, or reciprocal performance.

### Same report, different occurrence

```text
h_live:   reciprocal performances occur; received report = 3c3e
h_replay: stored bytes are replayed without those performances;
          received report = 3c3e
```

Let \(q\) be the report and \(A\) answer whether the encounter occurred. Then:

\[
q(h_{\mathrm{live}})=q(h_{\mathrm{replay}}),
\qquad
A(h_{\mathrm{live}})\ne A(h_{\mathrm{replay}}).
\]

Consequently no decoder using only the byte or parse report can answer correctly on both histories. This changes no bytes and no parse—only the history discarded by the report.

## Evidence still needed

1. Exact S(n) and MSS-N productions, conformance cases, and checker receipts for an executable grammar replay.
2. A genuine dependency or discharging proof for `pg_r_gap_diamond_to_root_terms`, including the cited Lean source and verified receipt.
3. Explicit \(T,D_T,Z_T,q_T\) and endpoint terms for any proposed comparison.
4. Occurrence records identifying the occasion and both directed performances, preserving each participant’s words if speech is claimed.
5. A separate filing or temporal model if order matters.
6. If TFQ-0514 is intended as evidence, its revision, header, exact cited-proof span, and verification record.

**Conclusion:** `<>` gives its reader a present two-byte packet. A supplied grammar can give it a grammar-relative parse. The mark alone gives no two-place comparison, exchange law, reverse witness, actor, reciprocal encounter, provenance, or ordering.