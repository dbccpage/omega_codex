**Revision**: `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4` (OWE-05 snapshot)

**Exact source span**: `dag/derivations/owe_05_occurrence_license/warrant_to_quantum.md` lines 3–13 (canonical card); also `atlas/archive/000_genesis/paper/paper.md` lines 28–44 (mark-and-terms) and `atlas/archive/000_genesis/000_u0_eschaton/U0_CURRENT.md` lines 22–79 (Primitive Difference)

**Participants** (in their own words):
- **The caller** who “delivered nothing,” “delivered a word of length zero,” “contains the two printed characters `<>`,” “declares a carrier in which operations can take arguments” (paper.md)
- **The parser** whose “answer depends on its input type and grammar” (paper.md)
- **The speaker** with a “local view [that] can confirm the displayed name, refute it, or leave it unresolved” (warrant_to_quantum.md)
- **The recipient** who gets report `q(h)` and for whom “if two histories in one group give different answers, a decoder would have to return two answers on the same input” (paper.md)
- **The participant** who “supplies the terms $T$ for the question they are asking” and “calls both ‘wet,’ so the word comparison gives 0” but “during contact whether a film seems to spread, they answer yes at one fingertip and no at the other. That comparison gives 1” (U0_CURRENT.md)
- **Two parties** who would need “the two directions and their terms to be given or constructed” to say “I witness you, and you witness me” (paper.md)

**Permitted observations / operations**:
- Six verbs: **mention**, **supply**, **designate**, **accept**, **retain**, **operate** (paper.md)
- Parser: distinguish cards by input type/grammar; optional string distinguishes missing argument from present empty string; recognize literal two-character packet (paper.md)
- S(n) reader: receives explicit S(n) ground grammar; parses `<>` as “one opaque S(n) token spelled in two ASCII bytes” (OWE-05 description)
- MSS-N reader: receives MSS-N starts `raw_glyphs` and `word`; parses `<>` as valid `raw_glyphs` sequence but **fails** `word` start (OWE-05 description; MSS-N grammar has 22 public starts, no default)
- Participant: supplies terms $T$, answers pairwise comparisons $D_T(a,b)$, provides labels $q_T(a)\in\{0,1\}$ for presentations (U0_CURRENT.md)
- Primitive cut: exchange two sides (preserves cut), identify them (erases cut); table fixed by “answer 0 when a place is compared with itself and 1 when it is compared with its counterpart” (U0_CURRENT.md)

**Question**:  
*OWE-05 packet*: “Give one reader the inscription `<>` and nothing else. Now explicitly supply the S(n) ground grammar to a second reader and the MSS-N starts `raw_glyphs` and `word` to a third. Record what each can parse. Under which terms could either place be exchanged with its counterpart? What would let two parties say ‘I witness you, and you witness me’?”  
*Paper.md*: “Which cards could a parser distinguish?” and “Which questions survive a handover?”  
*U0_CURRENT.md*: “Whether the written sign licenses such an occurrence is a separate, open claim.”

---

### Worked positive case (what each reader parses)

| Reader | Supplied | Parses `<>` (bytes `0x3C 0x3E`) as | Cannot parse as |
|--------|----------|-----------------------------------|-----------------|
| 1 | **Only the inscription `<>`** (no grammar) | Raw byte sequence `3C 3E`; no further structure | Any grammatical category |
| 2 | **S(n) ground grammar** | **One opaque S(n) token** — the ground primitive cut marker (binary germ, $\Delta_{\mathrm{support}}=2$) | `raw_glyphs` or `word` (wrong grammar) |
| 3 | **MSS-N grammar** with starts `raw_glyphs` and `word` | Valid `raw_glyphs` sequence (conforms to EBNF `mssn.ebnf` via `check_mssn.py`) | **`word` start** — fails the MSS-N word-start rule (OWE-05: “fail the MSS-N word start”) |

**Exchange of places**:  
The two places in `<>` (endpoints 0 and 1 of the primitive cut) **can be exchanged** — “Exchanging its two sides preserves the cut” (U0_CURRENT.md). The XOR table is symmetric: swapping labels 0↔1 on both inputs yields the same four verdicts.  
**But**: “Whether the written sign licenses such an occurrence is a separate, open claim” (U0_CURRENT.md, [pd-bridge]). The *sign* `<>` itself does not carry the exchange license; that requires a further rule or mutual performance.

**“I witness you, and you witness me”**:  
Requires **both directions** of the witnessed irreflexive relation $R$ with a witness of $R(a,b)$ **and** $R(b,a)$, plus the terms for each direction. The primitive cut supplies only *one* oriented witness (forward edge, 0 rev) — “The theorem supplies neither a reverse edge nor the act of one party witnessing the other” (paper.md). Reciprocal witnessing is **not** given by the mark alone; it must be *constructed* or *supplied* by the parties.

---

### Closest case that breaks the proposed inference

**Singleton carrier `Unit`** (from OWE-05 counterexamples):  
“On the supplied singleton comparison carrier Unit, no single binary relation rUU or indexed multi-channel family R : I → Unit → Unit → Bool is simultaneously irreflexive and inhabited, every pure map f : Unit → Bool collapses any irreflexive relation on Bool to false, and every observable difference channel obs i u1 ≠ obs i u2 on Unit is false” (OWE-05 card, `indexed_unit_relation_and_profile_irrefl_obstruction`).

*Why it breaks*:  
- The primitive cut **requires** $\Delta_{\mathrm{support}}=2$ (two distinct endpoints) — `PrimDiff.no_witness_on_subsingleton` (sn_guide.md).  
- On `Unit`, irreflexivity ($\neg R(u,u)$) and inhabitedness ($R(u,u)$) cannot both hold. The bipartite endpoint split $S_1$ becomes an **explicit owed admission** — it cannot be derived from the singleton carrier.  
- Any map from the two-endpoint carrier `Bool` to `Unit` collapses the distinction; the “plus effect” that separates plus/minus states on `Bool` vanishes.

**Negative witnesses already recorded** (OWE-05 packet):
1. **Countermodel**: “Two equal acceptance laws remain equal after any common law-only encoding. The separately prepared plus and minus states can be distinguished perfectly by the plus effect.” (`warrant_to_quantum.md` line 11)
2. **Obstructs**: “A distinction discarded by the acceptance report cannot reappear in a fixed downstream readout without an additional preparation input.” (`warrant_to_quantum.md` line 12)

---

### Proof / replay / counterexample / unresolved term for second-reader inspection

**Status**: `OPEN_PROOF_OBLIGATION` on terms `['pg_r_gap_diamond_to_root_terms']` — “no formal proof or discharging node exists” (OWE-05 missing-evidence warning).

**What a second reader can inspect**:
1. **Lean 4 source** (not yet present in packet):  
   - `lean4/WitnessedDifference/BridgeObligationReductions.lean` (DER-56) — 16 binary relations `rel2FromBits` on `Bool`; irreflexivity + off-diagonal inhabitedness iff `rFF=false, rTT=false, (rFT=true ∨ rTF=true)` → only D2, D2rev, S2Bool.  
   - Directed root-cut (`rTF=false`) uniquely selects D2; symmetric apartness (`rFT=rTF`) uniquely selects S2Bool (`bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction`).  
   - `PrimDiff.irrefl_witness_ne`, `PrimDiff.no_witness_on_subsingleton`, `PrimDiff.single_oriented_witness_consistent` (sn_guide.md verification column).

2. **MSS-N conformance replay**:  
   ```bash
   py -3.12 education/003_mssn/code/check_mssn.py
   ```
   Run cases in `mssn_conformance_cases.json`; verify `<>` parses as `raw_glyphs` but **not** as `word` start.

3. **Bridge comparison** (checked subclaims → 24 edge IDs):  
   `dag/derivations/owe_05_occurrence_license/warrant_to_quantum_bridges.json`

4. **FM receipt** (12 modules checked):  
   `fm/lean/checkpoint_verification.json`

5. **Unresolved term**: `pg_r_gap_diamond_to_root_terms` — the “bipartite endpoint split S1 an explicit owed admission” and “the semantic license to supply the occurrence remains open” (OWE-05 card, DER-9143 checks conditional denotation *when* occurrence is supplied, but license to supply it is open).

---

### Table as requested by OWE-05 packet

| Entry | Bytes | Parse (Reader 2: S(n)) | Parse (Reader 3: MSS-N) | Two-place comparison (exchange) | Occurrence |
|-------|-------|------------------------|--------------------------|----------------------------------|------------|
| **1** | `3C 3E` (`<>`) | **S(n) ground token** (opaque, binary germ, $\Delta_{\mathrm{support}}=2$) | `raw_glyphs` ✓ / `word` ✗ | Endpoints 0,1 exchangeable (XOR symmetric) — **sign does not license it** | **OPEN** — “semantic license to supply the occurrence remains open” |
| **2** | (replay) | Same as above | Same as above | Same | **OPEN** — “Parsing supplies no witness of who acted” |
| **3** | — | — | — | — | **OPEN** — “Keep an order of filing or a next step outside the primitive cut until the particular model supplies it” |

*Entries left open where no party supplied what it needs*: Reader 1 has no grammar; Reader 3 lacks `word` parse; reciprocal witnessing (“I witness you, and you witness me”) lacks both directions and their terms; occurrence license unsupplied.