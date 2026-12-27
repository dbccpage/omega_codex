# Carrier-Relative First Contact — Claim Ledger and Argument Record

`AuthorityEffect: None.` Added 2026-12-25, following the ANA-006-COGOPS
sibling convention (`<name>_claim_ledger.md`). It records: (§1) a
claim-by-claim review of the two PDFs in this folder, (§2) the Lean
disposition, (§3) the finite laboratory that stages the
alien-communication argument on both sides and computes which side
wins, and (§4) the synthesis answer to the commissioning questions.
Every claim below states its scope (`holds_on`), one boundary check,
and what it does not establish. Values are recomputed this pass unless
labelled supplied.

Base: main `60b87d577abdc9937ac31da1b70d9c9ff7d839a3`. Toolchain:
Lean v4.35.0 (the `fm/lean` pin), core only; Python 3.12.3, stdlib only.

---

## 1. Claim-by-claim review of the PDFs

Claims are from `carrier_relative_first_contact_v0.1.0.pdf` (the paper)
unless marked [short] for `first_contact_not_formula_transmission.pdf`.
The paper's own authority tags (A0–A5) are preserved.

| # | Claim (paper location) | Disposition | Evidence / reason |
|---|---|---|---|
| C1 | Theorem A / Lemma 2.2: no carrier-independent interpretation function agrees with all admissible carriers (§1, §2) | **Stands** | Kernel-checked: `WTFATA.no_carrier_independent_interpretation`, zero axioms, re-verified this pass (staged source byte-identical to the deposit sha256 in `receipts/verification.json`, compiled exit 0). Holds_on: the toy class (Inscription = Unit, Meaning = Bool, carriers = all interp functions). Boundary: with one admissible carrier only, the claim is vacuous — the two-carrier separation is the content. Does not establish: anything about restricted carrier classes (e.g. carriers sharing physics), which is why the paper's own §0 honesty move matters. |
| C2 | "Generically, for any inscription e and target meaning m, there is a carrier K with ⟦e⟧_K = m" (§2) | **Stands, narrowed** | True in the toy class by the constant carrier, i.e. by what "admissible" stipulates. Narrowed: this is a fact about the admissibility convention, not about interpretation in the wild; under any admissibility restriction (shared physics, shared gauge group) it can fail. |
| C3 | Lemma 4.1 carrier-selection trichotomy (selected carrier, selection rule, or lawful transport) (§4) | **Stands, narrowed** | A2 structural: the three options exhaust the definition of "supplying the missing data," so the lemma is a bookkeeping identity over Def. 3.1, with C1 as its only hard content. Stated as such; not a second theorem. |
| C4 | Lemma 4.2 shared prior: inference requires a prior over carriers; a prior is shared structure (§4, O2) | **Stands, as judgment** | A2/A3, not mechanized, and not mechanizable as stated (it quantifies over "inference" informally). The laboratory (§3) supports the defensible kernel: where a decoder exists it is *forced* by the fiber condition — no inference can produce one where the condition fails (B1), and none is needed where it holds (A1). Does not establish: that priors cannot be *learned* from data; learning is itself report refinement (§4). |
| C5 | Theorem B / Lemma 5.1: STFT is a high-compression inscription; its carrier data are not carried by the glyphs (§5) | **Stands** | A2 structural, by the §5 table (time continuum, frequency dual, measure, phase convention, units, signal class/window). Not mechanized and not mechanizable without formalizing the STFT; the table is the evidence. Boundary: a *finite* STFT (fixed sampling/window/kernel) is a different, much smaller carrier — the paper's own "finite replay version" column concedes this, and §3 A-scenarios show finite carriers can be fully shared. |
| C6 | Theorem 6.2 transport necessity: if K_H ≇ K_A, intended meaning requires a lawful transport (§6) | **Stands, narrowed** | Necessity is relative to Def. 6.1's lawfulness package (interp + op + acceptance). Two narrowings from this folder's own Lean: (i) interpretation transport is strictly weaker than lawful transport — acceptance can block lawfulness while interpretation factors (`CarrierBridge.acceptance_blocks_despite_interp_transport`); (ii) existence is *not* guaranteed in general — the accept/reject fixtures refute it (`WTFATA.no_transport_accept_reject`). Read as: *if* communication in the full Def. 6.1 sense occurs, a lawful transport exists — not: one always can be built. |
| C7 | Lemma 7.1 / Theorem 7.2: continuum objects cross a boundary only as finite data; a transport is certifiable only via finite mutually agreed replay (§7) | **Stands, as protocol judgment** | Tagged A3 by the paper itself; it is a certification policy, not a theorem. The finite half is exactly what §3 computes with. Does not establish: that continuum reasoning is useless — only that its cross-boundary *certificates* are finite shadows. |
| C8 | Theorem 8.1 first-contact ordering: discovery → gauge → transport → replay → terminalization → formula (§8) | **Stands, narrowed** | Dependency-forced only in the weak sense that each stage's output is the next stage's input *as the stages are defined in §9*. Narrowed by this folder's own bridge file (§5 of `CarrierBridge.lean`): sender-side insufficiency is an input theorem, "NOT a protocol ordering" — the temporal/protocol reading of the ordering is A3 judgment, not A1/A2 content. The new evidence (§3, B3) strengthens stage 1's position in the order for a different reason: identification can fail outright, before any later stage is reached. |
| C9 | Corollary 8.2: the STFT is a poor first message (§8) | **Stands** | Follows from C5 + C8 as narrowed; a judgment about message choice, not a theorem about the STFT. |
| C10 | Theorem 9.5 terminalization conditional: missing evidence field ⇒ terminalizer ≠ Contact (§9) | **Superseded (stands in corrected form)** | As originally stated it did not follow from Def. 9.4, whose `decide` was unconstrained. `CarrierBridge.lean` §6 is the erratum: the corrected `Terminalizer` record carries `contact_needs_all` as a field, and `missing_field_not_contact` / `raw_inscription_not_contact` are then theorems ([propext]). The corrected form is what stands. |
| C11 | Judgment 9.6: real first-contact authority should require terminalization (§9) | **Stands, as judgment** | A3 normative; consistent with the estate's AuthorityEffect: None discipline. Not a theorem and not presented as one here. |
| C12 | Proposition 12.1 canonicality (HoTT appendix) (§12) | **Stands** | Same content as C1 in type-theoretic dress; no separate mechanization (the Lean kernel is the Unit/Bool model). Does not establish: the higher-categorical gloss ("0-cell/1-cell") is framing (A5), with no formal content beyond C1. |
| C13 | Appendix 13: `AlienLife` dependent type — life as carrier + observer boundary + difference system + gauge + repair + closure + **PotentialTransport to our carrier** (§13) | **Stands, narrowed — the narrowing is the point of §4** | As a definition of *contactable* life the type is coherent. As a definition of alien life it builds the conclusion into a constituent: whether a bridge from its carrier to ours exists (and whether we could identify the system as a carrier-bearer at all) is precisely what first contact is supposed to find out. §3 B3 exhibits the finite shadow of the gap: a system satisfying every internal clause whose presence is nonidentifiable relative to a report class. Disposition: keep the type, rename its role — it types *life-as-contactable-by-us*, and the identification precondition must be stated outside it. The paper's own note that ¬(A ≃ H) is "not load-bearing" stands. |
| C14 | §14 mechanized kernel: Theorems 1–4 and corollary, with the authority table | **Stands** | Re-verified this pass end-to-end (see §2). All five WTFATA footprints zero-axiom; all nine CarrierBridge footprints identical to the deposited receipts. |
| C15 | §15 "Next test: quantify how the transport count collapses as carrier structure increases, starting with a monoid extension" | **Superseded — answered in the fiber setting** | §3's grid quantifies the finite analogue directly: the fraction of report maps admitting a decoder, as a function of states/classes/codomain, with an exact closed form. The monoid-extension route is no longer the next test; the open route is identification (§4). |
| C16 | [short] §5 source pointers: `CITATION.cff`, `paper/carrier_relative_first_contact_v0.1.0.md`, `lean/OmegaCore/WTFATA.lean` | **Refuted (stale)** | None of those paths exists in this folder at the base commit. Actual: `lean/WTFATA.lean`, `lean/CarrierBridge.lean`, the two PDFs. The short essay's claims (C1, C5, C8 in compressed form) stand; only its §5 pointers are wrong. Recorded here; the PDF is a frozen deposit and is not edited. |
| C17 | [paper §15 / receipts] "lake build passes" for the Lean kernel | **Stands, narrowed** | There is no lakefile in this folder. What passes — re-verified this pass — is standalone `lean` compilation: WTFATA alone (no imports), and CarrierBridge in an *assembled closure* (canonical Aleph `ObserverBridge` owner built as module `ObserverBridge` with its 13-module import closure, all exit 0 under v4.35.0). The exact-tree `fm/lean` lake build of the Aleph owner is a different receipt and is not claimed. See `receipts/verification_2026-12-25.json`. |

---

## 2. Lean disposition

Files: `lean/WTFATA.lean`, `lean/CarrierBridge.lean` (existing),
`lean/FirstContactVerdict.lean` (new). No `sorry`/`axiom`/`admit`
anywhere (grep + kernel: an axiom would surface in the footprints).

- **WTFATA.lean** — sound as deposited. This pass: header/comment
  corrections only (stale `wtfata_v002.md` / `OmegaCore.*` references;
  the Part II header described proved in-file theorems as stubs in a
  separate module). No proof or definition changed. Footprints
  (recomputed): all five theorems zero-axiom.
- **CarrierBridge.lean** — sound in assembled closure (C17). Its one
  structural defect is environmental, not mathematical: `import
  ObserverBridge` names the deposit's sibling module, while this
  repo's canonical owner is `fm/lean/Aleph/0.2.3.0.0.ObserverBridge.lean`
  under a different module name, so the file does not build from this
  folder alone. A build note recording the canonical owner and the
  assembled-closure recipe was added to the header; the import was
  *not* rewritten and no copy of the owner was vendored (single-owner
  rule). Footprints identical to the deposited receipt, recomputed.
- **FirstContactVerdict.lean** — new; carries §3's verdict in
  kernel-checked form, reusing the owners (`ObserverBridge.KerLE` /
  `Translates`, `ReportFiberDescent` for the obstruction) rather than
  re-proving them:
  - `joint_factors_both` — the joint report factors both demands. []
  - `joint_least_iff` — a report refines the joint report iff it
    refines both sides: the joint report is the *least* common
    refinement, i.e. the cheapest possible shared carrier. []
  - `relabel_factors` — a bijective relabelling (Bool swap) of the
    received values still decodes: gauge is not obstruction. []
  - `no_decision_from_constant_report` — decision form of the lost-bit
    obstruction. []
  - `nonidentifiable_pair` — two distinct demands over one constant
    report; no report-only classifier agrees with both. [propext]
  - `verdict_pair` — both outcomes in one statement, differing only in
    the report: which side wins is a property of the report/demand
    pair, not of the sender. []
  ([] = depends on no axioms; full output in
  `receipts/first_contact_verdict_axioms.txt`.)

---

## 3. The finite laboratory: both sides, computed

`code/first_contact_lab.py` (stdlib, exact integers/`Fraction` only).
A decoder is declared to exist only when an exhaustive backtracking
search over **all** candidate decoder functions finds one; the
independent fiber condition must agree on every map in the cross-check
grids (35 maps, full agreement); mutation controls M1–M3 must fire.
Exit 0 on the delivered run; full output in
`receipts/first_contact_lab_output.txt`.

**Side A — contact is achievable (alien reports that work):**
- A1 *exotic alphabet*: an 8-state demand with 4 classes, reported as
  pulse-count tuples with a constant carrier coordinate — an encoding
  with no human notation in it. Decoder exists, and is **unique**
  (count 1): where a decoder exists it is forced, not inferred.
- A2 *gauge relabel*: the demand under a permutation of its values.
  Decoder exists (count 1). Relabelling is gauge, not obstruction.
- A3 *joint refinement*: parity alone and half alone each fail the
  identity demand on 8 states (obstruction pairs (0,2), (0,1)); the
  two-bit joint still fails (pair (0,4)); the three-bit joint report
  decodes exactly. The joint report is sufficient, and by
  `joint_least_iff` (§2) it is also necessary up to refinement.

**Side B — carrier-relative obstruction:**
- B1 *erasure*: a constant report against a two-class demand — 0
  decoders by exhaustive search, obstruction pair (0,1) exhibited.
  A partial merge (report (0,0,1,1) vs demand (0,1,1,0)) also fails,
  pair (0,1): merging *one* demanded pair is already fatal.
- B2 *nonidentifiability of presentations*: two distinct demands over
  one constant report; every report-only classifier disagrees with the
  identity demand somewhere (checked exhaustively). The receiver
  cannot tell *which* demand the other side carries.
- B3 *identification before transmission*: a sender process and a
  background (non-life) process produce **identical report sequences
  under all 15 probe sequences** of length ≤ 3 over a 2-probe class,
  while differing in exactly the hidden distinction at issue (a
  communicator is present or not). No protocol *inside this report
  class* identifies the sender — even though A3 shows a content
  channel would suffice if the sender were identified. Scope:
  relative to the stated probe set and channel; this is a finite
  model of the identification gap, not a claim about all channels.

**Quantification** (exact; brute force cross-checked against a
Stirling-number closed form on every row — the cross-check refuted
the first closed form tried, P(k, m), during development; refining
reports also decode, and the corrected form counts them):

| states | demand classes | values k | decodable reports | of | fraction |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 2 | 2 | 4 | 1/2 |
| 2 | 2 | 3 | 6 | 9 | 2/3 |
| 3 | 3 | 3 | 6 | 27 | 2/9 |
| 3 | 3 | 4 | 24 | 64 | 3/8 |
| 4 | 4 | 4 | 24 | 256 | 3/32 |
| 4 | 2 | 3 | 18 | 81 | 2/9 |
| 4 | 2 | 2 | 2 | 16 | 1/8 |

Reading: for a maximally fine demand (every state distinguished) over
an equal-size alphabet, only 3/32 of all report maps decode at n = 4,
and the fraction falls as the demand gets finer — *unless* the report
is a refinement, which always decodes. Richness of channel is not the
variable that matters; **preservation of the demanded distinctions**
is, and it is a measure-zero-ish accident for unstructured maps while
being automatic for refinements.

**Computed verdict** (the engine's, from the conditions above — not
hard-coded; each scenario's recorded prediction is checked against
its computed outcome and the run fails on any mismatch):

> Communication of a demand across carriers is possible **iff** a
> report preserving the demand's distinctions is received —
> equivalently, iff a joint refinement decoding both sides is what
> arrives. Identification of a communicator is a prior, separate
> condition, and it can fail relative to a report class even when a
> content channel would suffice.

Neither side wins outright. Side A wins every scenario where the
distinctions survive — including encodings with no human notation and
pure gauge differences. Side B wins every scenario where they do not,
and wins the *identification* round unconditionally within the B3
report class. The argument is settled by the fiber condition, case by
case, and the fiber condition is checkable.

---

## 4. Synthesis: are aliens easy to find and talk to?

**Finding them is the hard part; talking is the conditional part.**
That is the answer the finite evidence supports, stated at its exact
scope.

1. **Transmission was never the bottleneck.** A formula, an STFT, any
   inscription: these are late compressions of a carrier (C5). But the
   positive direction is stronger than the paper stated: *if* a report
   arrives that preserves the distinctions our demand makes, the
   decoder is not merely possible, it is **unique and forced** (A1,
   A2; `unique_decoder_iff`). No shared notation, no shared notation
   *history*, is needed — only distinction preservation. An alien
   encoding can be as exotic as it likes.
2. **Identification is the bottleneck, and it is prior.** Before any
   carrier discovery there is a prior question the paper's ordering
   (C8) lists as stage 1 and then treats too lightly: is the thing in
   front of us a carrier-bearer at all? Identification is
   observer-relative in the strong finite sense of B2/B3: relative to
   a report class, a life process and a non-life process can be
   *nonidentifiable* — not hard to distinguish, but indistinguishable,
   with the indistinguishability itself witnessed by identical report
   behavior over the whole probe class. This is the finite form of
   the estate's observer-relative nonidentifiability (an observer
   identifies a witness only relative to a nonempty admissible class
   of presentations it can separate).
3. **If One-Aleph obtains globally**, then this is not a quirk of our
   instruments; it is the shape of the situation. Every candidate
   other is given to us only through reports. A being is identifiable
   *to us* only relative to a report class; "life unlike our own" is
   precisely the case where our report class was not built to surface
   its distinctions — its state differences never appear in any
   channel we receive, so no finite observation protocol of ours
   separates it from non-life (B3 is the toy instance). The correct
   output of such a search is not "no life there." It is an
   **obstruction certificate**: the explicit pair — a distinction our
   demand requires, and the report behavior that merges it. Absence
   of a shared refinement is a fact about the pair (our demand, their
   presentation), never evidence of absence of the other side.
4. **The practical ordering that follows.** Spend on identification
   before transmission: widen the report class (new channels are new
   report maps, and refinement never hurts — a finer report decodes
   everything a coarser one did, by the fiber condition); exhibit
   obstruction pairs rather than null results; and treat any claimed
   contact as terminalized only when the joint-refinement condition
   is met for the *demands actually at stake*, with the certificate
   being a decoder that a checker ran — not a record that one exists
   (AuthorityEffect: None, as everywhere in this estate).

**What this does not establish.** Nothing here is astrobiology. The
Lean theorems are toy-carrier results (Unit/Bool/Fin carriers); the
laboratory is finite (≤ 8 states, probe sequences ≤ 3); the STFT
analysis is structural, not formalized. The conditional implication —
*if* the demand/report constitution of observers is the right global
frame, *then* identification is relative, prior, and the bottleneck —
is exactly as strong as its antecedent, and the antecedent is the
programme's standing hypothesis, not a result of this folder.

**Next test.** Mechanize the identification side at the same standard
as the transmission side: a Lean treatment of report-class-relative
nonidentifiability for the B3 shape (two processes, one report class,
identical behavior, different hidden distinction), joining the
existing Aleph nonidentifiability owner
(`fm/lean/Aleph/0.2.3.1.7.ObserverRelativeNonidentifiability.lean`)
rather than duplicating it; and extend the laboratory's probe model
from fixed sequences to adaptive protocols, where the choice of the
next probe may depend on reports so far.
