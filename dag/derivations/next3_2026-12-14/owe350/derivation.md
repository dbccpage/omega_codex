# OWE-350 — bounded advance: identification decoder boundaries

**AuthorityEffect: None. Research packet only. Status: OPEN — not DERIVED.**
The R7 question (whether R7 syntax/checker themselves yield the identification)
remains open; this packet sharpens *what any such identification must carry*
and prices the alternatives exactly.

Node: `OWE-350`, R6, `SPINE-R6-UNTRUNCATED-UNIVALENCE-UNIVALENT-HOST`,
inputs DER-14302, DER-701 (both DERIVED), `holds_on: univalent_identity_host_terms`.
Statement (node): partially discharged; DER-14302 prices the Lean equality
obstruction and supplies witnessed groupoid paths; safe Cubical Agda
`ObserverIdentity` establishes `(P ≡ Q) ≃ ExplicitPresIso P Q` for varying
set-valued carriers/readouts, XOR loops distinct, Agda 2.8.0.1/Cubical v0.9;
whether R7 syntax/checker yield this identification is open.

## Owners recovered (sequential GitHub reads, main `9d6efb99…`)

- `dag/derivations/08_finite_to_continuum/cubical_agda_track.md` — host
  comparison complete for set-valued carriers/readouts; `presentationIdentity`/
  `explicitIdentity`; R7 question separate and open. DER-701 = truncated form
  (isomorphic ⇒ equal in quotient, readings factor); Lean equality has at most
  one proof, so untruncated form unstatable with Lean `Eq` at xor.
- `dag/derivations/08_spine/der_14300_witnessed_identity_stage3.md` §2.3 —
  DER-14302: `WPath` univalence at 0 extra host terms; `bundledOfEq` surjective
  at `A=A` iff `IsSetPres A`; refuted at xor/off-image/globally;
  `univalent_identity_host_terms` = +1 host term when host `Eq` must carry
  untruncated automorphisms.
- `dag/derivations/owe_350_r7_presentation_paths/` (existing; README,
  CLAIM_LEDGER, campaign, native_boundary, disjoint_interchange,
  grade5_targets): finite-table compiler/decoder both round trips, derivable
  swap-word congruence, point-test characterization, verdict-bit obstruction
  (`bit_only_cannot_decode`), two interpretations of one accepted primitive,
  and a diagonal: no partial decoder from finite wires covers all
  automorphisms of an explicit infinite presentation. OWE-350 open at native
  rule selecting interpretation + congruence on the intended domain.
- Path correction: node artifacts list `agda/README.md`,
  `agda/ObserverIdentity.agda`, `agda/XorPresentation.agda`; at current main
  there is no top-level `agda/` — owners live at `fm/agda/` (README fetched:
  Agda `2.8.0.1-001a4ed`, Cubical v0.9 `b150186d…`, source SHA-256
  ObserverIdentity `72ab1977…`, XorPresentation `ac923535…`).
- Atlas packet: no atlas tooling/binary or local atlas dir available in this
  environment — gap recorded; owners above were recovered directly instead.
- Agda toolchain absent here (`agda: command not found`): Agda results are
  SUPPLIED receipts from `fm/agda/README.md`, not rechecked.

## What is new here (vs owners)

DER-14302 prices Lean `Eq` specifically; campaign prices the verdict bit
specifically; Agda supplies the univalent-host equivalence. This packet proves
the **abstract decoder boundaries** for an identification family
`Id P Q` with decoder `decode : Id P Q → PresIso P Q`, in standalone Lean
4.35.0 core (`Owe350Price.lean`, 263 lines, sha256 `a0ba9d7e…`), so the R7
obligation is stated as a checkable interface rather than per-host instances.
Reconstructed `Bij/Obs/Pres/PresIso` mirror owner fields (both maps, diff and
zero preservation, zero-relation laws); groupoid laws are owner-equivalent
(DER-700/14300) and are not claimed as new.

## Atomized claims

### PROVED (Lean 4.35.0 core, no Mathlib/sorry/admit/axiom/native_decide/Float)
- `no_surj_of_subsingleton`: if `Id` is subsingleton-valued and `P` has two
  distinct automorphisms, no decoder `Id → PresIso P P` is surjective.
- `no_surj_prop_valued`: every Prop-valued identity (Lean `Eq`, quotient
  equality, verdict proposition) fails surjectivity at xor, by proof
  irrelevance — one theorem for all such hosts.
- `isoOfEq` + `eq_not_surj_xor`: Lean `Eq` decodes (subst) but not
  surjectively at xor (instance of the above; compare DER-14302
  `bundledOfEq`/`not_hostEqUnivalentAt_xorPres`, same conclusion, wider scope).
- `no_surj_factor_subsingleton`: decoding factoring through any subsingleton
  (for example, one fixed accepted verdict with proof-irrelevant evidence)
  is not surjective. This is not an obstruction for an arbitrary Boolean
  readout: `Bool` has two elements and can label the two XOR loops.
  The source comment's verdict-bit example is valid only when that
  retained verdict is fixed or otherwise subsingleton.
- `bijOfBijectiveDecode`: bijective decode/encode ⇔ explicit
  `Bij (Id P Q) (PresIso P Q)` with both inverse laws — the exact interface a
  univalent host (Agda `explicitIdentity`, supplied) or an R7 judgment must
  meet. Witnessed carrier `Id := PresIso` meets it definitionally
  (`witnessedBij`, loops distinct) at zero extra host terms.
- `surj_forces_two_loops`: any surjective decoder at xor — in any host,
  R7 included — has two *distinct* identity elements decoding to identity
  and flip. Collapse is impossible; the identity type itself must carry
  the loops.
- `xor_loops_distinct`, `xor_aut_classify`: identity ≠ flip (action at
  `false`); every xor automorphism acts pointwise as identity or negation
  on carrier and identity on readout.
- Groupoid laws on forward carrier actions only: `comp_id_car`, `id_comp_car`, `comp_assoc_car`,
  `comp_inv_car`, `inv_comp_car`.

### FINITELY CHECKED
- `check_xor.py`: all 16 carrier/readout function pairs `Bool→Bool`;
  exactly 2 automorphisms `((0,1),(0,1))`, `((1,0),(0,1))`; readout fixed.
  Receipt `finite_receipt.txt`. (Boundary check; agrees with classification.)

### SUPPLIED (not rechecked here)
- Cubical Agda `(P ≡ Q) ≃ ExplicitPresIso P Q`, groupoid laws, distinct XOR
  paths, Agda 2.8.0.1-001a4ed / Cubical v0.9 — `fm/agda/README.md` receipt.
- DER-701 truncated quotient univalence; DER-14302 censuses and `WPath`
  results; campaign finite compiler/congruence/diagonal — owner documents.

### REFUTED
- At XOR, a proof-irrelevant or otherwise subsingleton identity cannot
  decode surjectively onto both distinct automorphisms. A fixed accepted
  verdict is such a collapse. A freely varying Boolean tag is not.
- Node artifact paths `agda/…` at current main — stale; owners at `fm/agda/…`.

### OPEN
- Whether R7 syntax/checker yield an `Id` meeting the `bijOfBijectiveDecode`
  interface on the intended (set-valued) domain, with native congruence —
  the original OWE-350 question, untouched by this packet.
- Atlas packet retrieval (tooling unavailable here).

## holds_on / boundary / not-established

- `holds_on`: `univalent_identity_host_terms` for the Agda equivalence
  (supplied); the decoder-boundary theorems themselves need only Lean core
  (`propext` at most — see receipt) and hold for *every* candidate `Id`,
  which is precisely why they price the host term: meeting the interface
  requires either witnessed data (0 extra terms, not host identity) or a
  non-UIP univalent host (+1 term), or an R7-native construction not yet
  supplied.
- Domain: bundled presentations with varying sorts, explicit two-sided
  isomorphisms preserving diff and zero; xor classification on `Bool/Bool`.
  No finiteness/enumeration assumption in the decoder obstruction.
  These results are not an exhaustive or mutually exclusive trichotomy:
  a non-subsingleton domain can still have a non-surjective decoder,
  and a surjective decoder need not be injective. The explicit inverse
  interface is sufficient and necessary for a witnessed bijection, not
  for mere surjectivity.
- Boundary check: xor (two loops, obstruction fires) vs rigid presentations
  (DER-14302: `Eq` surjective iff `IsSetPres`) — obstruction is exactly
  nontrivial automorphisms, nothing else.
- Not established: any R7-native identity judgment; Agda recheck; that the
  witnessed carrier *is* R7 identity (it is the reference interface);
  DERIVED status for OWE-350.

## Receipts (verbatim)

`lean_receipt.txt` — `elan run leanprover/lean4:v4.35.0 lean Owe350Price.lean`,
exit 0:
```
'Owe350.xor_loops_distinct' depends on axioms: [propext]
'Owe350.xor_aut_classify' depends on axioms: [propext]
'Owe350.no_surj_prop_valued' depends on axioms: [propext]
'Owe350.eq_not_surj_xor' depends on axioms: [propext]
'Owe350.no_surj_factor_subsingleton' does not depend on any axioms
'Owe350.bijOfBijectiveDecode' does not depend on any axioms
'Owe350.surj_forces_two_loops' depends on axioms: [propext]
'Owe350.comp_inv_car' depends on axioms: [propext]
```
`finite_receipt.txt`:
```
pairs_checked=16 automorphisms= 2 [((0, 1), (0, 1)), ((1, 0), (0, 1))]
PASS exactly identity and flip; readout fixed in both
```
Files: `Owe350Price.lean` (sha256 `a0ba9d7edba3076a242241da541bc6559f125f2add1ff62006f34303db9aac09`),
`check_xor.py`, `lean_receipt.txt`, `finite_receipt.txt`, this file.
