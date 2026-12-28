# ANA-006-COGOPS/004 — Consolidated Receipts

Consolidation of the six files formerly in this `receipts/` folder,
made 2026-12-27 against live main `6b30962e19e0fd469bd3244c7c9be15baca02255`.
Each original file's complete content is reproduced verbatim in a
fenced block below, with its byte size, SHA-256 of content, and git
blob SHA at that base. Preservation check: every fact, hash, and
result in the originals appears in its block; the SHA-256 of each
block's content (between the fences, with a single trailing newline
as in the original) recomputes to the recorded value. The originals
are listed in the accompanying DELETION_LEDGER.md (abort-if-differ
on the blob SHAs below) and are deleted only against this file.

Independent re-verification performed at consolidation (Lean
v4.35.0, assembled closure, not an exact-tree lake build): all three
Lean modules compile exit 0; axiom footprints reproduce the three
`*_axioms.txt` receipts exactly, and the full CarrierBridge audit
additionally shows `interpTransport_of_kerLE` at
[propext, Classical.choice, Quot.sound] (the receipt lists only
the nine headline theorems). File SHA-256 values in
`verification_2026-12-25.json` still match the tree at this base.

---

## carrier_bridge_axioms.txt

- Bytes: 696
- SHA-256: `c34427a47e0bc11a53f55b867f96988ee7f4ecd9281a5c2bb0415d031a63b12a`
- Git blob SHA (base 6b30962e): `6b69379dec65444255da5e2fd05a0424cbb69053`
- Attests: Axiom footprints for CarrierBridge.lean (9 headline theorems)

````
'CarrierBridge.kerLE_of_lawful' does not depend on any axioms
'CarrierBridge.kerLE_of_commEvent' does not depend on any axioms
'CarrierBridge.interpTransport_iff_kerLE' depends on axioms: [propext, Classical.choice, Quot.sound]
'CarrierBridge.interpTransport_computed' depends on axioms: [propext, Quot.sound]
'CarrierBridge.acceptance_blocks_despite_interp_transport' does not depend on any axioms
'CarrierBridge.image_conditions_insufficient' does not depend on any axioms
'CarrierBridge.kerLE_not_decidable_from_sender' depends on axioms: [propext]
'CarrierBridge.missing_field_not_contact' depends on axioms: [propext]
'CarrierBridge.raw_inscription_not_contact' depends on axioms: [propext]
````

## first_contact_lab_output.txt

- Bytes: 1570
- SHA-256: `f05e7950cfdd90e92d626befec7d582a203ac0ae4cb9a4b31549bef69f6270d0`
- Git blob SHA (base 6b30962e): `2ccfbb74ee1846667587f7c3b3303fc969e41d1d`
- Attests: Output of code/first_contact_lab.py (scenario table, cross-checks, grids, verdict)

````
A1_exotic_alphabet           side A  decoder_exists=True  decoders=1  obstruction=None
A2_gauge_relabel             side A  decoder_exists=True  decoders=1  obstruction=None
A3a_parity_alone             side A  decoder_exists=False  decoders=0  obstruction=(0, 2)
A3b_half_alone               side A  decoder_exists=False  decoders=0  obstruction=(0, 1)
A3c_joint_report             side A  decoder_exists=False  decoders=0  obstruction=(0, 4)
A3d_joint_all_bits           side A  decoder_exists=True  decoders=1  obstruction=None
B1_constant_report_erases    side B  decoder_exists=False  decoders=0  obstruction=(0, 1)
B1b_partial_merge            side B  decoder_exists=False  decoders=0  obstruction=(0, 1)
B2_nonidentifiability        computed=True
B3_identification_blocked    computed=True over 15 probe sequences
cross-check agreement        35 maps
grid states=2 classes=2 k=2: decodable 2 of 4 = 1/2
grid states=2 classes=2 k=3: decodable 6 of 9 = 2/3
grid states=3 classes=3 k=3: decodable 6 of 27 = 2/9
grid states=3 classes=3 k=4: decodable 24 of 64 = 3/8
grid states=4 classes=4 k=4: decodable 24 of 256 = 3/32
grid states=4 classes=2 k=3: decodable 18 of 81 = 2/9
grid states=4 classes=2 k=2: decodable 2 of 16 = 1/8
VERDICT: conditional: communication of a demand across carriers is possible iff a report preserving the demand's distinctions is received (equivalently a joint refinement decodes both sides); identification of a communicator is a prior, separate condition and can fail relative to a report class even when a content channel would suffice
````

## first_contact_verdict_axioms.txt

- Bytes: 429
- SHA-256: `49c4eb80269d925fd98c8eea58f282aa04de5b5299cb43d13baae811ffd462f4`
- Git blob SHA (base 6b30962e): `c7f0eb8f5553c73936251f3168c75591903877ea`
- Attests: Axiom footprints for FirstContactVerdict.lean (6 theorems)

````
'FirstContactVerdict.joint_factors_both' does not depend on any axioms
'FirstContactVerdict.joint_least_iff' does not depend on any axioms
'FirstContactVerdict.relabel_factors' does not depend on any axioms
'FirstContactVerdict.no_decision_from_constant_report' does not depend on any axioms
'FirstContactVerdict.nonidentifiable_pair' depends on axioms: [propext]
'FirstContactVerdict.verdict_pair' does not depend on any axioms
````

## verification.json

- Bytes: 2199
- SHA-256: `589cfe33131ac9162ad60759f526bfeafefb8894110a2b8fa3d96814abb3dfd8`
- Git blob SHA (base 6b30962e): `16ce43ddf4f12c1c40731e33c8a4a6b5fb75c8be`
- Attests: Deposit verification record (2026-11-09): source sha256s, sorry counts, axiom dependencies, CI description

````
{
 "paper": "008_carrier_relative_first_contact",
 "generated": "2026-11-09",
 "lean_toolchain": "leanprover/lean4:v4.35.0 (repository pin, CI) and v4.33.0 (local), core only, no Mathlib; replay command: python -B tools/replay_papers_007_008.py",
 "deposit": {
  "doi": "10.5281/zenodo.20439167",
  "paper_version": "0.1.0",
  "files_supplied_by_author": "2026-11-08"
 },
 "sources_sha256": {
  "WTFATA.lean": "501313f916ce7ae65588df8811bbb5e7df56151896eb36aac157c97e6fd928be",
  "carrier_relative_first_contact_v0.1.0.pdf": "ce201d9e5b64183072fdc8a1cb259a978812e6158d7c5079fc13dca9fb5c696e",
  "first_contact_not_formula_transmission.pdf": "3952ed53f1468506e9a7d28ebd86c03d9b47488501247275a4d0800e26dd999e"
 },
 "lean_sha256": {
  "WTFATA.lean": "501313f916ce7ae65588df8811bbb5e7df56151896eb36aac157c97e6fd928be",
  "CarrierBridge.lean": "3f6d29ad471da2cdd8b7a6ee5c0c0f8249fb401ae5200ef583742d821730142a"
 },
 "wtfata_identical_to_source": true,
 "sorry_count": {
  "WTFATA.lean": 0,
  "CarrierBridge.lean": 0
 },
 "axiom_dependencies": {
  "WTFATA": {
   "WTFATA.no_carrier_independent_interpretation": [],
   "WTFATA.carrier_selection_suffices": [],
   "WTFATA.selected_carrier_suffices": [],
   "WTFATA.no_transport_accept_reject": [],
   "WTFATA.no_comm_accept_reject": []
  },
  "CarrierBridge": {
   "CarrierBridge.kerLE_of_lawful": [],
   "CarrierBridge.kerLE_of_commEvent": [],
   "CarrierBridge.interpTransport_iff_kerLE": [
    "propext",
    "Classical.choice",
    "Quot.sound"
   ],
   "CarrierBridge.interpTransport_computed": [
    "propext",
    "Quot.sound"
   ],
   "CarrierBridge.acceptance_blocks_despite_interp_transport": [],
   "CarrierBridge.image_conditions_insufficient": [],
   "CarrierBridge.kerLE_not_decidable_from_sender": [
    "propext"
   ],
   "CarrierBridge.missing_field_not_contact": [
    "propext"
   ],
   "CarrierBridge.raw_inscription_not_contact": [
    "propext"
   ]
  }
 },
 "carrier_bridge_imports": [
  "WTFATA",
  "ObserverBridge"
 ],
 "ci": "tools/verify.py runs tools/replay_papers_007_008.py: compiles the three paper modules with real imports, audits axioms, checks WTFATA.lean against sources/, regenerates and compares both census receipts"
}
````

## verification_2026-12-25.json

- Bytes: 3332
- SHA-256: `81d36561049b3ea56be22e64157fe778a1f532c2382f71e4a137c2fca3c06cea`
- Git blob SHA (base 6b30962e): `dc3437082740c39a0cdc3fdc1797b997227bb65d`
- Attests: Re-verification record (2026-12-25): assembled-closure baseline, post-edit file sha256s, lab summary

````
{"authority_effect":"None","axiom_dependencies":{"CarrierBridge":"unchanged; see receipts/carrier_bridge_axioms.txt","FirstContactVerdict":{"FirstContactVerdict.joint_factors_both":[],"FirstContactVerdict.joint_least_iff":[],"FirstContactVerdict.no_decision_from_constant_report":[],"FirstContactVerdict.nonidentifiable_pair":["propext"],"FirstContactVerdict.relabel_factors":[],"FirstContactVerdict.verdict_pair":[]},"WTFATA":{"WTFATA.carrier_selection_suffices":[],"WTFATA.no_carrier_independent_interpretation":[],"WTFATA.no_comm_accept_reject":[],"WTFATA.no_transport_accept_reject":[],"WTFATA.selected_carrier_suffices":[]}},"base_commit":"60b87d577abdc9937ac31da1b70d9c9ff7d839a3","baseline_check":{"carrier_bridge_closure":"Assembled closure, NOT an exact-tree build: fm/lean/Aleph/0.2.3.0.0.ObserverBridge.lean (the canonical owner) built as module ObserverBridge, with its import closure built from the same head: Aleph 0.0.0.0.0.PreMark, 0.0.0.0.0.Mark, 0.0.0.0.0.MinusOne, 0.0.0.0.1.Relation, 0.0.0.0.2.Reports, 0.0.0.0.3.Obstruction, 0.0.0.0.4.Refinement, 0.0.1.1.0.BooleanDifference, 0.2.1.0.0.Collision, 0.0.2.1.0.PrimitiveDifference, 0.0.2.1.1.ZeroEquivalence, 0.2.4.0.6.Observation, and fm/lean/Math/InformationTheory/ReportFiberDescent.lean. All 14 modules exit 0 under v4.35.0. The exact-tree fm/lean lake build is not claimed.","note":"Before any edit, the staged copies of WTFATA.lean and CarrierBridge.lean were byte-identical to the deposit sources recorded in receipts/verification.json (sha256 501313f9... and 3f6d29ad...). Both compiled exit 0 and the printed axiom footprints reproduced receipts/wtfata_axioms.txt and receipts/carrier_bridge_axioms.txt exactly."},"edits_to_existing_lean":"Header/comment corrections only (stale deposit paths and the Part II stub description in WTFATA.lean; build note in CarrierBridge.lean). No proof or definition changed; post-edit compiles exit 0 and CarrierBridge axiom output is byte-identical to the prior receipt.","files_after_edit_sha256":{"code/first_contact_lab.py":"c61771cf915ec25900204f5d9403922df4a694211d42f1641f5626c8df526588","lean/CarrierBridge.lean":"fcd4197ab1257e11f6182e297259f582b336900c66ccd57f4b19cb2503f4d94e","lean/FirstContactVerdict.lean":"08248902382c20953e990ebaacdede53de4fc20fc1dfc91de82999f507859165","lean/WTFATA.lean":"bfb71d3f9bb9ef1f4794cf8541a4846097550e3334082902f3498c2bb0c11dea"},"generated":"2026-12-25","lean_toolchain":"leanprover/lean4:v4.35.0 (fm/lean pin), core only, no Mathlib","paper":"ANA-006-COGOPS/004_carrier_relative_first_contact","python_lab":{"command":"python3 code/first_contact_lab.py","exit":0,"output_receipt":"receipts/first_contact_lab_output.txt","python":"3.12.3","summary":"8 scenarios computed (3 decoder-exists, 5 obstructed with exhibited obstruction pairs); nonidentifiability and identification-blocked checks true (15 probe sequences); fiber condition agrees with exhaustive decoder search on all 35 cross-check maps; decodable-report counts agree with the Stirling closed form on all 7 grid rows; mutation controls M1-M3 all fire. One control caught a real error during development: the first closed form P(k,m) was refuted by brute force (18 != 6) and corrected; the correction is documented in the source."},"sorry_count":{"CarrierBridge.lean":0,"FirstContactVerdict.lean":0,"WTFATA.lean":0}}
````

## wtfata_axioms.txt

- Bytes: 335
- SHA-256: `3b9a01b9a6d058cb714fdff4d9333a6f25a588b1fe55e242e11367b2c745b32e`
- Git blob SHA (base 6b30962e): `9fdda38548e65fb80a6a293e29d78a611020a206`
- Attests: Axiom footprints for WTFATA.lean (5 theorems)

````
'WTFATA.no_carrier_independent_interpretation' does not depend on any axioms
'WTFATA.carrier_selection_suffices' does not depend on any axioms
'WTFATA.selected_carrier_suffices' does not depend on any axioms
'WTFATA.no_transport_accept_reject' does not depend on any axioms
'WTFATA.no_comm_accept_reject' does not depend on any axioms
````
