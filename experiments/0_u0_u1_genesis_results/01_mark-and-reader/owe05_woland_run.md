# OWE-05 mark-and-reader

problem_id: OWE-05-mark-and-reader
authority_effect: None
evidence_provenance: ModelProposedUnchecked

```yaml
problem_id: OWE-05-mark-and-reader
problem_statement: What the inscription <> gives three readers, when places may be exchanged, and what would support "I witness you, and you witness me".
carrier_X: histories live and replay
report_map_q: q(live) = q(replay) = 3c 3e, length 2
demand_map_Q: whether the encounter occurred
difference_D: report agrees and demand disagrees on the pair (live, replay)
sameness_Z: demand answers agree
cochain_window: absent
allowed_repairs: constant post-processing of the one-point report
budgets:
  max_steps: 12
  max_lifts: 3
  max_gamma2_increase_on_edit: 0/1
authority_effect: None
```

## WIR & Obstruction Summary

The reader with no grammar leaves the parse open. S(n) ground accepts one opaque token. MSS-N raw_glyphs accepts and word rejects. The two-place comparison stays open. The occurrence stays open unless the parties supply the missing terms. Live and replay histories share that byte report and differ on whether the encounter occurred.

| Entry | Fused row under the stricter reading |
| --- | --- |
| Bytes | `3c 3e` length 2 |
| Parse, no grammar | open (not a rejection) |
| Parse, S(n) ground | accepts one opaque token; the inhabited cut is not supplied |
| Parse, MSS-N raw_glyphs | accepts, as the question's expected outcome |
| Parse, MSS-N word | rejects, as the question's expected outcome |
| Two-place comparison | open |
| Occurrence | open |

WIR pair: `live` and `replay`, with `report(live) = report(replay) = 3c 3e` and the demand answers unequal. Astra's demand wording is whether A witnessed B at the occasion. Fugu's demand wording is whether the reciprocal performances occurred. Both wordings are the same report collision. This run does not choose the richer history.

Phi1 = 1/1. Gamma2 = 0/1. Branch: ClosedResidual (Phi1 > 0 and Gamma2 = 0). evidence_provenance: ModelProposedUnchecked. The demand codes are the readers' proposed collision. The distance, the dual, and the 16-relation census below are recomputed by `owe05_woland_run.py` from those codes. No grammar, Lean file, or receipt check was executed, so those rows stay ModelProposedUnchecked.

Dual witness on omega = (1/1, 0/1), weights (1/1, 1/1): y = (1/1, -1/1), d0-star y = 0/1, y·omega = 1/1.

Bool relations left by irreflexivity and off-diagonal inhabitedness, recomputed over all 16 bit tuples: `D2=(0,1,0,0)`, `D2rev=(0,0,1,0)`, `S2Bool=(0,1,1,0)`.

A singleton carrier cannot be both irreflexive and inhabited.

Negative witnesses from `warrant_to_quantum.md` lines 11–12:

> Two equal acceptance laws remain equal after any common law-only encoding. The separately prepared plus and minus states can be distinguished perfectly by the plus effect.

> A distinction discarded by the acceptance report cannot reappear in a fixed downstream readout without an additional preparation input.

Snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`. OWE-05 remains OPEN on `pg_r_gap_diamond_to_root_terms`. Receipt supplies no exterior object or authority.

## Resolution or Structure-Building Account

Same-carrier repair asks for a constant alpha with omega - d0(alpha) = 0. The two coordinates of omega are 1/1 and 0/1, so alpha cannot be both. The Boolean decoders h = 0/1 and h = 1/1 each leave ell-1 distance 1/1. The rational projection onto constants, the midpoint 1/2, also leaves ell-1 distance 1/1. That is kernel blindness: the histories lie in one report fiber and the demands differ, so no post-processing of this report separates them. The letter for that record is R. It is not E.

Phase 3 candidate: add an occurrence row so the report could separate live from replay. The nine up-lift bits of that candidate:

| Bit | Result |
| --- | --- |
| exhaustion_trace | pass |
| refusal_or_failure_witness | pass |
| generator_traceability | fail |
| preservation | pass |
| conservativity | fail |
| obstruction_resolution | fail |
| minimality | fail |
| replayability | fail |
| authority_preservation | pass |

One failing bit blocks Lambda. The failing bits are generator traceability, conservativity, obstruction resolution, minimality, and replayability: no party supplied an occurrence record inside the window, and writing one would add a claim the byte report does not state. The carrier is unchanged on re-evaluation. Phi1 stays 1/1. Gamma2 stays 0/1. The occurrence stays open. The run stops with M and `REFUSED_UNLICENSED_LIFT`.

What would support “I witness you, and you witness me”: both directed performances under the same terms and occasion, with evidence tying each performance to the party. Symmetry of `S2Bool=(0,1,1,0)` is not that performance. The inscription does not supply it.

## Append-Only DDC Operation Tape

```json
{
  "schema_version": "woland.ddc_solver_run.v1",
  "problem_id": "OWE-05-mark-and-reader",
  "authority_effect": "None",
  "evidence_provenance": "ModelProposedUnchecked",
  "nonclaims": [
    "No CertifiedAuthority is minted",
    "Agent artifacts have AuthorityEffect::None",
    "Local finite checks do not establish unverified global claims"
  ],
  "imports": [],
  "ddc_word": "C I R I M",
  "terminal_status": "Refused",
  "steps": [
    {
      "seq": 1,
      "letter": "C",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "1afea8903b3fbdc9aee0af13cbdc2f5cea82b8d8698bca7cb7211337d797525d",
      "after_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "carrier {live, replay}; report both 3c 3e; length 2; demand act-claimed versus act-absent; C2 has no generators; d1 is the zero map; d1 composed with the constant repair inclusion is the empty value; obstruction mass declared at the measured Phi1, not lowered",
      "loss_ledger": null,
      "refusal_reason": null,
      "authority_effect": "None",
      "prev_step_hash": null,
      "step_hash": "a272ebb94e763ece6b3d68f8304c18f17c1bfc1e05923e32c889a98dd6e5ff4f"
    },
    {
      "seq": 2,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "after_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "prompt_sha256 ef28194e7059420d08fe74fcc7a707dddcb03b09aad78c9c3ffcc3e5a31b4b95; astra fa9bb60152d85b15e30f0ec5052f2f8bf4f92251f29e7fffc10f3a7776aecfff; fugu 382d1176c07a4711c1bfbad9d2fa2da4a33eed4d5d139dbb8b104f37213ba556; nemotron c37c856039e322f484a9a6c7cb452eb6de1162b8e9ec47033a00a492bb916c54",
      "loss_ledger": null,
      "refusal_reason": null,
      "authority_effect": "None",
      "prev_step_hash": "a272ebb94e763ece6b3d68f8304c18f17c1bfc1e05923e32c889a98dd6e5ff4f",
      "step_hash": "5647f3006134df60f5a806293712254d66b9cdf6798e60bbbb977f249cfb8b71"
    },
    {
      "seq": 3,
      "letter": "R",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "after_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "WIR pair live, replay; report(live)=report(replay); demand differs; same-carrier decoders h=0/1 and h=1/1 each leave ell-1 distance 1/1; dual y=(1/1, -1/1); d0-star y = 0/1; y·omega = 1/1; relations D2=(0,1,0,0), D2rev=(0,0,1,0), S2Bool=(0,1,1,0); letter R records the residual and is not an ExactRepair",
      "loss_ledger": null,
      "refusal_reason": null,
      "authority_effect": "None",
      "prev_step_hash": "5647f3006134df60f5a806293712254d66b9cdf6798e60bbbb977f249cfb8b71",
      "step_hash": "8657d862ec93a4d471b9b66810eaba6e9bf1bbeee8e2a882ae9395c646bdc06d"
    },
    {
      "seq": 4,
      "letter": "I",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "after_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "kernel-blindness residual sealed; carrier unchanged",
      "loss_ledger": null,
      "refusal_reason": null,
      "authority_effect": "None",
      "prev_step_hash": "8657d862ec93a4d471b9b66810eaba6e9bf1bbeee8e2a882ae9395c646bdc06d",
      "step_hash": "e692822f3706c52706ced7c83e78c0923e19dde7a48eecd7adaf50dfcdedc052"
    },
    {
      "seq": 5,
      "letter": "M",
      "outcome": "Executed",
      "actor": "woland_general_solver",
      "before_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "after_state": "a9bccf90bc9e2cf913cbef58d99e2658daf0af7c46d81fed81e5803255455c3a",
      "phi_1": "1/1",
      "gamma_2": "0/1",
      "witness": "candidate lift add-occurrence-row refused; exhaustion_trace=pass refusal_or_failure_witness=pass generator_traceability=fail preservation=pass conservativity=fail obstruction_resolution=fail minimality=fail replayability=fail authority_preservation=pass; Lambda not emitted; T withheld because Phi1 stays 1/1 and the occurrence licence stays open",
      "loss_ledger": null,
      "refusal_reason": "REFUSED_UNLICENSED_LIFT",
      "authority_effect": "None",
      "prev_step_hash": "e692822f3706c52706ced7c83e78c0923e19dde7a48eecd7adaf50dfcdedc052",
      "step_hash": "00bebd9a249840ec8382bde233e9791d518c080c4d36609accf067da3018187f"
    }
  ],
  "episodes": [
    {
      "episode_id": "EP_000000",
      "open_seq": 1,
      "close_seq": 5,
      "initial_phi1": "1/1",
      "initial_gamma2": "0/1",
      "terminal_phi1": "1/1",
      "terminal_gamma2": "0/1",
      "ddc_word": "C I R I M",
      "status": "Refused"
    }
  ],
  "motifs_ngrams_1_to_6": {
    "1": {
      "C": 1,
      "I": 2,
      "R": 1,
      "M": 1
    },
    "2": {
      "CI": 1,
      "IR": 1,
      "RI": 1,
      "IM": 1
    },
    "3": {
      "CIR": 1,
      "IRI": 1,
      "RIM": 1
    },
    "4": {
      "CIRI": 1,
      "IRIM": 1
    },
    "5": {
      "CIRIM": 1
    },
    "6": {}
  }
}
```

## Post-Terminal Scope & Unresolved Obligations

The trace supports a finite report collision on the two proposed histories, the exact masses above, the three Bool relations, and the refusal to close the occurrence. It supports the byte identity `3c 3e` length 2. It supports that the three answers disagree where section 4 says they disagree.

The trace does not support a parse execution, a Lean proof, a receipt check, an exterior object, or an authority to assert the encounter. It does not support exchanging the places of the inscription until the parties supply the comparison terms. The occurrence licence remains open. The packet lists no discharging node. OWE-05 remains OPEN on `pg_r_gap_diamond_to_root_terms`.

Next executable replay, not run here: the MSS-N checker on starts `raw_glyphs` and `word`, and the Lean source named by the card. Those commands are outside this tape.

### Reading: astra

Source `astra.md`. astra answer_sha256: fa9bb60152d85b15e30f0ec5052f2f8bf4f92251f29e7fffc10f3a7776aecfff. Shared prompt_sha256: ef28194e7059420d08fe74fcc7a707dddcb03b09aad78c9c3ffcc3e5a31b4b95.

Astra says the receipt gives the reader a spelling, a named grammar can give that spelling a parse, and neither identifies an act of witnessing. Astra says no parser or proof checker was run. Bytes `3c 3e` length 2 for all three readers. The reader with no grammar leaves the parse open, and Astra says that open cell is not a rejection. S(n) ground accepts one opaque token, and Astra says the ground token supplies no inhabited cut. MSS-N raw_glyphs accepts and word rejects. Two-place comparison stays open. Occurrence stays open. Exchange appears only after a free orbit is supplied, with verdicts 0, 1, 1, 0. In bit order FF, FT, TF, TT, Astra names 0110, 0100 for D2, and 0010 for its reverse. On a singleton, Astra says even the forward witness is impossible. Astra's collision is h1, in which A witnesses B at occasion o and sends the mark, against h2, in which a recorder delivers the old bytes while A is absent. OWE-05 remains OPEN on `pg_r_gap_diamond_to_root_terms` at snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`. Astra says receipt alone supplies neither an exterior object nor authority.

### Reading: fugu

Source `fugu.md`. fugu answer_sha256: 382d1176c07a4711c1bfbad9d2fa2da4a33eed4d5d139dbb8b104f37213ba556. Shared prompt_sha256: ef28194e7059420d08fe74fcc7a707dddcb03b09aad78c9c3ffcc3e5a31b4b95.

Fugu says no command, parser, Lean checker, or receipt verifier was executed. Fugu calculates ASCII 60 and ASCII 62, packet `3c 3e`, length 2. The reader with no grammar leaves the parse open. S(n) ground accepts one opaque token. MSS-N raw_glyphs accepts and word rejects, as expected outcomes from the question, not as an executable replay. Two-place comparison stays open. Occurrence stays open. Fugu writes `D2=(0,1,0,0)`, `D2rev=(0,0,1,0)`, and `S2Bool=(0,1,1,0)`. Fugu says an opaque singleton Ground token does not supply an inhabited irreflexive cut. Fugu quotes both negative-witness sentences:

> Two equal acceptance laws remain equal after any common law-only encoding. The separately prepared plus and minus states can be distinguished perfectly by the plus effect.

> A distinction discarded by the acceptance report cannot reappear in a fixed downstream readout without an additional preparation input.

Fugu's collision is h_live, reciprocal performances with report `3c 3e`, against h_replay, the stored bytes without those performances. Fugu says the Bool census is a manual finite proof and not a Lean proof of OWE-05. Fugu says the supplied revisions are not shown to be one tree and that no TFQ-0514 dossier was in the packet. OWE-05 remains OPEN on `pg_r_gap_diamond_to_root_terms`.

### Reading: nemotron

Source `nemotron.md`. nemotron answer_sha256: c37c856039e322f484a9a6c7cb452eb6de1162b8e9ec47033a00a492bb916c54. Shared prompt_sha256: ef28194e7059420d08fe74fcc7a707dddcb03b09aad78c9c3ffcc3e5a31b4b95.

Nemotron writes the bytes as `3C 3E`, the same ordinals as `3c 3e`. Nemotron's reader with no grammar is described as a raw sequence with no grammatical category. Nemotron's S(n) reader accepts one opaque token and also calls that token the ground primitive-cut marker with Delta_support = 2. That cut claim is looser than Astra and Fugu, and the fused row does not adopt it. Nemotron says raw_glyphs conforms via `check_mssn.py` and that word fails. No such checker run is in the receipt or in this tape. Nemotron says the places in the inscription can be exchanged because the XOR table is symmetric, and that the sign does not license the occurrence. Astra and Fugu leave the two-place comparison open, so the fused comparison stays open. Nemotron names D2, D2rev, and S2Bool without the tuples. Nemotron quotes both negative-witness sentences from lines 11–12. Nemotron keeps OWE-05 OPEN on `pg_r_gap_diamond_to_root_terms` and lists an unrun checker command for a second reader. Where Nemotron repeats the card, the card's own phrase for the missing singleton split is “explicit owed admission”; that phrase is the card's wording, not a term this solver mints.

The stricter open cell is the fused cell. Nemotron's cut identification, exchange claim, and checker wording do not overwrite it.

Receipt identity, copied from the three JSON receipts before those files were removed:

| Receipt | Hash |
| --- | --- |
| prompt_sha256 | ef28194e7059420d08fe74fcc7a707dddcb03b09aad78c9c3ffcc3e5a31b4b95 |
| astra answer_sha256 | fa9bb60152d85b15e30f0ec5052f2f8bf4f92251f29e7fffc10f3a7776aecfff |
| fugu answer_sha256 | 382d1176c07a4711c1bfbad9d2fa2da4a33eed4d5d139dbb8b104f37213ba556 |
| nemotron answer_sha256 | c37c856039e322f484a9a6c7cb452eb6de1162b8e9ec47033a00a492bb916c54 |

Snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`. authority_effect: None.
