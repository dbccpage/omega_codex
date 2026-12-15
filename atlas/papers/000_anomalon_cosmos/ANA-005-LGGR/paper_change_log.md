# ANA-005-LGGR Change Log

**AuthorityEffect:** None.

---

## 2026-12-15 — Foundational account

Head at the start of this pass: `bc514db18c3e89eb996f310830e5a048451e6eeb`. No commit was made.

- Rewrote [README.md](README.md) as the account of one failure: local sufficiency does not establish global sufficiency. The reading-order table now has eight volumes. Each link is a manuscript file checked under `ANA-090-LGGR-I` through `ANA-097-LGGR-VIII`. The old local package directories (`lggr_i_evaluated_path_kernels/` and the rest) are not in this folder. The ANA-000–ANA-008 table is marked as a conceptual reading order, not a Lean import DAG.
- Retargeted [local_green_global_red_monograph_index.md](local_green_global_red_monograph_index.md) from those missing local directories to the same eight sibling manuscripts, and from the absent `000_witnessed_difference_programme` path to [ANA-004-WDP](../ANA-004-WDP/witnessed_difference_programme.md). The sentence that called the index a certification of six releases now says eight volumes. Rust `crates_rs` links that are not on disk are marked unresolved. Confirmed crate paths are recorded only where the file was present.
- Wrote [paper.md](paper.md), "Local Green, Global Red: Distinction, Composition, and the Cost of Repair". Stages A–D are the former editable, hidden, and priced chord notes, cited to DER-342, DER-338, DER-339, and, for the general priced-observation calculus, DER-340. Those four derivation files were opened. Their Lean proofs were not read and were not compiled.
- Replaced [editable_chord_square.md](editable_chord_square.md), [hidden_chord_square.md](hidden_chord_square.md), and [priced_hidden_chord_square.md](priced_hidden_chord_square.md) with pointers. The mathematics is in `paper.md`. It was not deleted.
- Added [paper_claim_ledger.md](paper_claim_ledger.md). Statuses are `prose derivation`, `existing DER citation`, or `open`.
- Updated paths in [LGGR_CLAIM_CROSSWALK.tsv](LGGR_ALEPH/LGGR_CLAIM_CROSSWALK.tsv) only where the relocated file was present. All 88 retargeted Volume I–V paths and the three Volume VI–VIII manuscript paths were files in this checkout. No row was deleted. The three inventory rows, `LGGR-VI-000`, `LGGR-VII-000`, and `LGGR-VIII-000`, stay `UNRESOLVED` because the claim inventory was not performed. The chord rows `LGGR-CH-001`–`LGGR-CH-014` now point at [paper.md](paper.md), which holds the statements; the old filenames are pointers. Their statuses were not raised.
- [LGGR_OPEN_QUESTIONS.md](LGGR_ALEPH/LGGR_OPEN_QUESTIONS.md) no longer describes Volumes VI–VIII as unfetched. It does not say the MUSE obligations are discharged. The verification receipt still says those claims were not verified.
- [LGGR_OBSTRUCTION_REGISTER.md](LGGR_ALEPH/LGGR_OBSTRUCTION_REGISTER.md) gains a section that points at the open-questions file. The historical items were left in place.

### PairwiseGlobalObstruction audit

The name was found. The file read is [fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean](../../../../fm/lean/Aleph/0.4.1.13.9.PairwiseGlobalObstruction.lean), namespace `PairwiseGlobalObstruction`, theorems `pairs_satisfiable`, `singleton_projections_full`, and `no_global_assignment`. They are a Boolean constraint triangle: every pair of $a=b$, $b=c$, and $c \ne a$ is satisfiable, and the three together are not. They were not compiled.

That is not the action-selection obstruction. The proposed witness, pairwise nonempty intersections of successful-action sets with an empty triple intersection, was not added and is `open` as `ANA005-ACT`.

Also checked, and not used as that owner:

- Organizational gluing is Volume II. The three named boundary theorems are declared in `ANA-091-LGGR-II/lean4/`. Their proofs were not read.
- `council_flip` in `fm/lean/Aleph/0.3.5.3.0.Papers009to014.lean` is a Boolean selector identity.
- `disagreement_preserving_side_channel_council_vs_collapsing_consensus` in `fm/lean/Aleph/1.1.0.0.201.LggrVIII.lean` is integer floor arithmetic on a fixed council example.

`fm/lean/Math/CognitiveWarfare/Source/PairwiseGlobalObstruction.lean` was absent. DER-10577 was not opened as a proof receipt.

### Refused

- No new obstruction calculus.
- Priced observation was not rebuilt. DER-340 already records it.
- The action-selection construction was not added.
- `Muse001LggrCore.lean`, `Muse002Correspondence.lean`, `Muse003Criterion.lean`, [LGGR_VERIFICATION_RECEIPT.md](LGGR_ALEPH/LGGR_VERIFICATION_RECEIPT.md), and [lggr_controls.py](LGGR_ALEPH/lggr_controls.py) were not deleted and were not re-run.
- `LGGR_ALEPH/` was not moved.
- `fm/lean` was not edited.
- No parent index outside this directory was edited.

### Links left unresolved

- DER-133 as a file under `dag/derivations/`. DER-342 names it as a parent.
- `atlas/papers/000_anomalon_cosmos/000_witnessed_difference_programme/witnessed_difference_programme.md`.
- `omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml`.
- `omega_engine/crates_rs/omega_wdp/src/lib.rs`.
- `omega_engine/crates_rs/omega_category_theory/src/lib.rs`.
- The package name `omega_epk` on those missing paths.
- `fm/lean/Math/CognitiveWarfare/Source/PairwiseGlobalObstruction.lean`.
- No crosswalk row had a missing relocated file. The unresolved crosswalk statuses from this pass are the three Volume VI–VIII inventory rows. Historical residuals that still say "unfetched" were left as the mining record. They are not a new verification.

### Parent index not edited

[atlas/papers/000_anomalon_cosmos/README.md](../README.md) still describes Volumes I–VIII as housed in `ANA-005-LGGR` (the status line, the primary-sources line, the tree comment, and the level table). Its links to `ANA-005-LGGR/README.md` and the monograph index still resolve. It does not link the moved manuscript paths. It was not edited.

### Recommended later layout

Not performed. A later pass could look like this, after a separate review of every relative link:

```text
ANA-005-LGGR/
├── README.md
├── paper.md
├── paper_claim_ledger.md
├── paper_change_log.md
├── local_green_global_red_monograph_index.md
├── code/
│   └── lggr_controls.py
├── lean4/
│   └── LGGRExamples.lean
├── evidence/
│   ├── claim_crosswalk.tsv
│   ├── obstruction_register.md
│   └── verification_receipt.md
└── archive/
    └── muse_reconstruction/
```

`LGGRExamples.lean` would only import mathematics that already has an owner. It would not introduce another obstruction calculus. The Muse files would move only as historical evidence. That move was not made.
