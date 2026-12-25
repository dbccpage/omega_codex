# Agda → Lean Reconstruction Ledger · OWE-350 Presentation Identity

**Commission** (Jeremy Carroll, 2026-12-25): reconstruct the derivations depending on
Agda to use Lean instead, then delete `fm/agda`.

**Base**: verified at `main` `0055b45cf16ac1cbf922e2219d54b3f7ab3515e2`; before the
push, all sixteen staged base files were re-fetched at the then-current head
`0c6efd68fa430ba2e1f9d2c978017333eff0870f` and confirmed byte-identical, so the
verification carries to the push base unchanged. (The census in the commission was
taken near `72cce7d4` and was re-run at `0055b45c` — same dependents, plus the
index/audit hits classified in §4.)

**Sources reconstructed** (byte-identical to the files checked by the retired
`fm/agda/README.md` receipts; SHA-256 recomputed from the fetched copies at this head):

| Agda source | Bytes | SHA-256 |
|---|---|---|
| `fm/agda/ObserverIdentity.agda` | 8,187 | `72ab1977f5518e4a6281a97c07aee438247ae96adf27ddd0d0e68889d13cc87d` |
| `fm/agda/XorPresentation.agda` | 1,532 | `ac923535023583feabbf68df89a007b5da7786994bb3f748af675534776c601f` |

**Verification host**: Lean 4.35.0 (`leanprover--lean4---v4.35.0`), core only, in an
assembled closure of the four owner modules below plus the new residue module
(build order and module names as in §5). No `sorry`/`axiom`/`admit` in any module;
axiom footprints in `agda_lean_reconstruction_axioms.txt` beside this ledger.
Evidence classes used below: **KERNEL** = Lean kernel-checked at this head in the
assembled closure, footprint ⊆ {propext, Quot.sound}; **DEFINITIONAL** = the Lean
owner carries the same content by construction (the Agda declaration is a restatement
of data the Lean record already is); **PARTIAL** = the Lean form that is provable is
stated and checked, and the cubical-only remainder is named; **GAP–PRICED** = no Lean
form exists, and a Lean theorem proves the obstruction (this is the priced content of
OWE-350 itself, not a reconstruction defect).

## 1 · `XorPresentation.agda` → Lean

| # | Agda declaration | Lean reconstruction | Class |
|---|---|---|---|
| X1 | `Presentation` (record: `Carrier : Type`, `delta : Carrier → Carrier → Bool`) | `WitnessedDifference.FamilyClosureNaturality.DiffObs X Bool`; bundled as `WitnessedDifference.PresentationIdentity.Pres` | DEFINITIONAL |
| X2 | `xor` (pattern-matched Boolean xor) | Lean core `xor` on `Bool`, used as `xorObs.delta` | KERNEL |
| X3 | `xorPresentation` | `WitnessedDifference.PresentationIdentity.xorObs`; bundled `WitnessedDifference.WitnessedIdentityGroupoid.xorPres` | KERNEL |
| X4 | `xor-preserved : xor a b ≡ xor (not a) (not b)` | **New** `WitnessedDifference.ObserverIdentity.xor_preserved` (it is the `delta_transport` field of `PresentationIdentity.negIso`, previously unnamed standalone) | KERNEL, 0 axioms |
| X5 | `xor-along-flip` (`PathP` over `ua notEquiv`) | No Lean `Eq`/`PathP` form. Its content — a self-identification of the XOR presentation acting by negation — is carried by `negIso` as a witnessed path (`xorNegPath`) | GAP–PRICED |
| X6 | `flip-path : xorPresentation ≡ xorPresentation` | `WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath : WPath xorPres xorPres` | PARTIAL (witnessed path replaces cubical path) |
| X7 | `flip-path-transports-false` (transport along the path sends `false` to `true`, via `uaβ`) | **New** `WitnessedDifference.ObserverIdentity.negIso_car_false : negIso.car.fwd false = true` (`rfl`). The transport-along-`Eq` form is exactly what `not_hostEqUnivalentAt_xorPres` refutes | PARTIAL, 0 axioms |
| X8 | `flip-path-distinct : flip-path ≡ refl → ⊥` | `WitnessedDifference.WitnessedIdentityGroupoid.xorPres_paths_distinct` and new `WitnessedDifference.ObserverIdentity.xorFlip_ne_refl` (both from `PresentationIdentity.negIso_ne_refl`): the two witnessed paths are distinct records. At the `Eq` level the statement is not false but unstatable as a distinction — Lean `Eq` proofs are a subsingleton | PARTIAL |

## 2 · `ObserverIdentity.agda` → Lean

| # | Agda declaration | Lean reconstruction | Class |
|---|---|---|---|
| O1 | `Sorts`, `Raw`, `Laws`, `Observer`, `Presentation` (bundled) | `DiffObs X R` (DER-130) and `Pres` (DER-701). Two honest differences: (a) Agda's readout lands in `hProp`; Lean's `Zero : R → Prop` is the same notion, since Lean `Prop` is proof-irrelevant. (b) Agda's `Laws` bundle `isSet A` and `isSet R`; Lean `DiffObs` carries no h-level hypotheses — the h-level content is relocated, not dropped: every `WPath A B` is 0-truncated (`WitnessedIdentityGroupoid.wpath2_subsingleton`, `wpath2EquivEq`), and being a witnessed set is a per-presentation property with a criterion (`WitnessedUnivalencePrice.IsSetPres`, `isSetPres_iff_aut_trivial`) | DEFINITIONAL, with (b) KERNEL |
| O2 | `Maps S T = (A ≃ B) × (R ≃ T)` | `Bij X X' × Bij R R'` — Lean `Bij` is the explicit-inverse form of `≃` | DEFINITIONAL |
| O3 | `Keeps` (δ-preservation equation × zero-preservation iff) | The two fields `PresIso.delta_transport`, `PresIso.zero_transport` | DEFINITIONAL |
| O4 | `PresIso P Q = Σ[ e ∈ Maps ] Keeps` | `PresIso P Q` (DER-130); bundled form `WPath A B` (DER-14300) | DEFINITIONAL |
| O5 | `sortEquiv : (S ≡ T) ≃ Maps S T` | Forward direction: `PresentationIdentity.PresIso.ofEq`, bundled `WitnessedUnivalencePrice.bundledOfEq`. Reverse direction is univalence for pairs of types and does not exist in Lean; the bundled analogue is refuted in general (`hostEqUnivalenceOnClass_iff_rigid_discrete`: it holds iff the class is rigid and already discrete) | GAP–PRICED |
| O6 | `fixed : (u ≡ v) ≃ Keeps u v ids` | **New** `WitnessedDifference.ObserverIdentity.eq_iff_keepsId` and `fixedBij : Bij (PLift (P = Q)) (PLift (KeepsId P Q))`, with `KeepsId` the identity-map preservation data. `Eq` replaces the cubical `≡`; both sides are propositions, hence the `PLift` form, exactly as `wpath2EquivEq` lifts `K = L` | KERNEL, [propext, Quot.sound] |
| O7 | `observerFiber` (the `fixed` equivalence transported along a sort path, `PathP` form) | No `PathP` in Lean. Its role — relating identity to preservation data across *different* sorts — is discharged by construction: `WPath A B` is *defined* as `PresIso A.obs B.obs`, so no transport step is needed | GAP–PRICED (role discharged definitionally) |
| O8 | `presentationIdentity : (P ≡ Q) ≃ PresIso P Q` | `WitnessedUnivalencePrice.wpathUnivalenceBij : Bij (WPath A B) (PresIso A.obs B.obs)` — the untruncated equivalence with witnessed paths in place of the cubical path type. The host-`Eq` form is refuted: `PresentationIdentity.xorObs_aut_not_from_host_eq`, `WitnessedUnivalencePrice.not_global_hostEqUnivalence` | PARTIAL (WPath form KERNEL, 0 axioms for the bijection; Eq form refuted) |
| O9 | `ExplicitPresIso`, `explicitIdentity` | Lean `PresIso` is already built from explicit `Bij` data (forward map, backward map, both inverse laws), so the explicit form is the only form; `wpathUnivalenceBij` is stated with it | DEFINITIONAL |
| O10 | `identity`, `compose`, `inverse` | `PresIso.refl`, `PresIso.trans`, `PresIso.symm` (DER-130) | KERNEL |
| O11 | `mapsDetermine` (a `PresIso` is fixed by its maps, since `Keeps` is a proposition) | `PresentationIdentity.PresIso.ext` (with `Bij.ext`) | KERNEL, [Quot.sound] |
| O12 | `leftId`, `rightId`, `leftInverse`, `rightInverse`, `associative` (groupoid laws) | `PresentationIdentity.PresIso.refl_trans`, `trans_refl`, `trans_symm`, `symm_trans`, `trans_assoc`, plus `symm_symm` (DER-700); witnessed-path forms `WitnessedIdentityGroupoid.compPath_assoc`, `idPath_comp`, `compPath_id`, `compPath_inv`, `invPath_comp`, `invPath_inv` (DER-14300) | KERNEL, [Quot.sound] |
| O13 | `xorObserver` (the XOR observer with its three laws) | `PresentationIdentity.xorObs` | KERNEL |
| O14 | `xorFlip : PresIso xorObserver xorObserver` | `PresentationIdentity.negIso`; bundled `xorNegPath` | KERNEL |
| O15 | `xorLoopsDistinct` (the identity and flip loops are distinct paths) | `xorPres_paths_distinct` (the two witnessed paths differ and no `WPath2` joins them) and `WitnessedUnivalencePrice.xorPres_wpath_two_elements` (they are *all* the witnessed self-identifications: exactly two). The cubical-path reading has no Lean `Eq` counterpart (subsingleton), which is the same priced gap as O8 | PARTIAL |

**Net new Lean**: one module, `fm/lean/Math/WitnessedDifference/ObserverIdentity.lean`
(rows X4, X7, O6, and the bundled restatement in X8). Everything else is a mapping to
existing owners — no duplicates were created. The Agda files' own README comparison
table had already recorded this division of labour (its "fixed comparison target"
§§1–4): the Lean side carried DER-130/700/14300/14302, and the Agda side was the
second-host check. This reconstruction retires the second host; it does **not**
discharge OWE-350, whose remaining question — whether the R7 syntax and checker
themselves yield this identification — is untouched, and whose node statement and
statement hashes are unchanged.

## 3 · Dependent rewires (live pointers)

| Dependent | Call | Change |
|---|---|---|
| `dag/derivations/owe_350_r7_presentation_paths/claim_ledger.md` | Living ledger | §4 dossier references: `fm/agda/README.md`, `fm/agda/ObserverIdentity.agda` → this ledger + the Lean owner modules; dated reconstruction note added under §4. Quoted node statement left byte-identical (it is pinned by `statement_sha256` in the node) |
| `dag/derivations/owe_350_r7_presentation_paths/README.md` | Living dossier entry | Dated reconstruction note added; "Proof and replay owners" line gains the Lean reconstruction (the pre-existing links are commit-pinned and still resolve) |
| `dag/derivations/owe_350_r7_presentation_paths/campaign.md` | Campaign record with one live link | `[Agda comparison](../../../fm/agda/ObserverIdentity.agda)` → `[Lean reconstruction](agda_lean_reconstruction_ledger.md)`; narrative prose untouched |
| `dag/derivations/owe_350_r7_presentation_paths/native_boundary.md` | Analysis record with one live link | `[Cubical specification](../../../fm/agda/ObserverIdentity.agda)` → `[Reconstructed specification](agda_lean_reconstruction_ledger.md)`; the analysis prose, which records sources read at a pinned commit, untouched |
| `dag/derivations/08_finite_to_continuum/cubical_agda_track.md` | Track record | Body kept as the record of the Agda track; dated reconstruction banner added at the top and its two live relative links repointed to this ledger (they would otherwise 404) |
| `dag/v2/nodes/4b/owe-350.json` | Live DAG node | Artifact paths only: the two `document_reference` entries → this ledger and `WitnessedUnivalencePrice.lean`; the two `agda_formalization` entries → `WitnessedUnivalencePrice.lean` and `ObserverIdentity.lean` (new), role renamed `lean_formalization`. `statement`, `statement_sha256`, subjects and taxonomy review unchanged — the statement's Agda sentence is now a historical claim about a retired check, recorded as such in §2/O8 |
| `CONTRIBUTING.md` | Live pointer | The Cubical Agda bullet replaced with the Lean reconstruction pointer |
| `code/rust/checks/checks_g03/validate.rs` | Live check | The v1 OWE-350 doc-ref remap now targets the reconstruction instead of the retired directory: `agda/README.md` → this ledger; `agda/ObserverIdentity.agda` → `fm/lean/Math/WitnessedDifference/WitnessedUnivalencePrice.lean`. Comment updated. The check's purpose (a retired location cannot supply the node; the current target must exist) is unchanged |
| `code/rust/checks/checks_g02/tests/test_lean_receipts.rs` | Live check | `retired_agda_document_cannot_supply_owe_350` updated to the same two targets: overriding the retired `agda/README.md` and marking the ledger missing must fail with `Node OWE-350 references missing doc_ref: dag/derivations/owe_350_r7_presentation_paths/agda_lean_reconstruction_ledger.md` |

## 4 · Historical records and incidental hits (left untouched, by call)

| Hit | Call |
|---|---|
| `dag/derivations/next3_2026-12-14/owe350/derivation.md` | Dated 2026-12-14 derivation record; its Agda receipts are explicitly labelled SUPPLIED and its path corrections were true at writing. Historical — left, mapping noted here |
| `fm/agda/README.md` §§2–3 (inside the deleted directory) | The "nothing landed" record and fixed-target comparison table were the record of the Agda-side attempt; the comparison content survives in §§1–2 of this ledger and in the DER documents. Deleted with the directory under the commission |
| `dag/documentation/dag_clean_audit.json` | Generated audit snapshot; regenerates from the nodes. Not a dependent |
| `dag/derivations/integration/grade5_directed_search/campaign_evidence/index.json`, `…/jobs.json` | Frozen campaign evidence index (records the Agda SHA as evidence about a past run). Historical |
| `atlas/ANA-670-MARK-TO-COMPUTATION/docs/_encyclopedia_intake/reader_E.md` | Intake digest quoting file inventories. Incidental mention, not a pointer |
| `dag/derivations/tfqm/derivations/evidence/omega_codex_migration.md` | Migration record mentioning `XorPresentation` as past evidence. Historical |
| `omega_engine_applications/omega_codex_apps/codex_search/atlas/domain/services/markdown_parser.py`, `…/codex_reader/ingest/tests/unit/test_domain_and_acl.py` | Application code/test fixtures containing the strings as data. Not dependents of the derivations |

## 5 · Verification

Assembled closure (Lean 4.35.0, `lean -R .`, `LEAN_PATH=.`), in order, all exit 0,
no warnings after the residue module's linter cleanup:

1. `Aleph.«1.2.0.0.24.FamilyClosureNaturality»` (owner of `DiffObs`/`Bij`/`PresIso`)
2. `WitnessedDifference.PresentationIdentity`
3. `WitnessedDifference.WitnessedIdentityGroupoid`
4. `WitnessedDifference.WitnessedUnivalencePrice`
5. `WitnessedDifference.ObserverIdentity` (**new**)

Axiom footprints for every theorem cited in §§1–2 were printed at this head and are
recorded in `agda_lean_reconstruction_axioms.txt`; every footprint is ⊆
{propext, Quot.sound} and none contains `sorryAx`.

Fences: the closure is *assembled* — the exact-tree `fm/lean` lake build was not run
(the FM copies of these modules are not globbed by the `fm/lean/Math` lakefile's
default target, and the root `lean4/` build is a separate receipt). The new module is
placed beside its sibling owners in `fm/lean/Math/WitnessedDifference/` and is not
registered in any lakefile or DAG lean inventory; registration is a separate step if
Jeremy wants it built by a target. The Rust edits were reviewed against the
validator's remap logic and the g02 test's assertion shape; `cargo test` for
checks_g02/checks_g03 was **not run** in this pass (the crates read the full
repository tree and DAG, which this pass did not materialize) — the edits are
confined to the remap targets, the comment, and the one test's two path strings and
expected message, and are labelled UNVERIFIED here rather than passed.

## 6 · Residuals

- **OWE-350 stays OWED.** The reconstruction changes which host carries the
  comparison, not the open R7 question. Node statement and hashes unchanged.
- **Remaining Agda in the estate** (out of scope, untouched):
  `omega_engine_applications/omega_codex_apps/codex_omega_one/TruncatedEdge.agda`
  is a separate Agda file outside `fm/agda`, referenced by that app's README and
  ANA-670 intake material. It is now the only `.agda` file in the repository.
- The cubical path objects themselves (`ua`-paths, `PathP`, transport computing
  along them) have no Lean reconstruction and never will in Lean core; §§1–2 record
  per-declaration exactly what Lean carries instead and which Lean theorems prove
  the `Eq`-level forms impossible. Anyone needing the path-level statements needs
  a univalent host — that is OWE-350's priced term, unchanged by this pass.
