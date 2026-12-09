# Genesis Results 01–08: Condensed Compendium

**AuthorityEffect:** `None.`  
**Scope:** Single-file condensation of folders `01_mark-and-reader` through `08_frozen-genesis` (`49` files, `495,280` bytes total) from `experiments/0_u0_u1_genesis_results/` prior to source-folder removal.  
**Revisions Referenced in Source Collection:** Guide `5f82485f643f6ed0be130d170f2d2ecac7887490`; Atlas DAG snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`; repository excerpts `4b4a7047869b1e378c9a4c0eeb54175c83df56a5`.

> All entries below carry `AuthorityEffect: None`. Where model runs (`astra.md`, `fugu.md`, `nemotron.md`) performed hand calculations or cited repository proofs without executing `lean` or `cargo` at response time, that non-execution scope is recorded explicitly. Existing code identifiers (`AdmitRuleAll`, etc.) appear verbatim; new prose follows `Terms`, `holds_on`, `supplies_terms`, and `Receipt`.

---

## 1. Consolidated Theme Across Stages 01–08

Across all eight stages, every question tests the boundary between **what a finite report or trace retains** and **what an interpreter, updater, or downstream executor needs in `Terms`**:

1. **01 (`OWE-05`)**: Two bytes `<>` (`3c 3e`) admit competing grammar parses and leave reciprocal witnessing (`Live` vs `Replay`) open (`Phi1 = 1/1`, `Gamma2 = 0/1`, `REFUSED_UNLICENSED_LIFT`).
2. **02 (`DER-08`, `TFQ-0385`)**: Fresh-target exhaustion (`R2L` halting in `0` rounds) differs from semantic separation (`PolicyTerminal` plus satisfied requirements), and `AdmitRuleAll` can collapse prior separations.
3. **03 (`DER-07`, `TFQ-0514`)**: A `2`-item minimum (`mu2 = (2, 1)`, unary form + instance) in a four-constructor response grammar does not by itself force `+1` fresh primitive glyph types when complete-word length framing is available.
4. **04 (`DER-11`, `TFQ-0519`)**: Retaining `nextId` + all per-question current keep IDs supports both reads (`retain_advance`) and updates on the old image; erasing keep IDs (`agreed` vs `reversed`) breaks withdrawal updates, and off-image `z` (`NON_DESCENT`) remains underdetermined.
5. **05 (`OWE-05`, `BypassContact`, `PartnerOrbitCoverage`)**: Local `(pressure, quiet bypass)` matches both Tom pulling and a motor loading the selected strand unless selective disconnection, a motor-only control, reversal, and whole-carrier single-orbit coverage (`warrants_license_iff`) hold.
6. **06 (`DER-11`, `DER-370`, `decision_memory`)**: On `16` archived histories, `13` return `Verified` while only `4` write `applied-test-record` (`36` pairs agree on label and disagree on write); execution requires exact matched `[ref(K0)]` bytes (`wrong_reference` fails with `WITHHELD`), live case grant, current endorsements (`liv` and `tom`), request budget checks (`[2, 2]` fails sum `<= 3`), and byte-exact `missing_ack` reconciliation.
7. **07 (`DER-11`, `TFQ-0519`, `b2312`)**: For the `16` leaves of seed `2312`, coordinate bit 2 is necessary and sufficient for the binary verdict `CLASSIFIED > 0` (`8` of `16` masks pass; `(0000, 0010)` defeats masks dropping bit 2), but does not distinguish pattern counts (`0010` has `4`, `0011` has `1`) or verify closed-cell enclosure (`h = R - r > 0`, `h^2 > d·d`) or Stage C branch inequalities.
8. **08 (`DER-9304`)**: From the frozen `H3V7N5QF` second-seed pin (`e38945d`), only witnessed theorems on concrete carriers (`one_rename_does_not_return`, `two_renames_return`, `carrying_converse`, `size_unchanged_under_swap`, `step_image_is_swapped_step`, `concrete_size_gap`, `split_mono_on_step`) are established; the only-if carrying-map direction, general merges, `Second/Cost.lean` (`11` helpers), `Second/Rename.lean` (`9` helpers), `H3SeedBaseSecond`, and current Rust receipts remain open.

---

## 2. Source File Manifest & Receipt Telemetry

### 2.1 Original 49-File Custody Manifest (495,280 bytes total)

| Folder | Relative Path | Bytes | SHA-256 (Disk at Consolidation) |
|---|---|---:|---|
| `01_mark-and-reader` | `01_mark-and-reader/owe05_woland_run.md` | 16138 | `e1d3e29d3c823496d8ac30edb8b3b378b420ddaf7959201b16523387538e78d6` |
| `01_mark-and-reader` | `01_mark-and-reader/owe05_woland_run.py` | 31155 | `93121f52139e67aba467d2116d1fd0434f2144611ee5cfd01beac4631e7240f8` |
| `02_finite-completion` | `02_finite-completion/astra.md` | 9039 | `079d6d3f6f53e551630784d3ff1c808d2f31f7ae05acbd22f291dea00df8ce00` |
| `02_finite-completion` | `02_finite-completion/fugu.md` | 15573 | `c0d6f0e9970d6723a9cf633a62839ac54b8497b679e4e56a758d608a1983b5e8` |
| `02_finite-completion` | `02_finite-completion/nemotron.md` | 8414 | `ca3b9439a258c8bb246f846536827bb9b2d5f4f05c479a8934743e02e8d32add` |
| `02_finite-completion` | `02_finite-completion/prompt.md` | 27199 | `d67415031fc4398c5c88feab33e407ae16393531f86f1ddc990a6774db084640` |
| `02_finite-completion` | `02_finite-completion/receipts/astra-01.json` | 1156 | `6e32881a6bea00136b4db187247ac3cfd2e1ed8c05b0064b2aca58c3152ef5f8` |
| `02_finite-completion` | `02_finite-completion/receipts/fugu-01.json` | 1113 | `bebe067616f983247cb849c013eb3d6dbdaf3fcd25d9e0f5c17f100ab4b243cb` |
| `02_finite-completion` | `02_finite-completion/receipts/nemotron-01.json` | 1116 | `75d047e7bcf6eddbf6c9d6002e6d88eefb51010d8c4a3001a45f9c6d0ec98b1e` |
| `03_glyph-growth` | `03_glyph-growth/astra.md` | 8584 | `758598e7f04795ae6ac4442cf2b7ac2b74d299e45658e6d32f779395991ad9b0` |
| `03_glyph-growth` | `03_glyph-growth/fugu.md` | 10878 | `81c7622397d5f3bd07469e9b438bbf78af0a793eae4d4be3c259e52750a7cc10` |
| `03_glyph-growth` | `03_glyph-growth/nemotron.md` | 10400 | `3cb48c53157535653a70aaaf4dda7152576b9c63e1637c5b2ea3c01297f841d7` |
| `03_glyph-growth` | `03_glyph-growth/prompt.md` | 26736 | `b2d0a994fccb0e763a8684f2b688dd3cfba3e0462e0c41993cb595c6b81c8cc8` |
| `03_glyph-growth` | `03_glyph-growth/receipts/astra-01.json` | 1151 | `fb439b23e1a231ef0ddd66ea8c4bd4968ae8a6c7dfa6635f6f5db08690988735` |
| `03_glyph-growth` | `03_glyph-growth/receipts/fugu-01.json` | 1107 | `57d2adea31ce8ca9d3d64e08acb76ad48a4f7f8c2630e188cb30abb298dc5573` |
| `03_glyph-growth` | `03_glyph-growth/receipts/nemotron-01.json` | 1112 | `d38ffb7b1f92a8f88d9c6827fd7d2e2dfc310a935e72d7a9847fcef1f15642fb` |
| `04_read-and-update` | `04_read-and-update/astra.md` | 7414 | `31750c7972e462fd1bce320f0ddc854dd25d09bff07b7894346b38fb21f84657` |
| `04_read-and-update` | `04_read-and-update/fugu.md` | 10578 | `7cc59e2060aaa0217d5ac3dc596dfcd730c0127b95dd2524ce27ab04faeb3b93` |
| `04_read-and-update` | `04_read-and-update/nemotron.md` | 9012 | `1acf5225a5010e8d7ee0d32a4650db496ae7fab7deda4f1a7b3236f8ee9eef4a` |
| `04_read-and-update` | `04_read-and-update/prompt.md` | 28510 | `11bf4eb99155fb29f365241a829e70f25d14772a521e1e70449485ba5aa0c375` |
| `04_read-and-update` | `04_read-and-update/receipts/astra-01.json` | 1154 | `80eab7d3f4ca3888f937bd9b519aff43f1d4353b12f41ab6fd7db0c27994ea64` |
| `04_read-and-update` | `04_read-and-update/receipts/fugu-01.json` | 1111 | `31c2c00718932cc787028d1dcb3a5b2f5aee7b8c2b4d497a0ba6e1b94991cf52` |
| `04_read-and-update` | `04_read-and-update/receipts/nemotron-01.json` | 1114 | `6ab0799151b3ff49ca0c0bb309dbf4d9755d0a5005b9c22ee0598fb85fa843e2` |
| `05_who-answered` | `05_who-answered/astra.md` | 10179 | `02e6e9d05a42f33b3fec52cfce6953f6473a40625ae862d9a008e21a5ddf02b6` |
| `05_who-answered` | `05_who-answered/fugu.md` | 13655 | `2bbced99c341b93e875a45cc024f3143d5dda5179af240605a68fa0f254a1f58` |
| `05_who-answered` | `05_who-answered/nemotron.md` | 9320 | `2d49b9b800a52b61d2b1381be8bb26cd35ccd421a87ff63812db85ca800641c4` |
| `05_who-answered` | `05_who-answered/prompt.md` | 33795 | `f30e61b12e20e0d49fce11888d729f97366878b24c22a9171178462d4a5620f4` |
| `05_who-answered` | `05_who-answered/receipts/astra-01.json` | 1152 | `e774d122a7c9522c2e7c3232ede165f0161200388cd9209544dee6edbc860f49` |
| `05_who-answered` | `05_who-answered/receipts/fugu-01.json` | 1109 | `0381f20234b0fb4d4b279aefc135855ec1898ccd38cc380ccab05e8ac781b735` |
| `05_who-answered` | `05_who-answered/receipts/nemotron-01.json` | 1111 | `3c15179a32255fcde99c43645a1b071dde143ba82a570fab8c7097df69a284e3` |
| `06_woland-receipt` | `06_woland-receipt/astra.md` | 12881 | `c877c97b45dd07fcf66340cb34c2cf92f8a5f18787564a829cc473c84f3c4d26` |
| `06_woland-receipt` | `06_woland-receipt/fugu.md` | 19864 | `96bac3df85cba121d96f842b921a213978204ffe55558137b84081fd6465b966` |
| `06_woland-receipt` | `06_woland-receipt/nemotron.md` | 8539 | `56eabe05a2abe15f3771a9b94ed7cd740c1d43bde807117333428d32b0ad5f7a` |
| `06_woland-receipt` | `06_woland-receipt/prompt.md` | 40277 | `086374555dd0a848640e7196f0afa691fa403286504559153b45e5b160c5ee3d` |
| `06_woland-receipt` | `06_woland-receipt/receipts/astra-01.json` | 1157 | `9454df0fadefecf65606f0eec9300e4965e707237147c9dffff6a9c31567e6fb` |
| `06_woland-receipt` | `06_woland-receipt/receipts/fugu-01.json` | 1112 | `c1b768a463203d7f6da89ab8a5c9d8a5afe996e0ddc587f49eda714dbbfa2dc8` |
| `06_woland-receipt` | `06_woland-receipt/receipts/nemotron-01.json` | 1114 | `25b8e9902f04cb2a534883ea8adda2b3ee84b28391ca7439414682fc5a99be1c` |
| `07_mub-leaf` | `07_mub-leaf/astra.md` | 8626 | `2408dfc82bb05c2c9a1f1a7cca3fffdab0320a5e065491c543253c04047abd73` |
| `07_mub-leaf` | `07_mub-leaf/nemotron.md` | 8373 | `157d1166a0566693474ad7b9dbcc2690398ab07e0757d803e13eb6116221a2f3` |
| `07_mub-leaf` | `07_mub-leaf/prompt.md` | 51879 | `19dfcbeef819bbb670cde97e6484647d572088055dad0242b68503e7539cdcf4` |
| `07_mub-leaf` | `07_mub-leaf/receipts/astra-01.json` | 1150 | `ffa908ef13db83fd39d56da490fae59940a8ba9681359f565087759e216012ec` |
| `07_mub-leaf` | `07_mub-leaf/receipts/fugu-01.json` | 725 | `2d558772d4a91acdf3fef54530404369c149360963bd42ae349c6d2034e85aed` |
| `07_mub-leaf` | `07_mub-leaf/receipts/nemotron-01.json` | 1108 | `698757ea788c533c887d2377f7beb7409e7441ea8e95cf3255bb68bf32eaab89` |
| `08_frozen-genesis` | `08_frozen-genesis/astra.md` | 4449 | `feafc64c37a6cece9a106c508e13a847db6ec288f93884db11dfe60d38f9759b` |
| `08_frozen-genesis` | `08_frozen-genesis/nemotron.md` | 7525 | `1f181f6938f341ecf218aa68a94133dbb2feeb04a78c6d4e36588b2fb8f27c97` |
| `08_frozen-genesis` | `08_frozen-genesis/prompt.md` | 23419 | `345e1b0cc3bd4135b7e047eb5c03284942e82c06ce94c36c3e2512e90d33dd38` |
| `08_frozen-genesis` | `08_frozen-genesis/receipts/astra-01.json` | 1153 | `460fe490fcaee035a97e267503adaa2fe806ed7f058406941308cbb7e7244ca1` |
| `08_frozen-genesis` | `08_frozen-genesis/receipts/fugu-01.json` | 731 | `eb7836172df692df64aa5dc02b8eefffdbd978895b135122189f3a02ee124ccd` |
| `08_frozen-genesis` | `08_frozen-genesis/receipts/nemotron-01.json` | 1113 | `a7595ab34a14a85bcd61e6c69f099d5f9ed16fbc84a3290150d198ea9747ca7c` |

Note on `07_mub-leaf`: the disk SHA-256 digests of `prompt.md` (`19dfcbeef819...`, `51,879` bytes) and `astra.md` (`2408dfc82bb0...`, `8,626` bytes) differ from the JSON receipt digests (`prompt_sha256: e20bad7e43cc...`, `answer_sha256: 156d3a111491...`, `answer_bytes: 8599`), consistent with LF/CRLF normalization across `205` prompt lines and `27` Astra lines.

### 2.2 Provider Dispatch Receipts (Stages 02–08, 21 JSON files)

| Stage | Agent | State | Requested / Returned Model | Mode / Effort | Tokens (in / out / total) | Receipt Prompt / Answer SHA-256 (12) | Started -> Finished UTC | Response ID / Error |
|---|---|---|---|---|---:|---|---|---|
| `02_finite-completion` | `astra-01` | `completed` | `gpt-6.2-astra` / `gpt-6.2-astra` | `background` / `max` | 7107 / 22494 / 29601 | `d67415031fc4` / `079d6d3f6f53` | `2026-12-04T22:28:10 -> 22:37:28` | `resp_0ddfa7a1ede35095006b133e7bdd0887d2821168419c96f262` |
| `02_finite-completion` | `fugu-01` | `completed` | `fugu-ultra-v2.0` / `fugu-ultra-v2.0` | `stream` / `xhigh` | 7506 / 11794 / 19300 | `d67415031fc4` / `c0d6f0e9970d` | `2026-12-04T22:28:11 -> 22:38:32` | `resp-f81958d9c4eb` |
| `02_finite-completion` | `nemotron-01` | `completed` | `nvidia/nemotron-3-ultra-550b-a55b` | `chat_stream` / `None` | `-` / `-` / 11422 | `d67415031fc4` / `ca3b9439a258` | `2026-12-04T22:56:21 -> 22:57:21` | `chatcmpl-447bc56d-efb5-47c7-8542-dcb24dbe1518` |
| `03_glyph-growth` | `astra-01` | `completed` | `gpt-6.2-astra` / `gpt-6.2-astra` | `background` / `max` | 7070 / 23150 / 30220 | `b2d0a994fccb` / `758598e7f047` | `2026-12-04T22:28:10 -> 22:38:20` | `resp_030aa6310be32aee006b133e7be0d487d294edc7eaa7bb1c08` |
| `03_glyph-growth` | `fugu-01` | `completed` | `fugu-ultra-v2.0` / `fugu-ultra-v2.0` | `stream` / `xhigh` | 7338 / 8547 / 15885 | `b2d0a994fccb` / `81c7622397d5` | `2026-12-04T22:28:11 -> 22:38:36` | `resp-44189d6b449b` |
| `03_glyph-growth` | `nemotron-01` | `completed` | `nvidia/nemotron-3-ultra-550b-a55b` | `chat_stream` / `None` | `-` / `-` / 16088 | `b2d0a994fccb` / `3cb48c531575` | `2026-12-04T22:56:21 -> 22:58:11` | `chatcmpl-0b254b19-1012-4029-9f0a-989686b275c0` |
| `04_read-and-update` | `astra-01` | `completed` | `gpt-6.2-astra` / `gpt-6.2-astra` | `background` / `max` | 7733 / 22637 / 30370 | `11bf4eb99155` / `31750c7972e4` | `2026-12-04T22:28:10 -> 22:37:18` | `resp_0b688fef2e3dddd9006b133e7bcf9487d284ffbc92f7c9b635` |
| `04_read-and-update` | `fugu-01` | `completed` | `fugu-ultra-v2.0` / `fugu-ultra-v2.0` | `stream` / `xhigh` | 7903 / 11666 / 19569 | `11bf4eb99155` / `7cc59e2060aa` | `2026-12-04T22:28:11 -> 22:36:24` | `resp-040a6bf1819f` |
| `04_read-and-update` | `nemotron-01` | `completed` | `nvidia/nemotron-3-ultra-550b-a55b` | `chat_stream` / `None` | `-` / `-` / 12422 | `11bf4eb99155` / `1acf5225a501` | `2026-12-04T22:57:13 -> 22:58:19` | `chatcmpl-7f62dd14-f954-4551-be6d-81bc03f559bc` |
| `05_who-answered` | `astra-01` | `completed` | `gpt-6.2-astra` / `gpt-6.2-astra` | `background` / `max` | 8428 / 23147 / 31575 | `f30e61b12e20` / `02e6e9d05a42` | `2026-12-04T22:37:18 -> 22:47:25` | `resp_0a7b54161cc4fd8d006b13409ebcc487d2a187610e19dbc7ae` |
| `05_who-answered` | `fugu-01` | `completed` | `fugu-ultra-v2.0` / `fugu-ultra-v2.0` | `stream` / `xhigh` | 8715 / 17546 / 26261 | `f30e61b12e20` / `2bbced99c341` | `2026-12-04T22:34:12 -> 22:41:51` | `resp-abd9c5ab13c0` |
| `05_who-answered` | `nemotron-01` | `completed` | `nvidia/nemotron-3-ultra-550b-a55b` | `chat_stream` / `None` | `-` / `-` / 13540 | `f30e61b12e20` / `2d49b9b800a5` | `2026-12-04T22:57:21 -> 22:58:07` | `chatcmpl-206fffad-95a3-4576-8dd6-2c7fcaff2054` |
| `06_woland-receipt` | `astra-01` | `completed` | `gpt-6.2-astra` / `gpt-6.2-astra` | `background` / `max` | 10660 / 25513 / 36173 | `086374555dd0` / `c877c97b45dd` | `2026-12-04T22:37:28 -> 22:49:14` | `resp_016a34454cc3bac2006b1340a9295487d292b6b75c7040bdfc` |
| `06_woland-receipt` | `fugu-01` | `completed` | `fugu-ultra-v2.0` / `fugu-ultra-v2.0` | `stream` / `xhigh` | 10974 / 19131 / 30105 | `086374555dd0` / `96bac3df85cb` | `2026-12-04T22:36:24 -> 22:50:23` | `resp-e1dfddf6e94b` |
| `06_woland-receipt` | `nemotron-01` | `completed` | `nvidia/nemotron-3-ultra-550b-a55b` | `chat_stream` / `None` | `-` / `-` / 18324 | `086374555dd0` / `56eabe05a2ab` | `2026-12-04T22:58:07 -> 22:59:39` | `chatcmpl-96161dd8-e96d-44f8-b9c7-9f1428008b2d` |
| `07_mub-leaf` | `astra-01` | `completed` | `gpt-6.2-astra` / `gpt-6.2-astra` | `background` / `max` | 14543 / 24638 / 39181 | `e20bad7e43cc` / `156d3a111491` | `2026-12-04T22:37:28 -> 22:47:05` | `resp_03afe45d6da3f748006b1340a92a9c87d2909fddad89d1a1b3` |
| `07_mub-leaf` | `fugu-01` | `limited` | `fugu-ultra-v2.0` / `None` | `stream` / `xhigh` | `-` | `e20bad7e43cc` / `-` | `2026-12-04T22:38:32 -> 22:38:33` | `HTTP 429`: weekly limit exhausted until `2026-12-07T00:00:00Z` |
| `07_mub-leaf` | `nemotron-01` | `completed` | `nvidia/nemotron-3-ultra-550b-a55b` | `chat_stream` / `None` | `-` / `-` / 21539 | `e20bad7e43cc` / `157d1166a056` | `2026-12-04T22:58:11 -> 22:59:17` | `chatcmpl-892ac99f-23b6-468d-be28-82d1875f2648` |
| `08_frozen-genesis` | `astra-01` | `completed` | `gpt-6.2-astra` / `gpt-6.2-astra` | `background` / `max` | 6445 / 29021 / 35466 | `345e1b0cc3bd` / `feafc64c37a6` | `2026-12-04T22:38:20 -> 22:49:24` | `resp_03585f253047582e006b1340dc2c6887d289a9b8e17f44a717` |
| `08_frozen-genesis` | `fugu-01` | `limited` | `fugu-ultra-v2.0` / `None` | `stream` / `xhigh` | `-` | `345e1b0cc3bd` / `-` | `2026-12-04T22:38:33 -> 22:38:33` | `HTTP 429`: weekly limit exhausted until `2026-12-07T00:00:00Z` |
| `08_frozen-genesis` | `nemotron-01` | `completed` | `nvidia/nemotron-3-ultra-550b-a55b` | `chat_stream` / `None` | `-` / `-` / 10542 | `345e1b0cc3bd` / `1f181f6938f3` | `2026-12-04T22:58:19 -> 22:58:59` | `chatcmpl-333ba4d2-e0ed-4ab9-84ef-ed2e9078fe9f` |

---

## 3. Stage-by-Stage Condensed Findings

### 01_mark-and-reader (`owe05_woland_run.md`, `owe05_woland_run.py`)

- **Problem ID & Terms:** `OWE-05-mark-and-reader`; snapshot `a97fc6d1c2b2a60dfb54cbfe5d4346925c2068d4`; open term `pg_r_gap_diamond_to_root_terms`; schema `woland.ddc_solver_run.v1`; `authority_effect: None`; `evidence_provenance: ModelProposedUnchecked`.
- **Question:** What the inscription `<>` gives three readers, when places may be exchanged, and what would support `"I witness you, and you witness me"`.
- **Recomputed Finite Mechanics (`owe05_woland_run.py`):**
  - `mark_bytes()`: ASCII `"<>"` = bytes `0x3c 0x3e` (`len = 2`).
  - `enumerate_bool_relations()`: among all `16` two-place Boolean relations `(rFF, rFT, rTF, rTT)`, enforcing irreflexivity (`rFF = 0`, `rTT = 0`) and off-diagonal inhabitedness (`rFT = 1` or `rTF = 1`) leaves exactly `D2 = (0,1,0,0)`, `D2rev = (0,0,1,0)`, and `S2Bool = (0,1,1,0)`.
  - `singleton_is_jointly_irreflexive_and_inhabited()`: `False` (a singleton carrier cannot be both irreflexive and inhabited).
  - `decoder_distance()` / WIR pair: `(live, replay)` share report `3c 3e` with unequal demand codes `(1, 0)`. Constant decoders `h = 0/1`, `h = 1/1`, and rational midpoint `1/2` each leave `Phi1 = 1/1`; dual `y = (1/1, -1/1)` satisfies `|y_i| <= 1`, `d0* y = 0/1`, `y·omega = 1/1`; empty `C2` gives `Gamma2 = 0/1` (`ClosedResidual`).
  - **Nine-bit uplift gate (`nine_uplift()`):** candidate `add-occurrence-row` passes `exhaustion_trace`, `refusal_or_failure_witness`, `preservation`, `authority_preservation` (`4` bits) and fails `generator_traceability`, `conservativity`, `obstruction_resolution`, `minimality`, `replayability` (`5` bits). `Lambda` is withheld; run halts with DDC word **`C I R I M`**, `terminal_status: Refused`, `refusal_reason: REFUSED_UNLICENSED_LIFT`.
  - **DDC Step Hashes (`EP_000000`):** `seq 1 (C)`: `a272ebb94e763ece6b3d68f8304c18f17c1bfc1e05923e32c889a98dd6e5ff4f`; `seq 2 (I)`: `5647f3006134df60f5a806293712254d66b9cdf6798e60bbbb977f249cfb8b71`; `seq 3 (R)`: `8657d862ec93a4d471b9b66810eaba6e9bf1bbeee8e2a882ae9395c646bdc06d`; `seq 4 (I)`: `e692822f3706c52706ced7c83e78c0923e19dde7a48eecd7adaf50dfcdedc052`; `seq 5 (M)`: `00bebd9a249840ec8382bde233e9791d518c080c4d36609accf067da3018187f`.
  - **Prior Model Digest Bindings (`owe05_woland_run.py` constants):** `PROMPT_SHA256 = ef28194e7059420d08fe74fcc7a707dddcb03b09aad78c9c3ffcc3e5a31b4b95`, `ASTRA_SHA256 = fa9bb60152d85b15e30f0ec5052f2f8bf4f92251f29e7fffc10f3a7776aecfff`, `FUGU_SHA256 = 382d1176c07a4711c1bfbad9d2fa2da4a33eed4d5d139dbb8b104f37213ba556`, `NEMOTRON_SHA256 = c37c856039e322f484a9a6c7cb452eb6de1162b8e9ec47033a00a492bb916c54`.
- **Reconciled Model Readings (`astra`, `fugu`, `nemotron`):**
  - Fused row: `Parse, no grammar` = open; `Parse, S(n) ground` = accepts one opaque token (inhabited cut not supplied); `MSS-N raw_glyphs` = accepts, `MSS-N word` = rejects (question's expected outcomes, not executed); `Two-place comparison` = open; `Occurrence` = open.
  - **Model Divergence:** Nemotron called the `S(n)` token the ground primitive-cut marker with `Delta_support = 2`, cited `check_mssn.py`, and said places exchange via XOR symmetry; Astra and Fugu left the two-place comparison and cut open, and the fused row retained the stricter open classification. All three quoted/preserved `warrant_to_quantum.md` lines 11–12 negative witnesses (`Receipt supplies no exterior object or authority.`).

---

### 02_finite-completion (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, `receipts/*`)

- **Packet & Sources:** `DER-08` (`dag/derivation_dag.json:11236`, `2653` packet tokens, `holds_on: [S0_lean_core_host, M2_indexed_context_family, M3_step_history_dynamics]`, `OWE-01 -> DER-08`, `OWE-04 -> DER-08`, `DER-06 -> DER-08`, `DER-24 -> DER-08`), `DER-16419` (`:145062`), `atlas/archive/000_genesis/paper/paper.md:61-86`, `Derivation/Basic.lean:197-217` (`R2L`), `Paper.lean:148-182` (`PolicyTerminal`, `policy_terminal_separates`), `dag/derivations/02_genesis/tfq_0385_rule_can_erase_separation.md:1-44`. Warning: `DER-08` has no registered native Rust check; `DER-16419`'s Rust check has `rust_current_receipt: false`.
- **Question:** In Reading L (`R2L = <2, [], [], [], [(0,1)]>`), when does `"the search stopped"` establish semantic completion vs budget exhaustion or fresh-target exhaustion?
- **Consensus Verdict & Worked Cases:** Stopping a fresh-target search does **not** certify separation of all canonical pairs `i < j < r.data`.
  - *Immediate `R2L` counterexample (round 0):* Reader A finds zero *fresh* collapsed pairs because `(0,1)` is already in `reqs`, so fresh-target search stops in 0 steps even while Reader B reports `(0,1)` collapsed.
  - *Rule-erasure counterexample (`TFQ-0385`):* Raw `AdmitRuleAll 0` appends a rule making `f(1)` derivable, collapsing two distinct profiles `{C}` and `{}` down to one `{C}` (`UniformRuleErasesSeparation.lean`).
  - *Positive repair & terminal theorem (`policy_terminal_separates`):* Adding `NewForm(1)` then `NewInst(0,[0])` on `R2L` separates `(0,1)` (costs 2 items, adds 0 fresh pairs). General termination requires (1) `r.wf`, (2) `forall q in r.reqs, separable r q.1 q.2`, (3) `PolicyTerminal(r)` (no `validResponse` exists for any remaining unresolved pair), and (4) requirement-preserving acceptance (not budget-stopped).
  - *Round-bound split:* Pair-count bound (`closedRun_round_bound`, `DER-16419`) gives `2(|Q_0| + m) <= n(n - 1)` without strict class growth; `quotient_refinement_bound` (`DER-08`) gives `m <= n - 1` only assuming `c_{t+1} >= c_t + 1` per step — broken by `rt09_unrequested_pair_recollapse_witness` (`3` elements, `f(0)` then append `f(2)` gives class counts `2 -> 2` by re-collapsing `(0,2)`). Transfer control: arity-2 census (`6` successes in `3` classes, `paper.md:66-68`) breaks at arity 3 (`newForm 3` + `newInst h(0,0,0)` in 2 items).
- **Model Notes:** All three models agreed on `R2L`, `PolicyTerminal`, `TFQ-0385`, `RT-09`, and the arity-3 census break. Fugu explicitly flagged missing `DER-24` proof body in the packet; Nemotron named `code/tests/test_eschaton.py` and the open need for a formalized requirement-preserving acceptance interface (`validResponse`).

---

### 03_glyph-growth (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, `receipts/*`)

- **Packet & Sources:** `DER-07` (`dag/derivation_dag.json:11191`, `1576` packet tokens, `holds_on: [S0_lean_core_host, S5_additive_cost_target]`, `OWE-01 -> DER-06 -> DER-07`, `OWE-03 -> DER-07`), `tfq_0514_sn3_cost_two_unary_mark.md:1-48` (`SOURCE_RECORD`), `sn_mssn_witness_tower.md:13-46`, `education/002_sn/reading_guide.md:1-47`. Warning: `DER-07` has `rust_checks: []` (`no native Rust check registered`), and `tfq_0514` only supplied theorem locators (`Minimality.lean::cost1_insufficient_general`, `mu2_unique`, `MinimalityF.lean::mu2_unique_F`, `minima.rs::min_responses`).
- **Question:** From `{a}` requiring 3 distinguishable reports, compare (1) 1-glyph vs (2) complete-word length reader controls, then produce two ledgers (admitted response items vs fresh glyph types) for `S(2) -> S(3)` (`<a>` vs `<ab>`) and state what remains to justify a positive glyph increment.
- **Consensus & Divergences:**
  - *Control 1 (one glyph):* Minimum is **2 fresh glyph types** (`{a, b, c}` gives 3 distinguishable 1-glyph reports; `k <= 1` allows `<= 2`).
  - *Control 2 (complete words + length reader):* Minimum is **0 fresh glyph types** (`a`, `aa`, `aaa` distinguished by lengths `1, 2, 3`; fails if word boundaries are erased because `(a, aa)` and `(aa, a)` both concatenate to `aaa`; accepted by MSS `word` start, rejected by `S(n)` `sn_presentation`).
  - *Ledger A (admitted items in response grammar):* `NewForm(1)` + `NewInst(0, [0])` separates `(0, 1)` at `mu1 = 2`, `mu2 = (2, 1)` uniquely up to isomorphism (both Readings `L` and `F`; closest `mu2`-equal miss in `F` is marking third datum `r`, failing separation of `0, 1`; binary links tie on `mu1 = 2` with `mu2 = (2, 2)`). `RT-01` countermodel: if `phi(1) = 0` and length is unfixed, `[newForm 1, newForm 1, newInst 0 [0]]` separates `R2L4` at `phiSum4 = 0`.
  - **Ledger B Divergence:** Astra and Fugu constructed an explicit pre-agreed complete-word unary transport (`aaaa`/`aaaaa` or `sendWord(a)`/`sendWord(aa)`) needing **0 fresh glyph types** (at the cost of decoder + frame setup); Nemotron assigned **+1 fresh glyph type** (`U`) in its Ledger B, then documented in its own closing fence why `+1` is not forced without ruling out all zero-fresh encodings and admitting an explicit item-to-glyph spelling convention.

---

### 04_read-and-update (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, `receipts/*`)

- **Packet & Sources:** `DER-11` (`dag/derivation_dag.json:11374`, `der_11_oq_06_rt_05_rt_10_choice_free_report_factorization.md:37-48`, `2154` packet tokens, `OWE-01 -> DER-05 -> DER-11`), `tfq_0519_sn_protected_answer_transport.md:1-50` (`ProtectedAnswerTransport.lean` at `be848a5c`), `fm/lean/U0/DecisionMemory.lean:1-123`, `education/003_mssn/reading_guide.md:28-36`, `11_which_keep_is_zero.md`.
- **Question:** With `r(u(x)) = x` and `r(z) = NON_DESCENT`, can a receiving system read and update Liv's filing card (`joint 7 .privateReview`) across translation, and what happens when keep IDs are erased vs retained and at `z`?
- **Consensus Verdict & Worked Traces:**
  - *Passing image read + update:* Retaining `(nextId, c(L), c(T))` gives `u(2, 0, 1) -> withdraw 0 -> (3, none, 1)` (`false`) on `[liv.keep@0, tom.keep@1]`, and `(2, 1, 0) -> withdraw 0 rejected -> (2, 1, 0)` (`true`) on `[tom.keep@0, liv.keep@1]`. Commuting square `F' o u = F` and `T'_e o u = u o T_e` holds by `retain_advance` and `accepts_iff_allowed`.
  - *Erased keep IDs breaking case:* Reporting only `(nextId=2, L_stands=true, T_stands=true)` agrees on the current question `bothStand` (`true` on both) while requiring opposite next states `(3, false, true)` vs `(2, true, true)` upon `.withdraw 0` (`stance_bits_lose_citation`).
  - *Off-image `z` (`r(z) = NON_DESCENT`):* Astra and Fugu treat `NON_DESCENT` as non-recovery of any old card; a total Boolean default `F'_d` can supply a declared default bit `d`, which neither discovers an old answer nor defines a required `update'` at `z` (`|Q|^(|B|-|A|)` off-image counterparts, `snCarrier_transition_counterexample`). Unresolved items: `DER-11` Rust execution receipt (`false`), `S6Descent` Python code outside checkout.

---

### 05_who-answered (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, `receipts/*`)

- **Packet & Sources:** `OWE-05` (`warrant_to_quantum.md:3-13`, `1957` packet tokens, `holds_on: [pg_r_gap_diamond_to_root_terms]`, `OPEN_PROOF_OBLIGATION`), `fm/lean/U1/README.md`, `bypass_contact_verification.json:1-90` (`8` queries, `2,017,200` total rows, `13,128` wiring-valid, `16` accepts), `partner_orbit_coverage.md:1-19` (`two_cycles_have_no_occurrence`, `warrants_license_iff`), `06_whose_stroke_reached_me.md:5-32`.
- **Question:** Distinguish (1) partner answered *this* choice, (2) motor loaded the selected strand, and (3) partner answered the previous choice, and separate the U1 quiet-bypass regime from whole-carrier coverage.
- **Consensus Verdict & Controls:**
  - *Reversal (`A -> B` switched trial) vs Selective Disconnection + Motor-Only Control:* Switching `A -> B` detects a one-tab-late partner response (pressure fails on `B`), whereas cutting the partner's hand path detects motor-alone loading *only if* a direct motor-only test confirms the strand can still be loaded (distinguishing disconnected motor-path failure from genuine live partner force — though if a live partner *and* saturating motor both load the strand, before-merge force evidence is still needed).
  - *U1 Positive vs Counterexample:* Inside U1's fixed wiring terms, a quiet bypass + switched match + selected-strand attribution warrants `Answered`, broken cleanly by `BypassContact` counterexample 2 ("a responsive motor on the selected strand leaves the real bypass quiet").
  - *Whole-carrier orbit countermodel (`partner_orbit_coverage.md`):* Four occupants `(i, b) in {0,1}^2` with `p(i,b) = (i, 1 - b)`, `report(i,b) = b`, anchor `(0, 0)` reproduces every `[false, true]` parity walk of `{Liv, Tom}` while leaving component `1` (`Nia`, `Omar`) unreachable. Full carrier inference requires `forall x in C, exists n, p^n(a) = x`. Open term: `pg_r_gap_diamond_to_root_terms`. Repro commands (not run): `python fm/lean/U1/replay.py`, `lake -d fm/lean build CosmosCheckpoint`.

---

### 06_woland-receipt (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`, `receipts/*`)

- **Packet & Sources:** `DER-11` (`:11374`) and `DER-370` (`:46843`, `WolandNewestRecheck.lean`: `select_newest_iff`, `replay_unchanged_by_future_continuation`, newest eligible check/blocked + recheck pair wins so a newer blocked pair displaces an older success), `decision_memory/receipt.json` (`15` histories), `reference_review.json` (`1` history `wrong_reference`), `replay.py:173-342`, `DecisionMemory.lean:22-89`. Warnings: both `DER-11` and `DER-370` have `rust_current_receipt: false`; `LggrVIII.lean` and `matching_warrant_to_mandate.md` were not included in the supplied excerpts.
- **Question:** Reproduce the archived file-existence counts and trace three handoffs, `wrong_reference`, Liv's question with/without a revision grant, `[2,2]` vs `3` budget, and `missing_ack`.
- **Reproduced Counts & Handoffs:**
  - `13` of `16` histories return `Verified`; only `4` (`current`, `liv_reendorses`, `concern_only`, `missing_ack`) produce `applied-test-record` while `9` (`liv_withdraws`, `both_withdraw`, `both_then_liv`, `grant_revoked`, `wrong_target`, `shared_allowance`, `bad_evidence`, `wrong_reference`, `question_revision`) do not (`4 * 9 = 36` label-equal, effect-opposite pairs). The other `3` (`candidate_changes`, `source_changes`, `policy_changes`) return `InvalidateAndRecheck`.
  - *Three Handoffs:* (1) `Verified` alone -> `WITHHELD` (no refs/grant); (2) `Verified` + `[ref(K0)]` -> auditable finding check, `WITHHELD` before opening file if grant missing (`grant_revoked`); (3) `[ref(K0)]` matching `E(K0)` (`finding-{sha256(E(K0))}.json`) + live grant for `K0` + current `liv` & `tom` keeps (`b'{"statement":"keep"}'`) + `target == TARGET` + valid non-negative integer request budget `sum <= 3` -> exclusive create `"xb"` writes `B(K0, [2])` -> `APPLIED`.
  - *Earliest Divergence (`current` vs `wrong_reference`):* Both return `Verified` (`PRESERVE_WITH_FRESH_BINDING`); `wrong_reference` prepares `evidence_ref="source"`, so `route` returns `["source"]` instead of `[ref(K0)]` and `apply_test` halts with `WITHHELD` without opening the finding file. (`bad_evidence` has right ref name, wrong bytes `b"{}"`.)
  - *Liv's Question (`concern_only` vs `question_revision`):* Identical JSON (`{"speaker": "liv", "fields": ["candidate_sha256", "repair_test"], "question": "..."}`) read by driver; differs solely on `(original, question) in revision_grants`. Without grant -> `concern_only` keeps original question -> `APPLIED`; with grant -> `question_revision` sets `EXPLICIT_REVISION_REQUIRED` -> `REVISION_REQUIRED` (no write; `revised` re-checks fields without executing).
  - *Budget & Acknowledgment:* `[2, 2]` sum `4 > 3` (`shared_allowance`) -> `WITHHELD`, no partial write. `missing_ack` creates `applied-test-record` (`"xb"`); reconciliation against `B(K0,[2])` gives `RECONCILED`, against `B(K0,[1])` gives `UNRESOLVED`.

---

### 07_mub-leaf (`prompt.md`, `astra.md`, `nemotron.md`, `receipts/*`)

- **Packet & Sources:** `DER-11` (`:11374`), `TFQ-0519` (`:1-40`), `sn_mssn_witness_tower.md:45-59`, `atlas/archive/000_genesis/code/tests/test_witness_tower.py:1-156` (`test_seed_2312_coordinate_projections`), `experiments/product_paper_ripper/mub6_classification/evidence/b2312/tree.json`, `leaves.tar` (`SHA-256 ad8ec568ed2b72dc2fd96878b770d9685d6dba8948902fc0c27a2a5697fec48a`), `b2312-replay.json`. Note: `fugu-01` failed with HTTP `429` (`state: "limited"`).
- **Question:** For seed `2312`'s `16` leaves (`a = b1 b2 b3 b4`), determine which coordinate projections recover the binary verdict `V(a) = (CLASSIFIED > 0)` (Reader 1), and compare pattern counts and geometry enclosure between `0010` and `0011` (Reader 2).
- **Consensus Verdict (`astra` & `nemotron`, matching conventions):**
  - *Reader 1 (Coordinate Projections):* Across all `16` leaves (`215` total pattern statuses: `b_3 = 0` has `(28 EXCLUDED, 0 CLASSIFIED)` across all 8 addresses; `b_3 = 1` has `(164 EXCLUDED, 23 CLASSIFIED)` with positive CLASSIFIED counts `4, 1, 4, 4, 2, 4, 2, 2`), exactly the **`8` projection masks retaining the 3rd bit (`b_3` / Python 0-based `mask[2]`)** yield constant verdicts on every projected fiber (`0010, 0011, 0110, 0111, 1010, 1011, 1110, 1111` in MSB-to-LSB `b1 b2 b3 b4` notation). All `8` masks omitting that bit merge `0000` (`0 CLASSIFIED`, false) with `0010` (`4 CLASSIFIED`, true) into the same projected tuple (`000`), defeating recovery.
  - *Reader 2 (Pattern Multiplicity & Geometry Control):* `0010` (`leaves/1_0_0_1_0.json.gz`) has `4` `CLASSIFIED` keys (`"9", "11", "13", "15"`) and `12` `EXCLUDED`; `0011` (`leaves/1_0_0_1_1.json.gz`) has `1` `CLASSIFIED` key (`"17"`) and `23` `EXCLUDED` (`"9"` is `EXCLUDED` in `0011`). Thus the `b_3` projection transports only verdict existence, discarding pattern identity and multiplicity. First missing geometric witness from address alone: closed-cell containment (`Md = t - s + rMc`, `h = R - r > 0`, `h^2 > d·d` using actual `radius`, not `label_radius`). Negative control on `1_0_0_0_0.json.gz`: halving `radius` from `0x1.47ae147ae148cp-4` to `...p-5` (or setting `R = r`, `h = 0`) leaves address `0000` and status table unchanged while triggering `cell_not_contained`. Downstream branch/Stage C checks remain separate from the `b2312` geometry receipt (`0` normal-form leaves replayed there vs `8` empty + `8` classified in upstream replay).
  - *Unrun Repro Commands:* `python3 -B -m unittest discover -s atlas/archive/000_genesis/code/tests -p test_witness_tower.py -k test_seed_2312_coordinate_projections` and `python3 -B atlas/papers/006_quantum_mechanics_and_gravity/006_mub/code/python/check_parity.py --ct-seed-geometry`.

---

### 08_frozen-genesis (`prompt.md`, `astra.md`, `nemotron.md`, `receipts/*`)

- **Packet & Sources:** `DER-9304` (`dag/derivation_dag.json:115209`, `1154` packet tokens, `H3-SECOND-CARRYING-CONVERSE`, `OWE-01 -> DER-9304` supplying `S0_lean_core_host`), `dbccpage/H3V7N5QF@e38945d146faaa2c60dcae96cb6b6c6c5123bf38`, `dag/derivations/integration/h3_completion_2026-11-15/accounts/der_9304_second.md:1-85`, `ARCHIVE_GATE.md:3-10,25-33` (`second: partial`, `69` files, frozen since `2026-11-16`), `atlas/archive/000_genesis/004_genesis_ongoing/pins/e38945d/PIN_DELTA.md:8-13` (`123` pin-delta files; teaching inventory at `education/004_u1_genesis/foundations/genesis_ongoing.md:3` uses distinct checkout `9da20199`). Note: `fugu-01` failed with HTTP `429` (`state: "limited"`).
- **Question:** Separate what is reusable in `DER-9304` (second seed at pin `e38945d`) from what remains owed.
- **Consensus Verdict (`astra` & `nemotron`):**
  - *Reusable / Witnessed on Concrete Carriers:* In `lean4/WitnessedDifference/H3DischargeSecond.lean` (verified receipt `h3_discharge_second.json`), six declarations hold on the arb edge `(0,1)` and single concrete state `terms = {0,1}`, `given = {(0,1)}`: `one_rename_does_not_return`, `two_renames_return`, `carrying_converse`, `size_unchanged_under_swap`, `step_image_is_swapped_step`, `concrete_size_gap` (size `+1` adding `(1,0)`, `destroyed = 0`, class count non-decreasing); `split_mono_on_step` is separately witnessed in `CarryingMapObstruction.lean` and `Second/Step.lean`. Nearest classroom miss: applying `swap01` once maps `(0,1) -> (1,0) != (0,1)`; applying `swap01` twice restores `(0,1)`.
  - *Not Reusable / Still Open:* (1) Only-if carrying-map direction (`Witness: none` in `H3DischargeSecond`; `H3SeedBaseSecond` and `H3AccountSecond` are neither DAG nodes nor Lake roots); (2) general merge converse (converse holds only on concrete `arb` edge `(0,1)`); (3) `11` helper lemmas in `Second/Cost.lean` and `9` in `Second/Rename.lean` (`still-open`, no lemma-by-lemma restatement); (4) current Rust execution receipt (`code/rust/checks/checks_g10/tests/h3_discharge_second.rs` registered without fresh execution receipt; Astra noted `check_...` search lacks current receipt).

---

## 4. Claim Hygiene Summary

1. **What this compendium supports:** Exact inventory, byte sizes, SHA-256 digests, and provider receipt telemetry across all `49` files formerly under `01_mark-and-reader` through `08_frozen-genesis`, together with each stage's prompt question, supplied source revisions/spans, finite counterexamples, agreement/divergence across `astra`/`fugu`/`nemotron`, and recorded `owe05_woland_run` finite arithmetic (`Phi1 = 1/1`, `Gamma2 = 0/1`, `REFUSED_UNLICENSED_LIFT`).
2. **What this compendium does not support:** Live execution of Lean 4 builds, Rust `cargo test` crates, or Python test scripts cited in the prose responses (`astra.md`, `fugu.md`, `nemotron.md`, `owe05_woland_run.md`), recovery of the `2` rate-limited `fugu-01` responses in `07`/`08`, or automatic promotion of open `OWE-05` / `TFQ` / `DER-9304` obligations.
3. **Narrowest defensible claim:** `01_08_genesis_results_condensed.md` preserves the complete 49-file SHA-256 manifest, 21-receipt telemetry ledger, finite computation summary from `owe05_woland_run`, and source-bound technical synthesis of all 8 prompt-response rounds `01`–`08`.
4. **Next test needed:** Run `git status` after source-folder deletion and execute whichever downstream test targets are actively maintained under `experiments/0_u0_u1_genesis_results` (`code/`, `lean4/`, `finite_record_controls/`) if checking post-deletion repo health.
