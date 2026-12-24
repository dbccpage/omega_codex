# DER-10583 · Deception-correction replay: 30 attempts, 90 copied files

Code: `CW-M32-REPLAY-DEC`. Terms: `S0_lean_core_host`. Research map: `N15`.
Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`.

The run is `observer_context_2026-11-15`. The table selects entries of
`dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/`.
Each cell gives the raw byte length followed by the full SHA-256. The numbers
come from the supplied host inventory. They identify the copies, not an
upstream serialization. The copy ledger `source_receipts.md`
(file_id `file-1qakCXfcH3nFwye6uTH4vS`) serves a different purpose.

<!-- BEGIN DEC PINS -->
| Attempt | manuscript.md | positive.json | negative.json |
|---|---|---|---|
| N-DEC-01 | 967 955ea13ce4ad0b2964cb10b3537e794037e599c0bed57e98c51464b30d7a71e1 | 1131 cbf515c3b6a6973a73a0f060a68cc8f3a3d085c8f180de11657deaa75b3c26fe | 1113 28a6a705c553e7d318b0b060052af3754fbe4f456a4b4680c12e92ee854e56c6 |
| N-DEC-02 | 886 3651e3cb2f64ab5454a04cacd4715e65e02e78dd02b6c800fff9e0a161739c9c | 582 595012d9ef072f87f893ee94ea58bce36bc5ef8237eaa3e88a9664396fc023a4 | 627 7dc71e5589e2015ef1d1c46b448a4e4ba0157614b5aa0ca34bc09d96c331faea |
| N-DEC-03 | 893 300952cbd46b048d9b493fa9836ab3286bddcfd6a0065d9008e182359ab8359f | 615 40c6826b2e5c393b497eadc5812d09e6d92f21c30aec90f1c8facbe7fb84200b | 596 d5dad3a7ed0defa597e8e62bbe9c4499f04104c9db3a7d7560e6048960f42262 |
| N-DEC-04 | 879 64bb3a4e2704fb4d423bd164a35349f93d4df92ee1fbf6ee3be715716bef191b | 651 7395f6f116337bdac0f565064729422bf4fb8618f7d1cb2131a9294688c8b338 | 687 75c83af7989f9f45bc820e4141fd7275f4f7b10902bf1474e28826f7f180fdf1 |
| N-DEC-05 | 818 e9e2674157ad5d40e4c9dd1ba1542d3a3021944e632fe88321d78afd95a1e366 | 1260 8e7c6f69278eda7cc66169a6374ab2896eea4a0d065254bb81e3e5b5ecd82a82 | 1345 c6a2e9c677ff62bcf5849fddf57f421c301ff41cd3d61ba3c418101b4dd86683 |
| N-DEC-06 | 770 d65bd1e602f60d22509f76d073aef8f512ff89c15a945d04738ad77ac1d2a3ff | 1199 b457fcaf21dc353dc3bfde0788ba0bc83c450418e0d138494d70c9b9948a5e52 | 1152 ca725be221b0cfee140675e82abccee5bea2057a626c74c91f0cd652aff1ae93 |
| N-DEC-07 | 872 dc5b23e046f79b46343ac1912703cdfa2003d7f8743676d7cdcc7e7d39a04607 | 1331 a16e0c5962df549a53398c500d2e3ef4c44ea6a4d525938290243c3054ffeb86 | 966 e84b31ad73c1062a77398809693a73e974a0532802108203d145febd2489938b |
| N-DEC-08 | 836 5825c1ee4741176df0b4c37981a20e8a3437aef5dfac8e99ee7f5452cda7f037 | 579 0dd2d7561c12dd83270373ab0b20ba67b245309109d74d16f3bcac61ef88be2b | 605 dd1da369ff81b69899f2df435265fe0f68d816dc40cf17225c07d08ef6f18405 |
| N-DEC-09 | 827 097497229a94f7a560dbfbca315d0eb5ae33dfe5523410d9ce00bd86b6f991bb | 441 c491d2a819d5effe03ecbf638ad77f5b70cf24d0ac4c3571e1693cffa6bf6787 | 424 6f57f79006444d76fdd280909a81452543c04604cf1dc45fca0ab709b22c805d |
| N-DEC-10 | 746 974571432c1afc8f682e978131f58494c0be3fb8729a25055ac753be3cdd9231 | 1071 eab67b69a1174051273dc7ae16c047524fb74b50580a8c39e8bf2fb0c628b3dc | 1065 4b3d9bca7bf8bb92d983fdfbedd34a41f212b4e60fcac49155ef652f0b7ce4f0 |
| N-DEC-11 | 775 0526eabdef65364a7b50003f87a5c877d4d40370f2765747bfeaeea12e308ec1 | 879 55b0fa16fb2e5becd285a3fb83ee44db93cbaad8c250dbeb9887aa60bcb4c7c8 | 825 ee25d5474de5532edfea362029270aea163d4f637ef7db03bf7c58b9b95d1c57 |
| N-DEC-12 | 814 57bbd72f84048715beb5d658613a01351c9ab87bc0b314ace411ab687e2dd519 | 1118 9539ec1c9a41a34d243518ec7b3c2b9fbe5f2beca0ab737fe369ee44603fb389 | 1104 d7f265b3e41dc150d6dc845391a41a68a636777b579ef8437f9bc668d07be40a |
| N-DEC-13 | 819 3cd5b662f7cb1dd10f10bde6abd71b4fa244ff754367c8a28d7aa26b68d47c11 | 893 bf97e1ad1b30c72bdf183b3a1c8f54a0543d43ea2fb443db454c401cbbcae321 | 874 70060c5940356fa757b55bd8aec1cd78abfa4c772af4dcd9e75b118b77e6174d |
| N-DEC-14 | 740 92d8be52ebb88dab2a75e7e483bd30811855fe58ac3627b01bd6f4cbf90d1f4f | 1031 aff62e6d11bc07807ca45a2a9d17db49e36a0426cce3063ab00cb61f9afc76af | 787 e9767d2b2a14fae46637582a0df52e12c3c8e4b46e6301092056161b10476dc4 |
| N-DEC-15 | 824 8ad4cd9330176377713f2c32f4338ab1388b5f7a0d9f459e57bc4be6eabc374a | 625 3fd8d28108d64d56fc7ef0aa8345dd7eaa3ddd7affd993dc890e73e37bf179a8 | 621 cd2e00c09d26f56e79950c98c4f1545f00b2c74b1394764217a67f55ef931a86 |
| U-DEC-01 | 706 5d791265c503d83d3641e431bc6c0e9c00a0a98f737324f1b45744e48ba82fae | 1291 e079590a5e62d7f32f1058a2d0b0caf335c6f3035e2f9ad1edb58862b1bb5a1f | 472 271dfea5d97f0325ff8d70c42500816f8b0640112e4ccbb3f3a262870c4f62af |
| U-DEC-02 | 659 ef278ad17be970b0ff3b3623e7d9a7f9764841e1bd9dbc47199b2a9b6dea84c6 | 1516 228fa26cf538c763cfba9dfd52dc949b48aa96f64c648a68d17afc22be8813fb | 827 20da3363ea23dfc225706a8bfe3d888f08951c5d6e34be582d0609c098d83c18 |
| U-DEC-03 | 671 fcbb9027e0c51c245a9310aa807b89b041c9ce72655292de194a4a09aab6c0a3 | 642 333f503a589ae40fe5364b91a4978ae9348f7622a8c6eb360ce8620927877c60 | 745 c03db48db32b892cde45a60327cca398cf7271daa2222c95fce0385ab6ed233b |
| U-DEC-04 | 604 c33bd9a8ba270cd2f1392db8891204330816c88fb7813d270287a861a430bbc1 | 711 183412582cf249495d176b43845d0d041da1928ed26a8af69c26a072c63b7ce1 | 253 c41778623dfabe36c1552661f8d39d2e7aa2953764b180bd4955c0fe42e0ca5a |
| U-DEC-05 | 558 937bc0900689c6e3f411f9919375a2a75a5f9f6222e7b3a97c16a7d209e08546 | 568 fa0a67370f6e917d7fcc6fb52a8a1af6237625d067b27d0f1179a9cdaa7c0975 | 373 23ce600cdc5da4d0e1f041e91c65edd15ad5bb81b03f10e0c7a7707c8c664cfb |
| U-DEC-06 | 626 0e8c58b222dfbd54fc5134b61866aa24e251f7dff8b0e2d9b58431aedac28b3e | 1601 83130bc86a3bdfd25169fd3a165f80befa69c9b46e72b51734bbea82050d4625 | 926 38696c117b622f2f64ae2feb88603a453a3120089e4873cdaf2d2cc33247518d |
| U-DEC-07 | 636 9b93c928bce878048ffe1852bd747bc0ee26b11d5b50e347a5c5f5ceea6a60aa | 727 39026e61047dad9ad5aa25e6c4b305e86fa8c37900dd59c4c83cd46db4a99f19 | 478 edfb09e92c9cd12d2d2e5a9b52f997492c4b91233bcf6be21c82b0d0dd875e25 |
| U-DEC-08 | 653 0df87e9f57d5ecdc28473d9c89905b79441d8f152430a72d0c68a776f1549ccb | 680 16485a282b2df11ee6625d5d229772bbe908e2328e37f8e41b09ec2bb90a3ed3 | 661 7fee903a54c14d72ac513598a07b334c21b346a3c628fa039d7a8a2376bfd4ef |
| U-DEC-09 | 665 b66d7febdde5bfeda2b72dff1c79740950e8fcc30d5059a1ab0d072341305a81 | 756 5a59418a95c757f639a1f1d694616e9d6bf50440a2280a7d176f419bc8fdaa27 | 625 cf7cda1ebb00e4859035542c88e5f8b5bf8509ac5472e8d4d19941442269a2a4 |
| U-DEC-10 | 660 2b0bf61e9554753a2b2773952c49449d2cf68d850743cbf4cacddb845a58c4a3 | 659 94e46fdb53239ef641f0198907b692bdfe48a00c4363906af2e95aeb1e0de761 | 476 4f87e2744ab5697af5a23b5ed50c34fe25a8cc2311e28d0c351c4f54095b8fc7 |
| U-DEC-11 | 646 b6a315b14ed9f5ed00366471c1b651619de5770fa1fbf00cc9380713c2d7ae3f | 771 4690429e46c43a207a072869f62bc3bdbba1f39ae4fc8169fcfc0b6e4891ef0e | 487 4a651e90a3e4ae336431c30a547f8cef0ffeda061567afe0040bfedf39db9c8b |
| U-DEC-12 | 651 6a8eef675d6564f133b0bfbec65ce3a6163c3b1654fcad1d3c394e2b5f2442db | 500 31bd33d12e606ef8f48af477b12011b248bdc6be47f74ad07a6588bdd563ea08 | 514 fffc1b092435ee572b87465394db98d10f61af867f5052cc3c550d7d7b8d2763 |
| U-DEC-13 | 646 1108f49b5bc945dbe87cb568194a988ca0e79cdd446e475990d2214a63629873 | 862 21d2c4d0d73286e580b31e03fd7a226d1c473e90a49daa444ff6ee02a265d019 | 806 bfc4fca3624fd5b8458dc5b26a121b270b2c3ab0355500a2b5bf65158d2e74b4 |
| U-DEC-14 | 618 1cb001ac6d7ef03b955c5e5eb9338c12159050bc1bc7909cb55ad2918bfa4318 | 356 298bf7648fe2044cac2b91d4adb896622cc27d10ffc4860dfe0cf67d8216180d | 355 b870be79a956e3298d39cbafd04faa31a91e268f662c5abe3417c8994cc75ac3 |
| U-DEC-15 | 573 e4771f4ecdfaeacf8eb51482c70d32010cc810f6d7e4364dccea5a497563df19 | 1651 973565c2302cf4e55577a131d18385f1368b2e3c0a49084d6474c7490d301426 | 364 f700ec36774e62f90776967de4062c8e18f311f6342f65dc216f428932ff671d |
<!-- END DEC PINS -->

## Formal statements

`fm/lean/Aleph/0.8.5.5.0.SourceReplayDeceptionCorrection.lean` uses the
namespace `ReplayDeceptionCorrection`.

- **Names.** `manifest_iff` characterizes membership in both directions.
  `manifest_partition` splits the list into two blocks of 45, with no
  repeated directory or file entry.
- **N-DEC-01 and N-DEC-05.** `classification_total` gives either no hit or
  one matching kind for a separated table. `example_separated`,
  `four_reachable`, and `remainder_reachable` supply an instance with all
  four kinds and a nonempty remainder. `overlap_refutes_separation` and
  `weakening_creates_tie` illustrate what fails if a required bit is removed.
  No fifth deception kind is assigned to the remainder.
- **N-DEC-02, N-DEC-15, U-DEC-06, U-DEC-10.** `replay_exact` identifies
  the stored list, not just its length. `checkpoint_retained` applies at
  every split of the event list. `blocked_and_correction_count` counts
  both writes. `redisplay_keeps_log` changes only the view.
  `overwrite_loses_checkpoint` gives a lost original.
- **N-DEC-13, N-DEC-14, U-DEC-04, U-DEC-05, U-DEC-11, U-DEC-13,
  U-DEC-14.** `true_without_support` separates a local truth bit from
  support. `promotion_iff` tests for a receipt in the later list but not
  in the earlier list; repeating or permuting old receipts cannot pass.
  `breach_needs_logged_duty` uses the state time, not the discovery time.
  `later_entries_no_earlier_breach` permits extra entries with backdated
  start fields and still preserves the earlier result.
  `rule_index_cannot_be_erased` gives one signature with two different
  answers. `missing_receipt_logged`, `storage_preserves_mandate`, and
  `pass_without_mandate` separate keeping a result from granting authority.
- **Scope.** `scope_split` distinguishes three targets: edition fixtures,
  the copied DEC files, and the warrant numerals. It is a statement about
  the declared scope, not an inspection of a running process.

## Byte and witness checks

`code/rust/cognitive_warfare/tests/m32_replay_deception_correction.rs` reads this
table independently of the fixture directory. It compares directory and leaf
sets, checks bytes before parsing, checks the three manuscript markers, and
parses both JSON roles in every row. It does not require a confidence field.

Three paired probes go further. The first compares partial assignments for a
shared satisfying assignment. The second compares the ordered logs in the
named correction and demotion cases. The third looks up truth for propositions
accepted by the verifier and reads the mandate/authority field separately.
Neither role text nor a reported verdict decides those results. Independent
controls include a same-length byte change and a log with the right entries
in the wrong order.

The source-text guard checks for the literal `attempts/replay` in
`replay_observer_context.rs` (source file_id `file-1dDHEtwYR9yEUukGXSuVC2`).
It is not a transitive file-access audit. The paper 009 to 014 warrant numerals
stay at DER-10525; see `der_10525_papers009to014.md`
(file_id `file-6wZNL7G3HwBXpxy1en9AAd`).

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.ReplayDeceptionCorrection --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/replay_deception_correction_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m32_replay_deception_correction
```

## Claim hygiene

1. **What it supports.** The Lean statements concern the declared flags,
   lists, times, rules, and names. A passing Rust run binds the listed
   copies to this table and checks the three paired witnesses.
2. **What it does not support.** A matching digest does not establish a
   manuscript's claim, authenticate a person's intent, or grant a mandate.
   The test does not execute the thirty historical attempts or the edition bin.
3. **Narrowest claim.** Two sets of fifteen directories have three names
   each in the manifest. Byte identity concerns those 90 copies; the
   semantic probes concern only the selected records.
4. **Next test.** Re-run `validate_derivation_dag` and
   `check_primitive_difference --verify-receipt` together with the
   remaining nodes (`DER-10584..10586`).
