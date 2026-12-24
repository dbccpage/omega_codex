# DER-10585 — Finite-cover replay copies

Code: `CW-M34-REPLAY-MAT`. Research map: `N15`. Host terms: `S0_lean_core_host`.
Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`.

## Terms

The run is `observer_context_2026-11-15`. The root for this check is
`dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/`.
Each row names one directory below that root. Other replay families in the
parent are outside this check. The table uses `byte_count:sha256` of raw
copy bytes, in manuscript, positive, negative order. The pin source is the
host inventory supplied with this node. Do not regenerate the expected
values from the files under test.

<!-- m34-pins-begin -->
| Attempt | manuscript.md | positive.json | negative.json |
|---|---|---|---|
| N-MAT-01 | 752:52a2cf8c1ee65b227c2289d4cb5a6e77cf91c97b0ea4bbda222075bb7e2b2a7f | 798:f26dca23e2ccb3c82f54203f023c21e73d6acdcdd1e6e4744ad738fc55bb9b9e | 898:4b2852447b345954524cfa0b61a9b8aea958917046c645fa4d8b3f2fa5fc5464 |
| N-MAT-02 | 751:72ad0ee44868b4eacfccf013c0b56269bcd9a1684922939ec8d6f1847cce4d63 | 1107:b4ceea7e764f0991ff6d678ed66aa6def635af4634722aa14f138889b76fcb25 | 1193:586ab5c545c8bc752f196387b3d3f9e48783684220b6c1a14991e7546ab1447a |
| N-MAT-03 | 698:2429304ac592cf3a42af13ad1db86edcdbc824f230230e254b14c72bf86d8d9b | 1231:0dd231500af3b729e70cc5ed8d467af516de1e1453b8718d195841020281f20b | 1309:ffea297952edf5a07a01ed92c9e38e4923809a427a2406f079f70f133a125f1d |
| N-MAT-04 | 691:fbd8dd200266393d7f3756bbf9212595c9e3e67e1c38a770cc3b35af7d4b3372 | 936:905390864a49518921222d2d3d055f970409ec6a0eca742c6fbad1571d1bc009 | 1022:07485ce6de8d67598f97ee47e8b0dcce9041b1458462878019729354481a7281 |
| N-MAT-05 | 755:0c057f639e1711ba338c70801e72064c4d506b715c351b1ec0db5a0dd1f2c6af | 957:72bac2b3f7d01975533527e7c496c69230a3124c12e7695eedb816547de67dda | 1071:fd5cf5495df785f02d8fee4871c7c067eeb9a54cf3d1a5515564375066080ac6 |
| N-MAT-06 | 756:619e6148c42e634bdbcaf9020141fe6a24ed4188fe65d6641dededf97bea8b86 | 1011:c42568dec87a5d726fa2eb7b5ba4e6a5d489b1050281f79c39a28b95b3d5d685 | 1103:551dbc66304e8ec57a0d8b8185a6e0ee4694d7347065c042902af6ac73413603 |
| N-MAT-07 | 719:c8d7941d709369a3cc9e77a55f32ce6d0d1e774b4a6faf3377110e9a938a4e9b | 1439:ec54d7b0fad84a6669c112157f6dde14ba3f3b85dc5fff11b5f6e01a4311d19c | 1527:d1ca650b502e4f0c1d1fd6be183fcb4f60fc96cc9f683d7c50a116d23c359d14 |
| N-MAT-08 | 760:c578798882cdafe2f1fd506c85e3efb6c8b8e01982eea6af88bb4b2ed38cbcec | 844:61f6b09a804fd627da7657053c5e7e7b94c1e07901a11505bf1d7f632bb40d14 | 940:fe7c08e0ca67b0300729c591b0a35e3ab71b05eccd98b5755a32534c95391899 |
| N-MAT-09 | 732:88f6b972016091d154e1b8c54ad04e4fffa9127391a0b47a408d84bbb5bb1652 | 1120:d4add856d71cbd0bc093c6cf99424c50fc11c59e78430ab74ae31f38be0a7ee8 | 1242:2f4b31c33faa7f7d653fe920f8a51ce7f12ff98fe98025671c5b266a56befa5d |
| N-MAT-10 | 723:e1983ab036c0096cfd9b2e493a65789fd28952f4674b4997fa0c463e1cb65880 | 910:fe2c211d17dad9c49438fd9edf3a961bf86daa31f6bafafc73e8845b57c9972b | 1000:4492128179515724c683863f54bb487eb26580967ca34fe9502d4e63a426ef1b |
| N-MAT-11 | 777:716e5ddbf2cd5edb388c6f3a5b7c6883a1981c5581d7771be8c31a3f16447ddd | 1123:047fcaba66bd7bbe0267d6d1609d93ed3c588ed2bc2eec201557a2e2d4b9b288 | 1237:55d2185237e1e47b7c2e4e9da9dcb1fdd50526ecdf0638c089c09d18d82f47d1 |
| N-MAT-12 | 735:4fb9899fdc892e9bfca523031d13195402e0e18a044548eb9aa0b7aa14874fe7 | 1115:2f435ae53836824859415dafbda8542a4447dc6a59c5a92706b33f7e073b1cec | 1203:f3fdf4ffa250ea5080bafa01a616231bee1ef7176c80a3e30b02a38a4e810854 |
| N-MAT-13 | 767:91f99fa2cda935383d8d7ee1133428f9e8e6f810ca39cfa16fe6a5685aa40748 | 913:17c79e98c9ec842650610d664e987d3e2629d0df27469dddfce30ed5006c09f0 | 1029:3618057d05efbfa226d501516072113104d8bc1fb37d7ef299329ed979cf40f4 |
| N-MAT-14 | 791:501e6b58aed6d1869830f199393470951ed8f959a8722ee6167016d6a0e5d06e | 1402:e6677bdb3f32a9b347783659798bc83f29e976e84422b72bce95bb6ebcc874ce | 1508:d11f1cbb32ef0c67a98f7cf4ea6137ae903392c7a496a83b0477551277621b13 |
| N-MAT-15 | 785:3079713a9437d348565550a5d801fc7ee16553b820f6444f90c04193943991e5 | 1162:47563134b249a0a2ed1009f1fc8bba14c59c66f6376c305ecb7cd12817876155 | 1260:8c2469d527db9449ca8ddb54aeed437975dab3737f5af3b1982c9b28337a1646 |
| U-MAT-01 | 752:2c2ece3c16c8e5592dcd414628ce13ee1b7789ea2a275be724c9a28c6d0f9c04 | 1616:e0aa12399463701a709e1415370444f67e144ffd88593185dbfc9622b72682ba | 1671:6af2635d1be11d842dabce7247294a08411d37d57735ca0ad82049a86be6ed68 |
| U-MAT-02 | 714:d847cf4f6595f98df2b3c0b7461d94dd600457f92be9d9500ddd610b38ba6e6b | 1286:17a96cefc8186183de373c646c8033662e88124b4a08816ae860abbd88fdcfc6 | 1315:5417321b7d1e005c272757e69a0996d82c55e40fd427458e9bf4c8b7df957c67 |
| U-MAT-03 | 695:50576c72eb7cb48f6086e7f2ce9774ef4b2a3a5143e991bf2d17fa009251e53e | 1239:a352ac464500f1c03c1c4d8a0c96a2c71b78bf65d63125c4d120a9a90ae46f84 | 1257:3b9aaf111537ba81b8c61555e3755c681296ad515f81e92d23bdab2ce52136b8 |
| U-MAT-04 | 703:51ac177f2c923dd1e0da1857a1df5c8df906749a843b79bcaf40c215b1031eb9 | 1473:28327837487c77995414f2b5b6361dd19d3f4f6ea7c345e0f52a920d42567ca9 | 1573:4b92e2098140c8de9342090b8010d15958d5ddf8b171f8e584318fdd8a58b2bf |
| U-MAT-05 | 693:8b32f42d790c57407efb575e1e4bc38f4fd34bbba704e65e525132d9cadf08c1 | 1520:9878844ea733ee04f26c2f4af54ead8eecb7f1bcf44e21e2d05684a01cb3112c | 1540:cfb2e79e8de63946281a777643034e1d587b96aa030cdc9df3cd36ded448a026 |
| U-MAT-06 | 841:d2af9380f78995492d4ad4e78d72e918ebbd7d4501fd45308df0a8a720e84ca9 | 721:85f85787ce4af4295805e6ff8cda7ecb02e11a016f4bbea995440803ed93c03d | 795:31c1dd86c1e6ac5008ded21f8ce4e71599e62d823d2b9208020be57ebb8f20e6 |
| U-MAT-07 | 797:36cf64dc7d7236250ac577e451dde12e8718d36eaad39a373fdb1e347c6b365f | 1027:e4251372fd4cb7d7368c24fd9d659cdbdf5b3e21311a5f3b5eca308267d7ddb4 | 1123:43defe50f8758e26bd79758ac44963cf89b469c2a6a254ee71300f7424d864e3 |
| U-MAT-08 | 794:23d17d37dd7aff3835e7da93d3ae0be683117c5d26069d01db645465759f4724 | 1132:f96a3c4e376939168db4a7b01ab6c88db415ebbf6514375a176b01091bb53401 | 1238:b56166d3ca7ba1258e2444c9a5c031bdec4fe63ef5de5088b1e447f1edbf9019 |
| U-MAT-09 | 764:b17f57667de66cfd9c46224fd20675fb8e4ba7b9e3a9783be4cfd1cc8dc6c028 | 843:d4b0d938f2a56cc3281e2a7849d90b950fff546f04c5171bd81581e6b13ef826 | 929:cf0b92103771061f5a5960a8d0c46750387e09b6c5f3bd2004b66422482bff49 |
| U-MAT-10 | 758:f4ef99e1b5affa38e58ea4937e0e546d0c9b352966704b999082b7a1963f3432 | 1058:e278747710875c84158fd5c99538dae7e497a52e3d5001cada33b53b71a35746 | 1144:3aca1b44d65555cb2d156d189977893249a9d8c1b3136973ae45958fae66943d |
| U-MAT-11 | 670:a39a8891ee496b5183ab178b62944f96b624a5c31018b5a6e0119978a87df97f | 875:e4683fd1a57eac32969e119b2761181969ef383fda6ad14b4fdb002bd781274b | 977:28ed9344535eef11bfb7e730295cf447e2c2a7416f86887df169f6798a87731f |
| U-MAT-12 | 723:c4c6e47cfa797cb93e03e16579b73aff6cc155981888fd2553f8995ff5b3bc4a | 989:bae2f1f08cafbf87d95699455835055b3ece79fa2b09beab4bd33e9c6821f569 | 1087:7eb87bf9980fdfd2a27f30f2acc6c1f9b2ea94c93921fc37f559b32f04f9cdc8 |
| U-MAT-13 | 721:76e67769dce57ba5489033a935fb1332ea6a14efd13ad4c94399390ace1d66be | 876:bf2e68e205256208c726f35d1a18664e74d91e03d948a17787461f6068e58b17 | 980:b574e7cf964a58426ba741650b95c824f595352c0c223daa2553c69b3b653ef3 |
| U-MAT-14 | 773:61d88a9eabef3a3cab5ab39bd338189d542d20a8522730fb49355b16bf7c96c6 | 894:9ed1df800235b5d3459ff19d4532efaa2a21bc34636916277e7812edb95b61ff | 994:55a3dde4064c804682aa2f30d2c0c6996a17049a693a056766fa35de547360f3 |
| U-MAT-15 | 742:1c73fe53931538d4b175391b4e7bfd360874d27569b4e71fbddff9abe4fc119d | 969:c666a75e92cb74653e4d7744e35cbda7f47a8d81bbe2b65629a489500d33069c | 1073:227f465e400fabaea5d632eb98a0a071d1eca03fff4e37a2cd4fdebfc4940cf9 |
<!-- m34-pins-end -->

## Formal statements

- `manifest_partition` and `replay_partition`: 15 N directories, 15 U
  directories, 30 distinct attempts, 90 distinct file positions. The policy
  group has 25 attempts; the Bell group has five.
- `salience_gate`: raising the felt score alone retains the evidence list
  in order and the authority field. An absent item stays absent.
- `overlap_necessary` and `overlap_product`: a joint has equal restrictions
  on the shared variable; for equal restrictions the conditional-product
  numerators have the required marginal identities.
- `atom_facts`, `local_overlap`, `dual_criterion`, `joint_bound`: deterministic
  rows agree on overlaps. A bound of 2 on all 16 atoms is necessary and
  sufficient for that bound on their finite rational mixtures. The all-plus
  weight vector fails the atom test.
- `finite_boxes`, `no_global_joint`, `hardy_event`: the PR and Hardy-type
  representatives both agree on overlaps. Their normalized scores are 4
  and 3; their eight-facet excesses are 2 and 1. Neither has a rational
  joint. The Hardy-type representative still has a supported assignment;
  it is the specified positive event that has no supported extension.
- `mix_corr`, `visibility_to_bound`, `visibility_example`: white noise has
  zero correlators. For the oriented score `S >= 2`, visibility `2/S`
  gives score 2. The example uses `5000/7071` and has zero facet excess.
  These tables are explicit mathematical representatives, not tables
  extracted from JSON by Lean.
- `scope_separation`: the edition bin, the MAT check, and the warrant
  numerals at DER-10525 have distinct declared inputs.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.ReplayFiniteCover --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/replay_finite_cover_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m34_replay_finite_cover
```

## Claim hygiene

1. **What it supports.** The Rust test binds each listed path to
   a byte count and digest, checks three manuscript markers, two record
   roles, nonblank mechanism strings, and directed changes in selected
   record pairs. The Lean statements concern the finite model above.
2. **What it does not support.** No host scripts, paper tests, or external
   LP receipts are replayed. A matching digest does not establish the
   manuscript claim. The edition-bin check searches its source for the
   literal path; it is not a trace of file access. Papers 009–014 warrant
   numerals stay at DER-10525.
3. **Narrowest defensible claim.** These checks verify raw byte identity for 90
   copies, selected finite contrasts, and 27 constructive Lean 4.33.0 theorems
   against the committed receipt.
4. **Next test needed.** Re-run `validate_derivation_dag` and
   `check_primitive_difference --verify-receipt` together with `DER-10586`.
