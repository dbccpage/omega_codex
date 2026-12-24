# DER-10584 · Situated-practice replay: the 90-file binding

Code: `CW-M33-REPLAY-SIT`. Research map: `N15`. Host terms: `S0_lean_core_host`.
Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`.

The input root is `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/`.
Only the two SIT series are in scope. Each directory has one manuscript and two signed-by-role records; the role field is a label, not a digital signature.

## Pin table

Each cell is `raw byte length:SHA-256`. The column fixes the filename. The table uses the supplied host inventory, not the upstream JSON digests. The Rust test reads this table as its expected data and reads the files separately. A change to a pin calls for review of the host bytes; do not regenerate pins as part of a test run.

<!-- SIT-PINS:BEGIN -->
| attempt | manuscript.md | positive.json | negative.json |
|---|---|---|---|
| N-SIT-01 | 807:c852cbebcc55c005cf26b8ae2a105d469932df5dfb75fa65706cef5e534573fc | 2158:45f7a54aa43c60c2ff240fe95bec491ea65ee5975cc2b393af0632f1a1ce3070 | 2120:ab40e81084dcfc47d27a72b39f8f6ca8fe509cf95b8a0621bf046864106cce5d |
| N-SIT-02 | 731:4c8aa2725051b8c5c1bc0d22add95b48aeb9b531e7d321998be767110e70efba | 992:b46a7b283b636bc9179884abeb2ef148dfe5750997062eda044a47eef55732bf | 1032:e1851659dab9644b99b1622deffbb8cb379cecd7a0d863c387d2c26b35e7ace0 |
| N-SIT-03 | 726:45595d0eaf68e82fce8f2a79eacb103886359d7191f308662828c5634aaa0759 | 1265:b3080b0b9c5a52cea1751e69088d1e35f1ab8dc4e497ca0a17b431bdd840625e | 1321:43af5405e690a11d9eaa59e9365a2389c2615375469b06ed300fe9f929507e2e |
| N-SIT-04 | 658:adfcf80ba4992f32255295c980719e1c804f130bc4f68938f0492d57d81bc220 | 1084:5e0021b660c7357c872851ccf1331f4c1ad6d4976059947115571ea859ed9ab6 | 1096:820c439be60f7165f5fb16e5ddc932371908c503897033f61b48de84901c48bd |
| N-SIT-05 | 681:af86038bf7665cc18412ca380ee138d64b7681e3f4527883df82fce4ff83bb52 | 1247:f0acfda0543c69e61af37741acb4a0ee4ad22b3d81eda8b7eb49cbd898b19e91 | 1276:286f99dfb16e25f556fc2e26602e9ca17bbe6a8d6b82a67aedb4e1e015a71d30 |
| N-SIT-06 | 684:7e47c0e601a89dd00fcc2fd50b5c766ddfb8eef49f3ba150359be141ae801594 | 1195:8280f5ebaa97c2fb5d754e5060e57c29168454e723c54f0983edfeabd1a41ae6 | 1269:0c408ccfdba7ba41cc676572db16368df99d0438ed66eeedd614473043be3362 |
| N-SIT-07 | 691:dfa99e3776946a64aa73eb046123c9d94af9698d110acf285b25b0787b1ecc8f | 1245:0f0d603b8cdf58e5136865668dcadb3f65421883121154ab96eb3ae14da6c182 | 1288:d5a49165078dc84ea1897cf72c3527b73ff02931008d0246b7b5e8dc816b0133 |
| N-SIT-08 | 716:48a83f5e446c8613c0566f948de8f8c3fa56272147d3b16dac236ea2f6f43b45 | 2514:3a4df72a81672926eeadde73b399f31709aeedb9ac119e6d1fc5baed53337410 | 1522:3e085bcf5ea4b0a77b1fc0a8bdd059c77e0f5879e2323d4ea4a8c68ebf8770e3 |
| N-SIT-09 | 705:d6dbcf3b4c634b2cbfc1493c5d610dc65d8102ca6d8d3d34150fd1d051425d3b | 1854:13dcace9c6f28722f3d178cd4f28f2a121dfcbbf9041c7b7f9765f09df5d5576 | 1882:6e43b285ac0ff3236d1995d303b49255a33dcc0ffc5ee5e9cce8db2c472b6804 |
| N-SIT-10 | 710:f3722c35f1cabf37337622dff8957f6276d3015425bd99ac6c9bd7518a19d68a | 1101:64ceaa2c106b8586644f36dd76c19a6201ba6b233eda1f2edefd74c02316641a | 1154:42022337a97367e6e33fb827154d7c1ef2c44b67e4728a51ae3c96c64bb50580 |
| N-SIT-11 | 721:50dc381141f4acd1c68ddde115e4e4e5435b1b4928caada910cc218a757f1808 | 1457:d38dd16359b91a08d78c3a8fa7197aa46cb495d70fc36707f1bb17560b217d97 | 1558:b027e44b4f21c8eb0965e073ccceb44a1fe6a58c4b8afd3d6bb2a77a83d5430c |
| N-SIT-12 | 696:941e6f4dae17efaac11076b22fcce82e483d6eb4c53e34af0e7aa9b6b11c1fe9 | 2182:67396755760cd1bd3a94db4f9c986b1b94fb1919efb36fb67af48e5f3c7a9351 | 1998:2a5164f2e730b4fb6eaeefff2471df2950950f934df234ebfcaa2540dbc8fada |
| N-SIT-13 | 671:be74e31893310afbb4aefac173fa158ea4b665e6132873541d0f66103493cff1 | 1546:1d048b760752ed441ce5493ca614383741c05b9ba3676c9b793723de7021ea72 | 1753:30ee98113709b3152e6bf0a8498cc5b48fad6ef886c1b4118ae0c3cef486660b |
| N-SIT-14 | 722:d47a24f920fd6426467963e81fed92705a8d31a8779501e663e7fad09ea197a2 | 1782:a0ec2c324e05c48d958c1ab838e71003afe053d8161080e5688dea5f21a80fcb | 1829:ce796b583136e77dfb07b135a61c6cbd0d77e41c373085596b63cceb75a925dc |
| N-SIT-15 | 708:1620692ff9b62a58027913d3956612cd34bdbb85860390d617980cee5ec52e0f | 2684:7767ee6bdea806194978ec89852e9e4459adb3a46e9a613c6fe9815b30454f94 | 2721:c7d19b65ec7d977892468f45d1ace26c451705ab677bc2170364a19c1bed5eec |
| U-SIT-01 | 740:b0ae1a30ee66e0e29ee6e12bac68d51c9279a0e81540b08f320ed7b4ad07b4c5 | 931:0d7403b4cae35f98b5b70b4002404dfab7d9752263482988d76c08aeae0460a0 | 933:7f6d8f50f6714edca12df00a061e12a22bacec3a02252b6896344dac67ed869a |
| U-SIT-02 | 770:ccf5163e33e4a5e65f2fe8780f2971cb4b6dbc90586876a597d4af1eb76a31fb | 1151:e7814be35746400d7c6731c7aacddc13e604fe1d40bc5b45f5675f58a59416b2 | 1150:3d14f778548ef68156cb3d05fa7c46e5b5d718ad9f58796f9c27bd78b6bc7a93 |
| U-SIT-03 | 751:79cd2cd62fa6414107403b3264718f2f490a24e97b0d97e36e897401ceec96c2 | 803:02c418235b89682d915e8584dd2c7d1f5eabdd924cbd25b6cda5f4b6fc77732d | 785:4cc308901f2b2614ce9e94c5602eeb190f128a4e18e359c99b94166862933abb |
| U-SIT-04 | 798:dde3ac4f6f16f538b7cd7a1650f673d5e72396b6e7be1a3714d3f4c8d86dcdfc | 1705:a274eeea4332932797cda09b77c0d53ca1b27a3530410ca99aa5bdcaca95022b | 1645:da515125b1411e04b706d6b9d48778c8a80ff62b28a2d8fbc2236a735aa1c2cc |
| U-SIT-05 | 757:96b2503885fc550b501feedd126206511bd0535b8c8f360686c958e01b4eff3b | 724:2a09203e5681a054d8ec1ce82795220cdbf6c11742109a07f1cc234557a840cf | 727:b9a5745aea818a5286191ee4075a1cb2d2d83d15ce7d74b42229f43d6828d6bb |
| U-SIT-06 | 720:637569966ccd83afafd5447712a8abf18aeacf5c95c90d8661482ae7ca010069 | 701:b52104b25e5a8c4b8dfd15b9ea402f7bb73d14aba129e24f01273e3abc352934 | 732:bc419ef9460e43414a6fd6b113751e44a913ffbeec1bbcd12ae4f6001d46f0db |
| U-SIT-07 | 690:163e0da68c7635080a7ce5d198df193f47c6349cf3ca94e0c7abeafd56c077a9 | 761:ac50172ddb2528f784671f7aafa60288a2bfe7030aa8f7cf1d07ea60778d48ca | 624:7c4f8bb979e59f2b8965da37969fc5c05671f4107af98d20f604ebb21b251d32 |
| U-SIT-08 | 708:ff80fa334482419458316b3f2882b2a6810f227c889fad1ce4e16969e95eead4 | 1378:f644ce129f16599cdfde1180ef9957953f880eb643cddc53dd3d00629bcd7fb6 | 1386:cafedbe4430669b664b78198f7b12e8875387ba4ce05a5aaf2b91dd9c616e60b |
| U-SIT-09 | 737:45ff46fe42b074ee088297b46ecd6bde3733f0b5276291500f264b64e227e317 | 895:271469c5a728efb10800b33546663005202fd324ab1573a26db4a152c179b637 | 920:a991b6969a500f68c8b339b72b683001ec38d4be13ff2362baa09bd0cb337352 |
| U-SIT-10 | 697:2b5221ecf94bb7448d03071fed4278a1eb830acd8a07f6098439ea0f8181d7d0 | 937:51c21819fdbe6ee92c90e6f6663bfdd34d5462ab8df581e1474605a649084e81 | 943:11fabf1ae14bade6b3859d384645149e464331073fbbea20c6ee6d6ee25af51e |
| U-SIT-11 | 882:33b6bf3c8636dd8cc0f349e00b5ab6de2f864bb3f8126956ad9eb049709fd30d | 1535:24d073db86e89a114d62b46c46242b9a6c4e22b82e9c13a801b67206cf005257 | 1461:fde182d15333addb09a26d3c52358b17985a04c3d441c51c7ee53ee2c692b58a |
| U-SIT-12 | 833:8c86b0677e994f638c4f8f03cb423d070c8c572da04f5661a6864a79149dc84e | 1209:f37b3303f65a85990079c24e398e4297ee18738b151e5c223885aca90b3e72a4 | 1276:498fc7608a3f09479649a5eb7bc8d42e013558d73bb30588b673a27e71847b18 |
| U-SIT-13 | 757:46b4dde5b8dca54699e4fc63cf5f2e7a7f6a83768296617f66a3e6e137736662 | 924:7581000ad74d0ced642a413c45593f45b5c93b98e9a903c2f6b266a74997dc87 | 1000:6170a82675c8b8c05f2a08649e8bebd81b3b11cbaecf7f33e85637f75c08d8f2 |
| U-SIT-14 | 677:18d2646a11d3a8a2a982c794efce106eeaf0559fa3573b23e32311f74b1cae2c | 1546:723aa35acabf8f4fee4ce439a00b5ccd2ba74c7094925db51a7298374eaae802 | 1357:e0f96bcdf43436b549151e8124a4e9552343cadcc50be5bf31df52bcfd4fcb62 |
| U-SIT-15 | 744:d5ff070c837923f745a218d2fac4786492ac41d809239316c4f32332d61bed1d | 1703:1ef9a473696f486d8400562647d1430c670cd36bc65561752ac4990c5affc711 | 1762:25c8a7b133c4a54775fb7f36137d52fb50a323bf51d503776953bb608c91b3ad |
<!-- SIT-PINS:END -->

## Lean statements

Module: `fm/lean/Aleph/0.8.5.9.0.SourceReplaySituatedPractice.lean`. Namespace: `ReplaySituatedPractice`. These are finite models and conditional statements, not translations of the thirty host programs.

- `manifest_partition` and `manifest_iff`: two lists of 15 directories, three leaf names, 45 paths per series, 90 distinct paths, and an exact membership rule.
- N01/N10/U01/U02: `cadence_value_square` realizes all four cadence/value pairs. `hidden_sign` and `proxy_exit_blind` use equal observations with unequal signs. `disclosed_sign_control` supplies the decoder when the sign is visible.
- N06/N13/U03: `rehearsal_frame` preserves question sets and the other exposure counter. `context_leak` changes a previously absent question in the other domain; `shared_question` writes to both domains. `positional_transfer_control` counts 8, 4, and 8 correct answers on the specified feature swap.
- N11/U08/U12/U15: `account_table` checks the stated four-label table in both directions. `singleton_role` and `joint_not_single` distinguish one required role from two distinct requirements. `removal_iff_private` characterizes the effect of dropping a role from an any-role acceptance rule.
- U09: `each_implies_joint`, `triangle_kernel_gap`, and `nonredundant_pairs` distinguish inclusion of each kernel from inclusion of their intersection. Two different pairs of points need different role readouts.
- N08/N12: `normalized_overlaps`, `deterministic_corners`, `chsh_gap`, and `support_test` work on four setting pairs. The all-zero local assignment has score 2 and excess 0. The PR table has score 4 and excess 2. Its one-party marginals agree on overlaps, but none of the 16 deterministic assignments lies in its support in all four contexts.
- U05 has a separate finite step control, `forcing_control`. Zero friction does not set the supplied force to zero. This is not part of the CHSH calculation.
- N14/N15: `citations_grounded` checks membership in a supplied catalogue. `finite_receipt_not_higher` keeps the level attached to the name. Neither authenticates a cited result.
- `scope_separation` distinguishes the edition reader, the SIT reader, and the warrant numerals at `DER-10525`. The Lean manifest does not read disk.

## Host check

`code/rust/cognitive_warfare/tests/m33_replay_situated_practice.rs` checks the directory and leaf sets, raw pins, three manuscript markers, role labels, mechanism entries, and the specified failure-field locations. Five pairs have additional data checks: a matrix versus the identity, a missing citation, a split observation, nonzero versus zero forcing, and one versus two distinct roles. The other pairs receive the inventory and format checks only. The source check on the edition reader tests named roots and path text, not runtime effects of arbitrary code.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.ReplaySituatedPractice --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/replay_situated_practice_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m33_replay_situated_practice
```

## Claim Hygiene Summary

1. **What it supports.** A verified host run binds these 90 byte strings to the listed paths. Lean concerns the stated manifest and models; Rust concerns the copied files.
2. **What it does not support.** No run of the original attempt scripts, no broad result about learning or cognition, no higher lift, no edition replay, and no new paper warrant numerals. Papers 009–014 retain their warrant scope at `DER-10525`.
3. **Narrowest defensible claim.** This is a verified byte check for 30 triplets and five selected data contrasts alongside 21 constructive Lean 4.33.0 theorems. A matching digest does not validate the interpretation in a manuscript.
4. **Next test needed.** Re-run `validate_derivation_dag` and `check_primitive_difference --verify-receipt` together with the remaining nodes (`DER-10585..10586`).
