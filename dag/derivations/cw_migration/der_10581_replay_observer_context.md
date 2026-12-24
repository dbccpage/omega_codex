# DER-10581 · Observer-context replay copies

**Status:** DERIVED / LEAN4_AND_RUST_VERIFIED  
Code: `CW-M30-REPLAY-OBS`. Layer: `3_POST_SEAL_SEPARATION_AND_RETENTION`.
Terms: `S0_lean_core_host`. Research map: `N15`. Run: `2026-11-15`.

## What is bound

Root: `dag/derivations/cw_migration/source/runs/observer_context_2026-11-15/attempts/replay/`.
Each row below selects one directory. Each column selects one regular file
in that directory. A pin is `byte_length:lowercase_SHA-256` on raw destination
bytes, including whitespace and the final newline if present. The Rust test
includes this table at compile time rather than regenerating expected digests
from the files under test.

`source_receipts.md` records the source-to-copy mapping; its source digests are
kept distinct from these destination pins.

<!-- m30:pins -->
| Attempt | manuscript.md | positive.json | negative.json |
|---|---|---|---|
| N-OBS-01 | 857:f0be35099f7417c413e43683d5542df8af25ee7d81ca461bcac2b42e044a03cb | 424:29036e0f09317d53dd8df0ab644df5958a95522825c88556f0e1fe403af0f190 | 426:68005ae2824b6e82beb9b9f46925ff6a2f4570ac11903d43d0f1066716cc71ff |
| N-OBS-02 | 849:3391cca8926270b674d15a7e3829d7170ebeff29c3503be0b9b3e0184364f20e | 1729:30f5dff5ac05f79d8677bef19d706e249dd119b35585f2101e5503738771a37e | 1692:c3d19a6e8b1926586a475ad6199085974b40c62d1be04210cf7a216176d6171b |
| N-OBS-03 | 839:a30f2169064e9b308f8583968981c446bbf803c401cc5506970e4b21fd94c4ac | 766:72d0682a79331ec5a268ddba7b6b2ad4e42bf936e0ed12dcbfd2542d4dee26a4 | 554:972dbc09a80e258edaa1e34a8a00983ec92c775675c64eb80f7d7c67ae2873c6 |
| N-OBS-04 | 835:bda373a5b4d5e1f88e9eec9ff53914e7c140d60ad13bdd188599d445f780ccd1 | 809:424a557dd2e10fc0afd3acaac1e8e29c3d66d876b137967735ab4412659e64c2 | 797:f52d2459e1bc83f20955af44af363197c6a026c0e3d1774d7e76cfdbabe5764c |
| N-OBS-05 | 814:99c3ae1d7df686ee4233e1b7c3f009abad166e0a6da148afb46278f3661aafb6 | 659:d67edce4b087436931c2221797cf49cedfd3ae246b6cb7faeeeff25910a76614 | 681:05fbac26d4c8bde54f17b5fa8b1afa1a98008069592994800be88d813fce3947 |
| N-OBS-06 | 792:a7dcb4e6e57c849b5e23e503dc9abeb208fd033c0be92c52cc6b9d88d233c860 | 827:ce6accf3b84c04a29cb3ccd1624a3349c5ef2320021aa3d8ac0ebf0dc2ab3e50 | 881:244496a4335ca04052280659cd77755017291fadf1dba7f4f85f9292f435bab2 |
| N-OBS-07 | 860:79b14da10c53eb02ab5e6a5c8131f7bed7c32430dc9e60657bc357b0067f194a | 846:c4816bfe7195a9aed01d7adc4e89909a892e67b1a6670d2a3f494b1771d9d5a4 | 541:b8fe0b8b5ebab7897821aaab7c72a41d2e31d2387901e4998a1af7f195f99e34 |
| N-OBS-08 | 804:a8828fbd78ad6284596005a84f2a46899b7251db079ceffed2a1d7fd1ada2f4e | 915:38331ca644a0e6cae418421d510e0e248dfa45b58bda10b533e7cd8d2973e440 | 558:87b4fffa476a92b664ed815a727ba48ff6cb3286fdc285247c7a86d1858025fc |
| N-OBS-09 | 822:be47b95ec4217b307a283686948b901d04580a521caf6edb5e2a4bb547147640 | 570:9beca9dc95a95ced151e1890e4c3f40475eb2bac6d95a01dfa786a9cb3f2c591 | 477:8ae60d0162825a62caea485b42c556fe979912b168ae8abccb092a0e6c9038c3 |
| N-OBS-10 | 865:d8789e1503603e7dce31457dcf9acb25dcf1e59b9d7581489e8a3a470645c3af | 1142:65ac71b6f131a796fbf560ecc2ba500afed3e1b146399af9111a9b713fc9b873 | 275:ef4f0cc60339b4f3debc1c8e24515c387b6e0b62f3c65dd56d4fa0550d2263ea |
| N-OBS-11 | 761:fe3c0431dd337409f458b6b54e363309a274288441d4fb596170c06ad92c3868 | 463:825bdd6699813f7aba2516575b1588de75ea2835d2d5bd382236465e9e454514 | 467:117a20f9c02373acb43f9e480a534d644ecae3a78342e1545ddad855d4f05bf1 |
| N-OBS-12 | 748:c77f55d0f71ddc32a963ed35896b807200979e052c08e230d7c2e988fd5cc58f | 338:8b13a918c22740c753b5df2d1690715c2fcec4d3e1884b3f325ad5de8903c788 | 319:c087c7336739b894598214bd427c3fe571330fc2c69a0c38028cff1a019c16fc |
| N-OBS-13 | 738:6b45bd1c989888c8216d51d253667a1ef2b7ec3fe62330a69883f086c63c11ff | 784:2d503b7f8c4895df72a4420a09dbd48b7b60b2d4f763a5c8c1a96016744eefb1 | 831:8ef3a08e95de30f7da601511605b7aeff405204cd15d176860998220e211e445 |
| N-OBS-14 | 744:905847a661a71e6a99ee37525bc295349e80861ca6dcfe86e2d736ef32ac2414 | 615:a9600ca8a44c1df996a5b0d1899f13a05abd790fff6bbdb5a3e9904290e2658d | 612:31c334ab16b996ba2078f9428b111d3802310b845482901c0e2baf2a6cabe568 |
| N-OBS-15 | 749:fdc2a7cf737373fe9d9d1905a814139adfc23dc7250673127845fa3ae4a6171d | 611:b51417b2d06362ca856effeb87d716e5eef2506d516f88013b8b9f7d626568a4 | 580:d5645dc39310624c30f4292e002da8db617698ac2cb198137f37e8fc99d7deec |
| U-OBS-01 | 915:c700cda5b0492a60e714614e801c539dbab758ea935e7c1067307543585fca9f | 1405:0dd3a6182c9a4a2fdf3716f7f00df0fc63e68418cf38fba339e29cb40935db7a | 1099:894f4d0fb6d3cef5c6c10325c7dc4b831c548602c744de27d62f1a554c57e381 |
| U-OBS-02 | 836:4c4869c23716fcad1b7aeb1f5f58d6de9c0841e4070912d2362b3e3baccb963f | 415:01d9d7a7ea83ae951cf5268494d30c0558ff4d2a2887bc9f58fd555664a0128e | 401:44b7bc2b8617fef79bef00dadf7cf61a81cb89cd1e20125556f3662c0cdb6dc0 |
| U-OBS-03 | 796:61f71a7ba4089710b123c8ebb6e2cf24965b26473862252cb999ef0d19fe93d0 | 829:b3c3fcc8b31966151b75fe328790cdfd4dd832b437a5974fd645e9ee972fae85 | 1018:efe90fcb61a080bb01cbc965fbe57f7440b7d59165ae166bb6c6872277ae7d86 |
| U-OBS-04 | 836:4e8fd5272bba991f286c5b73fb77b72324d369e2a563704e1190c13c7343bbdb | 746:94054c0e01377433f39f12fc145ece7f0bdbacd267385296a699664384ad2c49 | 727:2f1048d8d07412bdb2b4247e0c22ab3a14c3db2bb2850ece1c6d26f17d9ad109 |
| U-OBS-05 | 791:91094f653e3f1aae4446688b32d6e9d69528c24011b38fc3681cd31b3fa07de6 | 522:dcea6c8005d768ca193ed0da515f4d0ff364dcec2008b6db1a727060e2371efe | 502:48371ebb0789e7b3a0d85c2e2e845206ac8424ddec5654f141747d19a7c51d99 |
| U-OBS-06 | 834:e8d19846abd13467c2707e75a590688e5652a5b75d19a47f4351d606d2c052da | 810:3c3e06460b725da4f64aad5a7c16e7a5e875af2938db1579192140363169ac33 | 820:8faba56a0fbdd75b27bef59d04d73a93b42475ac715a2246412e37aa8586fd91 |
| U-OBS-07 | 837:216bbf80d59fa20f52b96a4359e944026bfb1b7da243cfd3f9f2474eb080192d | 652:354688f47b82abe1a0efbfc9b20cd8c8cb8d1f4a675873e02f03c8f3c83bf699 | 697:cfe188a2b2a139fa3f771227b4006215999ae08f9dcab7b4d5fcaaedda3687ec |
| U-OBS-08 | 872:3e2d5b08ed823e90abbeaf2034245cf01966df9a5272dd803c6708c48442502d | 734:4a2873245e863e64ff1c2535ad6dfaf2ff26c3a31857b24d7dcdf3e419e699b6 | 773:969d7425c3dd016f6f9bca64bd82a859bb1a9576a67a33941419a3bc4fe48afb |
| U-OBS-09 | 866:ea4f3ce6f522d837bb3e508cf431d6d3eee9f2347d8c3ea6d650c9c575cd568b | 504:3cdd7ec7d37caa4c50a60c30fdc968890b5510de84a2d7824f01a1b6900949fe | 588:8e35b48543f943d2bf8374d5038f268bb371569d38f3923a51efc6ec93808dd0 |
| U-OBS-10 | 901:0670a411a033efc6305b9d54fbdb6791cb31107f102233f99ac0dd1221dd4da8 | 1175:9fa64855337ba727caf5ffc324055568269571d63d338e02de0e5fc1e77f6d45 | 1158:75fc7ea102897b651a2b52b0f7f842c95222d06c94c01ac2d87b6ec73a278590 |
| U-OBS-11 | 868:8c7285a70e73f35044fd96808fc2e664ad58a9a3585e2d8c3aad15011545c74d | 359:50face130e7913b66ef158fd6db4aa9f50c716c64f3644746d83c3cfc3f2446f | 372:80604848c23524b7347bb85d0ded8842c5f02bc5656d9af119c655dd0cee0733 |
| U-OBS-12 | 819:c85cda9a8d720cb26fbebc734190b3dfd202594d3bf9e6a9b1349763bcb813c2 | 447:7fb5006f85c7aab32b61fbce9c2f3233230c20bfd9e17440db6d546d5e045878 | 452:72bc0c27b0fe5a051ccfacaf85cc0205a5bfd4ed6aa9d5f298e760a6bf7a3e11 |
| U-OBS-13 | 895:09860302a6f4ddac2704759cff8fa6001587d3a16c18fe4e9b52cd712b3f7c3b | 1019:2517135de4da094d69b6c0d4202ddc0dbac8eac20ddb6eb7f5dd95a71b6b52ed | 1041:37b144d037b13541c35c30c7d62b4a4d11d197d95a46f0569101521fed100efb |
| U-OBS-14 | 893:22f70cd3852191a8689ab89cc871a9a5fa3600f52c467f04457a99b097a07e70 | 1064:985918ed2f2c98b2d10b9f267e0f6f2b0185115062021f2ec537dba27ffc298a | 1089:b75a0f32bf70b76eb16264cad5c385156cc1980ab8d849e7aceafd6c2333f3f7 |
| U-OBS-15 | 857:8a6d34b0ca95ed55679e6764092d607a98d1464d504035518418c85ca8447d80 | 926:dde0f71bda2f85ca2c9176c088de251f6ff86e50af40defdd9c9f9130fe4b178 | 888:7fd261480a6e01223b7c403a95c7fb92e736cbd585eb0dc6c243885beb8c61d8 |
<!-- /m30:pins -->

There are 15 N rows and 15 U rows: 30 manuscripts, 30 positive records
and 30 negative records. Only `N-OBS-07/negative.json` requires `mutation`
in place of `mechanism`. A manuscript must start with `Claim: ` and contain
`Admitted evidence:` and `Interpretation:`. Other headings are not required.

## Observer-context separation

- **Report fiber.** In `same_reports_distinct_models`, take a collision
  `x ≠ y`, `Q x = Q y`. The models `w ↦ (Q w,x)` and `w ↦ (Q w,w)`
  have the same first-coordinate report. The first factors through `Q`.
  A decoder for the second would have to return two different second
  coordinates on one input. With injective `Q`, equal reports instead give
  equal worlds, hence equal values for every latent assignment on that
  fiber. This does not identify latent assignments across different models.
  Source: `N-OBS-01/manuscript.md`.
- **Case A.** The packet consists of `Q w` and the values of the listed
  observations at `w`. Changing only salience leaves the same packet at
  every world. Each supported cell and each decoder criterion stays fixed.
- **Case B.** By `cell_add`, the new cell is the intersection of the old
  cell with equality on the added coordinate. In `caseB` the item is
  fresh, external, and permitted by a rule declared before the event.
  The actual world remains. An old supported world that differs on the
  coordinate drops out, so the inclusion is strict. Without that witness,
  strict shrinkage does not follow. An old decoder can still be used by
  dropping the new coordinate. The four-world instance takes `{w3,w4}`
  to `{w3}`. Source: `U-OBS-01/manuscript.md`.
- **Refusal.** `refused_update` returns `none` for an internal item under
  these external-only terms, a disallowed item, or a rule declared at or
  after the event. Refusal is not a successful update with an empty cell.
- **Certification and action.** On a given report the certification bits
  are standard, admissible evidence and finding. With the other two set,
  clearing any one clears certification. Even with a decoder and all three
  bits set, action still needs a mandate, issuer and scope. Sources:
  `N-OBS-10/manuscript.md` and `N-OBS-12/manuscript.md`.

## Check ownership

`scope_exact` assigns subjects to checks. Lean specifies names, counts and
relations; Rust reads the host bytes. `replay_observer_context.rs` reads edition
fixtures. The Rust source-text guard checks for the edition loop's identifiers
and absence of the literal `attempts/replay`; it is not an audit of transitive
I/O. The papers 009–014 warrant numerals stay at `DER-10525`.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.ReplayObserverContext --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/replay_observer_context_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m30_replay_observer_context
```

## Claim Hygiene Summary

1. **What it supports.** A verified run binds the 90 named byte strings,
   the record roles and the manuscript fields. The semantic Rust tests
   compare the two N-OBS-01 report maps, check the U-OBS-01 positive record's
   before/after evidence collections and salience weights, and evaluate the
   supported world cell of `actual` (`"w3"`) over `worlds`, `report`,
   `evidence_rule`, and `observations` (confirming invariance on Case A and
   strict shrinkage `{"w3", "w4"} -> {"w3"}` under external observation `"o1"`
   while rejecting `"s1"`). Lean supplies conditional statements about the
   separation model, with receipt saved in
   `dag/derivations/cw_migration/evidence/lean_receipts/replay_observer_context_verification.json`.
2. **What it does not support.** A digest match does not establish the
   narrative in a manuscript. The suite does not replay 30 host scripts,
   infer an observer's experience, grant authority, or rerun `DER-10525`.
3. **Narrowest defensible claim.** These are tests of one named copy set,
   two representative attempts, and the declared Lean terms, verified on
   the repository checkout.
4. **Next test needed.** Re-run `validate_derivation_dag.exe` and
   `next_owed.exe --write` after edits; `replay_observer_context.rs` and
   `DER-10525` remain separate.
