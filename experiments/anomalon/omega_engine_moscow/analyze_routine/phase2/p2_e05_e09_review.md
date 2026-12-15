# P2-E05–E09 independent review receipt

AuthorityEffect: None. `w_run_certificate`: false. No wave opened, no archive action, no external research calls, no behavior authorized.

Reviewed original PR #1403 head `707fa603f0e0f59524b2313623deabf37f7b125b`, base `f168677ea4f3c1cbd6b1596b8486a7225ca856b0`, and immutable source snapshot S0 `276b6705a345e82c8777e9afe91464195a54b075`. This review is a custody/triage check, not completion of PHASE2's behavioral review.

## Reconciled counts

| Epic | S0 paths / rows | DUPLICATE | OUT | PORT | CUSTODY |
|---|---:|---:|---:|---:|---:|
| E05 | 133 | 119 | 14 | 0 | 0 |
| E06 | 488 | 463 | 25 | 0 | 0 |
| E07 | 276 | 149 | 125 | 2 | 0 |
| E08 | 505 | 273 | 218 | 2 | 12 |
| E09 | 2416 | 2414 | 2 | 0 | 0 |
| Total | 3818 | 3418 | 384 | 4 | 12 |

All 3,818 rows were parsed; exact source-path sets and byte sizes were compared to the respective nontruncated recursive S0 Git trees. All 3,418 DUPLICATE rows named a survivor whose Git blob ID equals the S0 blob ID in the reviewed head. No mismatch, missing S0 row, duplicate source path, or missing survivor was observed. Required fields and SHA-256 string shape were checked. This is Git object identity and size evidence, not independent recomputation of all 3,818 SHA-256 values from raw blobs.

| Epic | S0 subtree | Survivor subtree at reviewed head |
|---|---|---|
| E05 | `cea1d817a456ca10a2897df2cfc4f33066f95e7f` | `539a7a35ac428065546f89d9c96e9c2c00ec86ee` |
| E06 | `a554fdacead26f8a0fd68c7f2b347f9d350d1c9e` | `bf5d5f82c885415fde51cf83050b0a0ee8c8e940` |
| E07 | `dc6b9d0759ae8a14583168ec89d149ad65662ce8` | `f5e62bb9e5aa58bdf5e88471f69eb08702b7d63a` |
| E08 | `5e0a677c49707ef7d66aad3566994dd0600f9c9c` | `4dc6c6ff881b5523b4447fe84d72484ca3cfb693` |
| E09 | `9f646ac50ec665fd4ba5cdd2dfc58afda8d307e9` | `89181c36d3b97a6879c05199d5e1bbc7ca8c61c5` |

## Repairs

- E05: W-018 reads the task module as a static negative assertion, not as an executed module.
- E09: add the two W-019 static contract dependencies (`claim_hygiene_v1.py` and `claim_hygiene_v1_support.py`), preserving DUPLICATE and the sibling owner. Both historical paths are absent at the reviewed head. W-020's harvest-record dependency and W-022's planar substitution dependency were already named.

## Open review residuals

- The four PORT rows record historical test references, not demonstrated live retinue calls. All four name absent paths; they remain blocked pending a separately named wave. A test-only edge cannot establish runtime reachability.
- OUT is provisional ownership triage, not proof of no caller. The generic sibling-owner explanations do not establish the PHASE2 caller-search obligation (including conditional/dynamic paths).
- Some what fields are first-line snippets rather than semantic descriptions (including frontmatter and JSON opening delimiters). Do not count them as completed semantic reviews. The S0 and survivor bytes are preserved; a later bounded review may refine these fields.
- No current W-018–W-022 test was executed. Historical PASS is not current replay. The W-018 textbook path is absent from both S0 and the reviewed head. No restoration or test rewrite was authorized.
- The historical P2-E00 current_main_delta is not refreshed by this receipt. Future reviews must revalidate affected source/survivor identities against the then-current main.
- Hosted pr-fast run 49505714311 failed in Route (changed files) and Development CI; logs returned BlobNotFound, so base equivalence and failure cause are unestablished. Republication gate not run.

The narrow admissible merge claim is preservation of review records and the two dependency-reference corrections above. This receipt is not an E23 handoff, a completed semantic review, a passing test registry entry, or permission to proceed to E10. No source or test behavior changes.
