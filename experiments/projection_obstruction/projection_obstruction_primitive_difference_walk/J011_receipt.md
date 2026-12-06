# J011 Lean receipt

**AuthorityEffect:** None.
**Not estate close.** Not a rewrite of the estate paper.
**Toolchain:** `leanprover/lean4:v4.32.2` / Lake 5.0.0, from
`lean4/genx/lean-toolchain`.
**Command:** `lake build J011Admitted`
**Working directory:** `C:\Users\a343o\source\repos\CODA\lean4\genx`
**Exit code:** 0.

2026-08-19: **29 jobs**. Closure is B001, B005, B006, B008, Core,
E003–E021, E024, J001, J011 (27 modules). No F001, G030, J004, J007,
J008. `minimal_publication` axioms `{propext, Quot.sound}`.

Earlier: first build (J011 imported J008/J009/J010) 33 jobs and
replayed F001/G030; after dropping those imports, 23 jobs on the
E003–E021 + J001 + J011 closure. That closure started at a supplied
`p`. The PD→`q` modules were added later.

Module:
`lean4/genx/_work_review_queue/grok_pd_night_20260814/J011_minimal_publication.lean`

---

## 1. J011 theorems, axioms, falsifiers

| Theorem | Axioms | Role |
| --- | --- | --- |
| `mini_raw_marks` | none | Bool has two unequal marks; Unit does not |
| `mini_laws_not_automatic` | none | omitting reflexivity remains possible |
| `mini_closure_is_equivalence` | none | the named EqvClosure is an equivalence |
| `pdProj_surjective` | none | for every PrimitiveDifference, the derived class map is surjective |
| `pdProj_eq_iff_zeroRel` | `propext`, `Quot.sound` | for every PrimitiveDifference, class equality recovers ZeroRel |
| `mini_pd_q_identifies` | `propext`, `Quot.sound` | the collapsePD finite witness identifies false and true |
| `mini_pd_q_surjective` | none | finite specialization of the generic class-map surjectivity |
| `mini_pd_q_recovers_zeroRel` | `propext`, `Quot.sound` | finite specialization of the generic recovery equivalence |
| `mini_section_not_unique` | `propext`, `Quot.sound` | a collapse quotient has no uniquely determined section |
| `mini_split_not_from_fiberPD` | none | a fiber residual need not supply split data |
| `canon_minimal` | none | pack flags: quot, factor, four models; F/G/H/I/cohomology/quantum off |
| `mini_quot` | `propext`, `Quot.sound` | fiber classes of `(false,true)` and `(false,false)` agree |
| `mini_factor` | none | selected map factors on toggle-hidden dynamics |
| `mini_factor_iff` | none | selected factorization is exactly fiber preservation |
| `mini_unique_tbar_iff` | `Quot.sound` | unique descended motion on the image is exactly fiber preservation |
| `mini_four` | none | four Bool×Bool models separate the leftover words |
| `spine_is_set_theoretic` | none | J001 pack: no graph / algebra / norm / quantum |
| `inject_f_fails` | none | turn `phaseF` on → not minimal |
| `inject_cohom_fails` | none | turn `cohomology` on → not minimal |
| `inject_q_fails` | none | turn `quantum` on → not minimal |
| `trunk_is_not_physics` | none | a physics tag does not appear |
| `minimal_publication` | `propext`, `Quot.sound` | conjunction of the generic PD→q facts, finite falsifiers/models, canonical clean flags, and each branch-injection failure |

No `sorry`, `admit`, user `axiom`, `Classical.choice`. Punchline axioms
are only `{propext, Quot.sound}`.

E009 and E010 stay in the closure because they are two of the six
leftover predicates (literal invariance, observational Zero), imported
by E021. They are not F/G.

---

## 2. Source hashes

Per-file SHA-256 of the 27 admitted modules lives in
`a003_admitted_closure.json`. That is the A003 hash pin. Do not keep
a second table here. The 23-job concat hash
`5978de790bc0405e6a5c03a2d2e133b95fb8b022d5a08f33720cca65f0ca9373`
was the E003–E021 closure and is withdrawn as the current pin.

Old 23-job table (withdrawn as the pin; kept so a reader can see what
changed):

| File | sha256 | bytes |
| --- | --- | --- |
| `Core.lean` | `e61ea7b64421812ba9e3353ab0b6a2c920be15c4c3bcac6c3a8424005e816179` | 3617 |
| `E003_projection_fiber_primitive_difference.lean` | `1efb2ec8f183dd6f322ea52f445de79712470247c0c6df40e1eb840b154238d5` | 5279 |
| `E004_split_retraction.lean` | `ec0627958900ece4b043df114c22b565bf9936136dd5b076031420de2aa9f7bd` | 4930 |
| `E005_fiber_quotient_equivalence.lean` | `3b7ceaa9f8dbddf2d67444ae74803e0cf6fca8decd5d396cc7b34e90ee315c1b` | 5901 |
| `E006_induced_idempotent.lean` | `9fce3e173e199a738c1b9f428ca1c2527480118dde5dfeb293169495aea9165a` | 6811 |
| `E007_ambient_dynamics.lean` | `ffb0e74d3ebfced25f5ca323429426346163e402758d5c7b5c4e8ba9e0e02b34` | 4108 |
| `E008_projection_escape_residual.lean` | `33ab94af27f9da364883ac4f38ca3d3df8418c1d5253084424a4a1172ac4a614` | 6058 |
| `E009_literal_invariance.lean` | `46336a24b531eefd1351f3e578952dfdf7a91cc6751fde043132509f698c37d9` | 5917 |
| `E010_observational_invariance.lean` | `bc0e504d31b342a4e03d3e67f57ceabdb596c5d785e2329eb4cd259fe49c02f4` | 9048 |
| `E011_fiber_dynamics_congruence.lean` | `706ffa7768bf30cacb58d571f2b2084b9a04cd8340ffc4328894a4423a9c5c03` | 8793 |
| `E012_unique_descended_dynamics.lean` | `85e911b1b4e1508145f5aa801db8d8c199dc059728e2a2d3c924ce0b90b7e62b` | 7469 |
| `E013_selected_projected_map.lean` | `ee112eb3e995eb094257738c884b6b3d63507cf5918ccd5cd58871f59b0b0f72` | 4056 |
| `E014_descent_agreement.lean` | `8f2885157a63f698f238de2a7a63d6334e3aae168336ed108f2ca064764eafee` | 6340 |
| `E015_ambient_monoid_action.lean` | `565db9e71845fd741cf1254c80194e7d5f46eb82830e4c8f69a942883b9b1a85` | 6893 |
| `E016_semigroup_defect.lean` | `1f9484ec0869e42311fab3a74e0358ee26c54a5cf61b813b6d612b9730ca2e2e` | 6554 |
| `E017_escape_with_exact_descent.lean` | `3d86ff21f1ed829d3c8522c5d28b563d4f039efa8b50f01838ba345a0c6a8ed7` | 4543 |
| `E018_descent_failure_without_escape.lean` | `ee3b37bfa6ea3bc3bd8ccab752abeb8622bbb6df3bb4bd16cc123cc46ee616da` | 4502 |
| `E019_motion_without_escape.lean` | `ea67c19d77db348e0d24c4c02a52d30951a27182f5ed582a58adc1213a2cae1e` | 3736 |
| `E020_hidden_state_semigroup_defect.lean` | `30f420fabaa143a71204e2d3e3e2b95b20aa4701907997f8cda2834b13e956ea` | 4442 |
| `E021_projection_nonconflation.lean` | `2890c46bdaac90d3ff478f21b679b9a8587278e030cd3218d29d1a6e056ac83c` | 17124 |
| `J001_set_theoretic_spine.lean` | `8015f5dee1c1871a3c9bb7645b7c209e0ab64f0077287fef895201db159c997e` | 7526 |
| `J011_minimal_publication.lean` | `9f16862af1bee6441cd134410e4cbfa92a14a617c4b6ab538e24b477b5b10f80` | 5709 |
| **concat in this order** | `5978de790bc0405e6a5c03a2d2e133b95fb8b022d5a08f33720cca65f0ca9373` | |

---

## 3. What this receipt is not

- Not a hash of the estate paper.
- Not a proof that the estate abstract states the trunk.
- Not A003. Fable’s.
- Not estate J011 close.
