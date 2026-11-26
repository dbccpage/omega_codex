# Reader D — computation partition

Source paths in this digest are intake names. [source_pin_manifest.json](source_pin_manifest.json) maps each name to commit `9a4cf3ec08b886775fef538e391a5ba0bdb8350e`, or records that the name is absent from that tree.


### experiments/z_jhc/dag_derivations/29_computation/tfq_1310_comp_c7_encoded_instance_reduction.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1310_comp_c7_encoded_instance_reduction.md` pinned at [dag/derivations/29_computation/tfq_1310_comp_c7_encoded_instance_reduction.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1310_comp_c7_encoded_instance_reduction.md)
- statement: If the mark type has a Primcodable structure and `startWord` is computable, the normal-form reachability problem on words of the fixed regime is not a computable predicate. The standing claim is the implication: a Primcodable instance on `Sym G1 (TM1to0.Λ' M1)` and `Computable startWord` yield that the word predicate for `Rules M0` is not `ComputablePred`.
- scope: The antecedent is not constructed in this module. The replay certifies the implication only; printed axioms are `propext`, `Classical.choice`, and `Quot.sound`. It does not construct the named operational antecedents.
- depends_on: parent [TFQ-1309](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1309_comp_c7_nf_reach_undecidable.md); admitted structural import `Primcodable` structure on the mark type and `Computable startWord` (open lemma `startWord_computable`); Lean `reach_problem_not_computable`, `encoded_instance_reduction`
- gap: Status stays `CONDITIONAL` because the Primcodable instance and `Computable startWord` have not been constructed.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1311_comp_c7_fixed_target_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1311_comp_c7_fixed_target_open.md` pinned at [dag/derivations/29_computation/tfq_1311_comp_c7_fixed_target_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1311_comp_c7_fixed_target_open.md)
- statement: "Adding erasing rules so that every halting word reduces to one fixed word should make Reach to that fixed word undecidable; this is not proved here." The recorded steps erase `[1, 0]` and `[2, 0]` to the fixed word `[0]`.
- scope: It does not treat the extended rule set `R0` prime, and it does not prove that Reach to the fixed word is undecidable.
- depends_on: parent [TFQ-1309](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1309_comp_c7_nf_reach_undecidable.md); see also `COMP-C7-ENCODED-INSTANCE-REDUCTION`
- gap: Still open: Reach of the extended rule set `R0` prime from `startWord x` to one fixed target word exactly when `univFun x` is defined.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1312_comp_c8_binary_coding.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1312_comp_c8_binary_coding.md` pinned at [dag/derivations/29_computation/tfq_1312_comp_c8_binary_coding.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1312_comp_c8_binary_coding.md)
- statement: For any finite alphabet, the letter-by-letter fixed-width binary code of width `clog 2 |alphabet| + 1` is an injective monoid homomorphism on words with the explicit decoder `decodeWord` (`decode_encode`), and the same holds with the two separated marks as the target alphabet.
- scope: "A code is not an isomorphism of free monoids; no claim that a machine over the coded alphabet simulates a machine over the original (Mathlib TM1to1 is not used)."
- depends_on: parent [TFQ-1284](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1284_comp_c1_canonical_separated_alphabet.md); prerequisite `PG-FREE-MONOID-NONISO`; see also `AUTH-DTM1-TOKEN-CODE-ROUNDTRIP`, `AUTHF-DTM1-ROUNDTRIP`
- gap: Nothing further is claimed inside the proved coding theorems; simulation of a machine over the original alphabet, and an isomorphism of free monoids, are explicitly not obtained.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1313_comp_c8_minimality_fence.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1313_comp_c8_minimality_fence.md` pinned at [dag/derivations/29_computation/tfq_1313_comp_c8_minimality_fence.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1313_comp_c8_minimality_fence.md)
- statement: Two separated marks code the words of any finite alphabet and a blank is a third symbol, but "minimality of the composite machine M0 is not claimed and no smallest general-purpose machine is claimed; small-machine records are literature only." The campaign records mark A as 1, mark B as 2, the blank as 0, and the one word followed by one blank cell as the list `1, 2, 0`.
- scope: It does not claim that composite machine `M0` is, or is not, a smallest general-purpose machine. Small-machine records stay literature only. The letter-by-letter code stays on `COMP-C8-BINARY-CODING`.
- depends_on: parent [TFQ-1312](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1312_comp_c8_binary_coding.md); prerequisite `COMP-C6-FINITE-MARKS`; see also `COMP-C8-BINARY-CODING`
- gap: Simulation of a machine over a coded alphabet by a machine over the two marks and a blank stays open, and it is required before any minimality sentence. A sentence that composite machine `M0` is not a smallest general-purpose machine also stays open.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1314_qcv_question_self_limiting_repair.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1314_qcv_question_self_limiting_repair.md` pinned at [dag/derivations/29_computation/tfq_1314_qcv_question_self_limiting_repair.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1314_qcv_question_self_limiting_repair.md)
- statement: "Every step of a noisy quantum computation, syndrome extraction and repair included, adds residual, and repair consumes capacity while adding residual of its own"; the question is whether reliable completion is a self-referential no-go or a threshold condition that holds only under named resource assumptions (fresh supply, net-efficient repair, bounded overhead growth, physical error below threshold).
- scope: The finite model is said to answer the question as a threshold condition on `QCV-Q1` to `QCV-Q6`. "Whether any physical system meets the named assumptions is not derived and no verdict on physical viability is given."
- depends_on: parent [TFQ-0269](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/13_finite_qm_information/tfq_0269_threshold_theorems_read_as_repair_capacity_certificates.md); prerequisites `DS-QM102-SYNDROME-CAPACITY-BOUND`, `DS-QM061-BUILDABILITY-SET-S`; see also `MAJ-OPEN-LIEB-ROBINSON-LOCALITY`, `MAJ-SURFACE-SHADOW-FENCE`, `DS-QM103-SHOW-THE-PACKET-PROTOCOL`
- gap: This is a question node: no Lean declaration states it. Physical satisfaction of the named resource assumptions, and any verdict on physical viability, remain underived.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md` pinned at [dag/derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md)
- statement: Defines the backlog `q(t+1) = max(0, q(t) + lam + g*mu - mu)` in units of the `Phi_1` repair cost, where `lam` is residual generated per round by the computation, `mu = kappa*r` is the repair rate from `r` fresh ancillas per round at `kappa` units each, and `g` is residual generated per unit of repair. With `g = 0` this is the `DS-QM101` queue; a distance-three level with `a` fault locations has constant `c = a(a-1)/2`.
- scope: "`lam`, `g`, `kappa` and `r` are declared inputs; no value is derived or measured for any code, and `Phi_1` of a residual is not computed here." No theorem is claimed by this record.
- depends_on: parent [TFQ-1314](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1314_qcv_question_self_limiting_repair.md); admitted declared rates `lam`, `g`, `kappa`, and `r`; prerequisites `DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE`, `L1-WDP-WINDOW-PHI1-GAMMA2`, `DS-QM061-BUILDABILITY-SET-S`
- gap: The four rates stay declared inputs. No code is assigned a measured value, and `Phi_1` of a residual is not computed.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1316_qcv_net_rate_backlog_dichotomy.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1316_qcv_net_rate_backlog_dichotomy.md` pinned at [dag/derivations/29_computation/tfq_1316_qcv_net_rate_backlog_dichotomy.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1316_qcv_net_rate_backlog_dichotomy.md)
- statement: In the `QCV-Q1` model with `q0 >= 0`, the backlog is bounded iff `lam <= (1-g)*mu`. For `g >= 1` and `lam > 0` no `mu >= 0` bounds it; for `g < 1` and `mu = kappa*r` with `kappa > 0`, it is bounded iff `r >= lam/((1-g)*kappa)`; with `r = 0` and `lam > 0` it equals `q0 + t*lam`.
- scope: "A statement inside the declared model; it does not say any code has `g < 1` or that any supply `r` is available."
- depends_on: parent [TFQ-1315](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md); see also `DS-QM061-BUILDABILITY-SET-S`
- gap: The dichotomy does not show that any code has `g < 1`, and it does not show that any fresh supply `r` is available.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1317_qcv_repair_needed_but_costly.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1317_qcv_repair_needed_but_costly.md` pinned at [dag/derivations/29_computation/tfq_1317_qcv_repair_needed_but_costly.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1317_qcv_repair_needed_but_costly.md)
- statement: The union-bound recurrence `p(k+1) = a*p(k)` with `a >= 1` and `p(0) > 0` does not tend to zero. For `2 <= a <= b` fault locations, the certified threshold `1/pairCount(b)` is at most `1/pairCount(a)`.
- scope: "The location counts are declared; nothing here says how many repair locations a physical code needs."
- depends_on: parent [TFQ-1315](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md)
- gap: How many repair locations a physical code needs is not stated. The cited declarations use only `propext`, `Classical.choice`, and `Quot.sound`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1318_qcv_import_threshold_theorem.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1318_qcv_import_threshold_theorem.md` pinned at [dag/derivations/29_computation/tfq_1318_qcv_import_threshold_theorem.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1318_qcv_import_threshold_theorem.md)
- statement: The fault-tolerance threshold theorems (Shor 1996; Aharonov and Ben-Or 1997; Kitaev 1997; Knill, Laflamme and Zurek 1998; Aliferis, Gottesman and Preskill 2006) "are cited under each theorem's own noise, locality and overhead hypotheses; they are not re-proved."
- scope: "This integer orbit does not state those theorems, supplies no noise model, and identifies no code constant." The rational concatenation recurrence and its dichotomy stay on the concatenation-threshold record.
- depends_on: parent [TFQ-0269](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/13_finite_qm_information/tfq_0269_threshold_theorems_read_as_repair_capacity_certificates.md); admitted import of threshold theorems for concatenated codes under their stated noise models; see also `TFQ-0152`, `TFQ-0048`
- gap: The literature theorems remain an imported citation. The local witness is only closed integer equalities (`t_spec`, `step_zero` through `scale_one`) with empty printed axiom lists.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md` pinned at [dag/derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md)
- statement: For the recurrence `p(k+1) = c*p(k)^2` over `Q`, `c*p(k) = (c*p(0))^(2^k)`. For `c > 0` and `p(0) >= 0`: if `c*p(0) < 1` then `p(k)` tends to zero, with `c*p(k) <= (c*p(0))^(k+1)` and, for `c*p(0) <= 1/2`, `p(k) <= (1/2)^(2^k)/c`; if `c*p(0) = 1` then `p(k) = 1/c` for all `k`; if `c*p(0) > 1` then `p(k)` diverges; so `p(k)` tends to zero iff `p(0) < 1/c`.
- scope: "The recurrence is the hypothesis; no noise model is shown to obey it and no constant `c` is computed for any code."
- depends_on: parent [TFQ-1315](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md); prerequisite `QCV-IMPORT-THRESHOLD-THEOREM`
- gap: No noise model is shown to obey `p(k+1) = c*p(k)^2`, and no constant `c` is computed for any code.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1320_qcv_overhead_growth_criterion.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1320_qcv_overhead_growth_criterion.md` pinned at [dag/derivations/29_computation/tfq_1320_qcv_overhead_growth_criterion.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1320_qcv_overhead_growth_criterion.md)
- statement: For `p(k+1) = c(k)*p(k)^2` with `c(k) >= 0`, `p(k) = p(0)^(2^k)*amp(k)` with `amp(0) = 1` and `amp(k+1) = c(k)*amp(k)^2`, and some `p(0) > 0` has `p(k)` tending to zero iff some `M > 0` has `amp(k) <= M^(2^k)` for all `k`. The criterion holds for `c(k) <= C`, for `c(k) <= A*B^(k+1)` with `A, B >= 1`, for `c(k) = (k+1)^2`, and for `c(k) <= a*b^N(k)` with `N(k+1) <= s*N(k)` and `s < 2`; it fails for `c(k) >= a*b^(2^k)` with `a > 0`, `b > 1`, and for `c(k) >= a*b^N(k)` with `2^k <= N(k)` and `b > 1`, where no positive `p(0)` has `p(k)` tending to zero.
- scope: "The families are exact illustrations of the criterion, not claims that any physical overhead has such a form; correlated-noise strength as an exponential of block size is a declared toy."
- depends_on: parent [TFQ-1319](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1319_qcv_concatenation_threshold_dichotomy.md); see also `MAJ-OPEN-LIEB-ROBINSON-LOCALITY`
- gap: No physical overhead is shown to have one of these forms. The double-exponential and block-exponential families are declared toys of the criterion, not a noise model.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1321_qcv_import_noisy_reversible_limits.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1321_qcv_import_noisy_reversible_limits.md` pinned at [dag/derivations/29_computation/tfq_1321_qcv_import_noisy_reversible_limits.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1321_qcv_import_noisy_reversible_limits.md)
- statement: Aharonov, Ben-Or, Impagliazzo and Nisan (1996) "show that noisy reversible or quantum computation with no supply of fresh low-entropy bits cannot preserve its input beyond a short depth; the result is cited, not re-proved or imported as a proof here."
- scope: The citation stays under that paper's own noise and depth hypotheses. "These four integer pairs are not that theorem. They are not a trace norm, not a depolarizing channel, and not an independent per-qubit noise model." The history-distance product for global depolarizing noise stays on the noisy-history record.
- depends_on: parent [TFQ-0269](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/13_finite_qm_information/tfq_0269_threshold_theorems_read_as_repair_capacity_certificates.md); admitted import of the ABIN limitation theorem for noisy reversible computation without a fresh supply
- gap: The literature limitation remains an imported citation. The local witness is closed integer equalities for recurrences, pairs at steps 0 through 3, three strict comparisons, and zero-addend agreement, each with an empty printed axiom list.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1322_qcv_noisy_history_trace_distance_decay.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1322_qcv_noisy_history_trace_distance_decay.md` pinned at [dag/derivations/29_computation/tfq_1322_qcv_noisy_history_trace_distance_decay.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1322_qcv_noisy_history_trace_distance_decay.md)
- statement: For complex matrices of any size `d` and the variational trace norm `tn(X) = sup` over unitaries `U` of `|tr(UX)|`, the global depolarizing channel satisfies `tn(Delta_p(rho) - Delta_p(sigma)) = (1-p)*tn(rho - sigma)` for equal-trace `rho`, `sigma` and `p <= 1`. Along any history of unitaries `V(i)` with depolarizing rates `p(i)` in `[0,1]`, `tn(run rho - run sigma) = (product of (1-p(i)))*tn(rho - sigma)`, at most `(1-p)^t*tn(rho - sigma)` when every `p(i) >= p`, and `(1-p)^t <= 1/(1+p*t)`.
- scope: The trace norm is the variational form, "whose equality with the sum of singular values is cited"; the noise is global depolarizing with a declared rate per step, "not independent per-qubit noise", and the statement is about histories without fresh resets.
- depends_on: parent [TFQ-1315](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1315_qcv_self_obstruction_model.md); admitted imports that the variational trace norm equals the Schatten-1 norm (Ky Fan, cited) and that global depolarizing noise has a declared rate after every step; prerequisite `QCV-IMPORT-NOISY-REVERSIBLE-LIMITS`; see also `QCV-FRESH-MARK-SUPPLY-BRIDGE`
- gap: Equality of the variational form with the sum of singular values is cited, not proved here. Independent per-qubit noise and histories with fresh resets are outside the statement.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1323_qcv_qubit_bloch_decay_exact.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1323_qcv_qubit_bloch_decay_exact.md` pinned at [dag/derivations/29_computation/tfq_1323_qcv_qubit_bloch_decay_exact.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1323_qcv_qubit_bloch_decay_exact.md)
- statement: For rational Bloch vectors, noisy steps `r -> (1-p)*R*r` with rational rotations `R` (`R^T R = 1`) give `sqDist(run r, run s) = (product of (1-p(i))^2)*sqDist(r, s)`, at most `((1-p)^2)^t*sqDist(r, s)` when every `p(i)` is in `[p,1]`. And `(v.sigma)^2 = (v.v)*1` over the complex numbers, so the difference of two qubit states has both singular values `|r-s|/2`.
- scope: "The identification of the qubit trace norm with the Bloch distance uses the cited eigenvalue fact; Python and Rust replays are exact on declared instances only."
- depends_on: parent [TFQ-1322](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1322_qcv_noisy_history_trace_distance_decay.md); admitted import that the trace norm of a Hermitian matrix is the sum of absolute eigenvalues (cited)
- gap: The eigenvalue fact that identifies the qubit trace norm with the Bloch distance is cited. Replays do not extend past declared instances.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1324_qcv_conditional_viability_certificate.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1324_qcv_conditional_viability_certificate.md` pinned at [dag/derivations/29_computation/tfq_1324_qcv_conditional_viability_certificate.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1324_qcv_conditional_viability_certificate.md)
- statement: If the initial backlog `q0` is nonnegative, `g < 1`, `kappa > 0`, `r` is at least `lam/((1-g)*kappa)`, `c(k) <= C` for every natural number `k`, `p(k) >= 0`, `max(C,1)*p(0) < 1`, and `p(k+1) <= c(k)*p(k)^2` whenever `BacklogBounded lam g (kappa*r) q0` holds, then that backlog predicate holds and for every rational `L >= 0` and every `epsilon > 0` some level `k` has `L*p(k) <= epsilon`. If also `max(C,1)*p(0) <= 1/2`, then every natural number `k` with `L <= epsilon*max(C,1)*2^(2^k)` has `L*p(k) <= epsilon`.
- scope: "The recurrence, the supply bound, and the overhead bound are hypotheses of the implication. A device, a noise process, and a classical decoder are outside this implication. A negative initial backlog is outside the checked slice."
- depends_on: parent [TFQ-1320](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1320_qcv_overhead_growth_criterion.md); admitted imports of the noise recurrence when repair keeps up, fresh ancillas at rate `r`, classical control and decoding fast enough for the syndrome, and level-bounded overhead `c(k) <= C`; prerequisites `QCV-NET-RATE-BACKLOG-DICHOTOMY`, `QCV-NOISY-HISTORY-TRACE-DISTANCE-DECAY`; see also `DS-QM101-THRESHOLD-AS-CONDITIONAL-REPAIR-CERTIFICATE`
- gap: Status stays `CONDITIONAL` because the named operational antecedents have not been constructed; the replay certifies the implication only. A device, a noise process, a classical decoder, and a negative initial backlog stay outside.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1325_qcv_viability_needs_all_requirements.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1325_qcv_viability_needs_all_requirements.md` pinned at [dag/derivations/29_computation/tfq_1325_qcv_viability_needs_all_requirements.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1325_qcv_viability_needs_all_requirements.md)
- statement: For `g < 1`, `kappa > 0` and `c(k) >= 0`, the backlog is bounded and some positive physical rate has `p(k)` tending to zero iff `r >= lam/((1-g)*kappa)` and some `M > 0` has `amp(k) <= M^(2^k)`. With no supply the backlog is unbounded; with `g >= 1` it is unbounded for every supply; a tight profile `p(k+1) >= c(k)*p(k)^2` with `c(k) >= a*b^(2^k)`, `b > 1`, and `p(0) > 0` does not tend to zero.
- scope: "A statement about the declared model: a failed requirement shows the certificate is empty, not that a physical machine fails."
- depends_on: parent [TFQ-1324](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1324_qcv_conditional_viability_certificate.md); rewrites through `fresh_supply_threshold` and `threshold_region_iff`
- gap: An empty certificate is not a physical failure. The file does not show that any machine meets, or fails, the fresh-supply and bounded-overhead requirements.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1326_qcv_physical_satisfiability_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1326_qcv_physical_satisfiability_open.md` pinned at [dag/derivations/29_computation/tfq_1326_qcv_physical_satisfiability_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1326_qcv_physical_satisfiability_open.md)
- statement: "Whether any physical system has noise obeying the recurrence with level-bounded overhead, a fresh ancilla supply at rate `r >= lam/((1-g)*kappa)` and fast classical control is not established here, in either direction"; the rate comparison `mu_repair >= lambda_proj` at scale stays open.
- scope: "No claim about physical viability is made." Neither satisfaction nor failure of the conditional viability hypotheses is established.
- depends_on: parent [TFQ-1324](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1324_qcv_conditional_viability_certificate.md); prerequisites `MAJ-OPEN-LIEB-ROBINSON-LOCALITY`, `DS-QM103-SHOW-THE-PACKET-PROTOCOL`; see also `MAJ-SURFACE-SHADOW-FENCE`
- gap: "A named packet (code family, noise hypothesis, repair capacity, residual quotient) and a locality bound would be needed before any verdict." An open record: no declaration states or discharges it.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1327_qcv_fresh_mark_supply_bridge.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1327_qcv_fresh_mark_supply_bridge.md` pinned at [dag/derivations/29_computation/tfq_1327_qcv_fresh_mark_supply_bridge.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1327_qcv_fresh_mark_supply_bridge.md)
- statement: A fresh-mark supply is a stream of distinguished marks each usable once. A process consuming at least `rmin > 0` marks per round completes at most `B/rmin` rounds from a total supply `B`, and a positive per-round consumption exhausts every finite supply. Reliable quantum computation of unbounded length (`QCV-Q1B`, `QCV-Q4`) and Turing-complete computation in the parallel UTM branch are each said to need such an unbounded supply.
- scope: "A bridge definition only: no common theorem is proved, no map between the entropy-sink supply and the blank-tape supply of the UTM branch is defined, and that branch is not part of this checkout." `rounds_le_budget` and `budget_exhausted` "do not state the UTM-branch claim."
- depends_on: parent [TFQ-1322](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1322_qcv_noisy_history_trace_distance_decay.md); prerequisite `QCV-NET-RATE-BACKLOG-DICHOTOMY`; see also `COMP-C4-UNBOUNDED-SUPPLY-IMPORT`, `COMP-C4-SUPPLY-GROWTH`; external branch `comp-utm` is cited as not in this checkout
- gap: No common theorem and no map between the entropy-sink supply and the blank-tape supply. The UTM branch is outside this checkout, and the arithmetic bounds do not state its claim.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1328_auth_tc0_tape_control_typing.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1328_auth_tc0_tape_control_typing.md` pinned at [dag/derivations/29_computation/tfq_1328_auth_tc0_tape_control_typing.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1328_auth_tc0_tape_control_typing.md)
- statement: On the fixed carrier of two halting presentations that differ only in the scanned cell (blank or marked), a control-only report does not determine the supplied content contract, an unread report does not determine it either, one read token admits two supplied semantic adapters, and one halt outcome admits two supplied terminal policies.
- scope: The content contract "is chosen to separate the two presentations, so the result exhibits a split fiber and does not derive one." Two declarations are `rfl` on definitions chosen to differ, so they "show that alternatives exist and say nothing about a standard Turing machine."
- depends_on: parent [TFQ-0433](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0433_contexts_plugging_profiles.md); admitted supplied content contract, supplied semantic adapters, and supplied terminal policies; prerequisites `PGW-PRESENTATION-NOT-EXPRESSIVE-LIFT`, `PG-HISTORY-REPORT-CRITERION`; see also `PGW-PREGENESIS-GRAMMAR`, `PGW-ABSENCE-OF-RULE-NOT-IDENTIFICATION`, `AUTHF-TAPE-CONTROL-REPORTS`
- gap: The same four facts for a general tape alphabet and head position are not stated. Status is to be raised only with the ported module in place. The positive alternatives are chosen definitions, not a standard Turing-machine result.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1329_auth_tc2_finite_transition_contract.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1329_auth_tc2_finite_transition_contract.md` pinned at [dag/derivations/29_computation/tfq_1329_auth_tc2_finite_transition_contract.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1329_auth_tc2_finite_transition_contract.md)
- statement: In a table over the four configurations running-blank, running-marked, halted-blank and halted-marked that exposes advance, stay and halt, the supplied clean-terminal contract is preserved, the supplied marked-cell contract fails from running-marked, the identity report is adequate for the marked-cell contract, and the control-only report is not.
- scope: "The source calls it a finite table result, not a Turing-machine theorem." The identity report is adequate for every contract, and `full_configuration_report_admits_marked_cell_decider` returns the contract function itself, "so the positive side carries no content."
- depends_on: parent [TFQ-1328](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1328_auth_tc0_tape_control_typing.md); admitted supplied clean-terminal contract and supplied marked-cell contract; see also `PG-GEN-NO-RETURN`, `PG-GEN-ONGOING-OBSTRUCTION`, `AUTHF-TRANSITION-INVARIANTS`
- gap: The enumerated carrier is not yet an actual tape and head, and the contracts "were written to produce the countertrace" rather than stated independently of the table.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1330_auth_dtm0_finite_rule_machine.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1330_auth_dtm0_finite_rule_machine.md` pinned at [dag/derivations/29_computation/tfq_1330_auth_dtm0_finite_rule_machine.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1330_auth_dtm0_finite_rule_machine.md)
- statement: A machine is a designated halt state with an ordered finite rule list over natural-number states, the symbols blank and marked, and the moves left, right and stay. A step returns halted exactly when the state is the halt state, stuck when no rule matches, and otherwise applies the first matching rule. `execute` iterates at most the given fuel and returns halted, stuck or fuel exhausted with the last configuration.
- scope: "No universality, extensional property or reduction is established here." The declarations "state the semantics and three outcomes rather than a property of all machines." Tapes are functions from the integers to symbols, including infinite support, and state labels have no finiteness bound.
- depends_on: parent [TFQ-1329](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1329_auth_tc2_finite_transition_contract.md); admitted tape as a function from the integers, natural-number state labels, and first-match lookup as the determinism convention; prerequisite `PG-GEN-REWRITING-COMMUTATION`; see also `PGW-NO-TRANSITION-QUIESCENCE`, `PGW-CONTEXTS-PLUGGING-PROFILES`, `AUTHF-DTM0-RULE-MACHINE`, `COMP-C5-TM0-STEP-SIMULATION`; comparison target Mathlib `Turing.TM0.Machine` is cited as not checked at v4.35.0
- gap: Relating the model to Mathlib `Turing.TM0` stays open: restrict initial tapes to finite support, split write-and-move rules into two steps, merge halted with stuck, then prove step simulation. Status is "proved; partial carrier only."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1331_auth_fuel_exhaustion_typed_stop.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1331_auth_fuel_exhaustion_typed_stop.md` pinned at [dag/derivations/29_computation/tfq_1331_auth_fuel_exhaustion_typed_stop.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1331_auth_fuel_exhaustion_typed_stop.md)
- statement: A bounded evaluator has three terminal outcomes, halted, stuck and fuel exhausted. "The fuel-exhausted outcome records only that the budget ended and is never read as divergence," and a looping fixture exhausts a budget of one step without any claim about whether it halts.
- scope: The Lean statement is an `rfl` evaluation at fuel one and "says nothing about whether the looping machine halts, so it supports the distinction between outcomes and not a halting result."
- depends_on: parent [TFQ-0501](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0501_runs_past_declared_bounds.md); prerequisite `AUTH-DTM0-FINITE-RULE-MACHINE`; see also `PGW-ALPHA-LICENSE-BINDING-M1-M8`, `COMP-C3-VERDICT-SOUND`
- gap: The same three-way typing is not yet applied to the declared-bound runs of the Genesis continuation. A run stopped at the guard or the bound "stays unresolved, neither closed nor diverging, until a longer run or a proof decides it."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1332_auth_dtm1_token_code_roundtrip.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1332_auth_dtm1_token_code_roundtrip.md` pinned at [dag/derivations/29_computation/tfq_1332_auth_dtm1_token_code_roundtrip.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1332_auth_dtm1_token_code_roundtrip.md)
- statement: For every finite-rule machine, decoding the token list that encodes it (the halt-state token followed by five-token frames of state, scanned tag, next state, written tag and move tag) returns that machine. The all-consuming decoder returns none on the empty list, a truncated frame, an invalid symbol tag and an invalid move tag in the four named fixtures.
- scope: "No converse (encoding after decoding), no source-byte format, no configuration or input encoding and no agreement between parsed code and execution is established." Status is "proved; partial carrier only."
- depends_on: parent [TFQ-1330](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1330_auth_dtm0_finite_rule_machine.md); prerequisite `PG-FREE-MONOID-NONISO`; see also `PGW-PREGENESIS-GRAMMAR`, `PGW-MSSN-ALPHABET-DECLARATIONS`, `AUTHF-DTM1-ROUNDTRIP`, `COMP-C8-BINARY-CODING`
- gap: The token alphabet is the natural numbers, so passing to the two-symbol tape alphabet still needs a prefix-code argument, "since free monoids on alphabets of different sizes are not isomorphic."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1333_auth_dtm2_input_request_planned.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1333_auth_dtm2_input_request_planned.md` pinned at [dag/derivations/29_computation/tfq_1333_auth_dtm2_input_request_planned.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1333_auth_dtm2_input_request_planned.md)
- statement: The update packet plans a request code made of a fuel token, a machine-code length, one machine segment and an input word, whose code-level evaluator decodes the request and calls the bounded evaluator on the declared initial input, with seven named target theorems. The campaign records one closed request list `1, 2, 1, 7, 3, 4` and one list that begins with `0` rather than the header tag.
- scope: "No custody reading and no authorization reading are in this record." The source is "planned in a producer-side update packet; absent from ledger, proof program, goals and Lean" beyond the two recorded lists.
- depends_on: parent [TFQ-1332](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1332_auth_dtm1_token_code_roundtrip.md); see also `AUTHF-DTM0-SIMULATION-OPEN`, `COMP-C5-CLOSURES-HALTING`
- gap: An encoder and decoder for a request other than this closed list, the remaining named targets, result-level agreement with a bounded evaluator, configuration snapshots, and step-by-step trace agreement stay open.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1334_auth_g5a_class_relative_transport.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1334_auth_g5a_class_relative_transport.md` pinned at [dag/derivations/29_computation/tfq_1334_auth_g5a_class_relative_transport.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1334_auth_g5a_class_relative_transport.md)
- statement: If a map from a source predicate into proposal validity preserves the predicate exactly, and the allowed proposal deciders are closed under precomposition with that map, then a source predicate with no allowed total decider gives a proposal predicate with no allowed total decider.
- scope: "The declaration is the contrapositive of function composition and carries no computability content until the classes are instantiated." It does not instantiate `ComputablePred`, take the halting problem as the source, or prove closure under the reduction.
- depends_on: parent [TFQ-0330](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/04_authorization/tfq_0330_terminalize_only_as_authorized_rejected_unresolved_refused_or_not_admitted_and_do.md); admitted `allowedHard` and `allowedProposal` as arbitrary predicates on Bool-valued functions; see also `PGW-CONTEXT-DECISION-PROCEDURE`, `AUTHF-CLASS-RELATIVE-TRANSPORT`, `COMP-C7-NF-REACH-UNDECIDABLE`; Mathlib `computable_of_manyOneReducible` is cited as a comparison target not checked at v4.35.0
- gap: Instantiating the allowed classes with `ComputablePred` on a code type, taking the halting problem as the source predicate, and proving closure under the reduction are all still required; "the declaration supplies none of the three."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1335_auth_g5c_terminalization_consequence.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1335_auth_g5c_terminalization_consequence.md` pinned at [dag/derivations/29_computation/tfq_1335_auth_g5c_terminalization_consequence.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1335_auth_g5c_terminalization_consequence.md)
- statement: Given an allowed class with no total decider for a validity predicate, no terminalizer whose authorized bit lies in the class is both acceptance-sound and acceptance-complete, and none is acceptance-sound, rejection-sound and never unresolved. A two-valued Boolean fixture is closed, sound and complete.
- scope: "The result does not say that every terminalizer must return unresolved, and it uses three terminal values where TFQ-0330 names five." The Boolean fixture "holds because its predicate has a total decider, so it fences the result and does not extend it."
- depends_on: parent [TFQ-0330](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/04_authorization/tfq_0330_terminalize_only_as_authorized_rejected_unresolved_refused_or_not_admitted_and_do.md); admitted `NoTotalDecider` premise for the declared class and class membership of the acceptance bit; prerequisites `AUTH-G5A-CLASS-RELATIVE-TRANSPORT`, `PGW-GENESIS-FREEZE-ENDPOINT-LEDGER`; see also `PGW-GENESIS-THREE-AXIS-VERDICT`, `COMP-C3-VERDICT-SOUND`, `AUTHF-TERMINAL-CLOSED-TWO-SIDED`
- gap: "The no-total-decider premise and the class membership of the acceptance bit are hypotheses that no program carrier supplies yet."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1336_auth_g5b_carrier_admission_gate.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1336_auth_g5b_carrier_admission_gate.md` pinned at [dag/derivations/29_computation/tfq_1336_auth_g5b_carrier_admission_gate.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1336_auth_g5b_carrier_admission_gate.md)
- statement: "A program carrier is admitted for a global undecidability claim only when syntax and encodings, execution semantics, a universality witness, an extensional property, positive and negative nontriviality witnesses, an effective reduction, the split between adequacy and authorization, and replay closure are all frozen in one record."
- scope: The gate is a definition whose fulfilment is open, "and the source explicitly selects no carrier." It does not close any of the eight fields.
- depends_on: parent [TFQ-1332](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1332_auth_dtm1_token_code_roundtrip.md); prerequisite `AUTH-G5A-CLASS-RELATIVE-TRANSPORT`; see also `PGW-CONTEXT-DECISION-PROCEDURE`, `AUTHF-CARRIER-ADMISSION-GATE`
- gap: "None of the eight fields is closed by the source: DTM0 and DTM1 are partial on syntax, execution and replay only, and the candidate inventory records admission as open." No Lean declaration is named.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1337_auth_rice_theorem_import.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1337_auth_rice_theorem_import.md` pinned at [dag/derivations/29_computation/tfq_1337_auth_rice_theorem_import.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1337_auth_rice_theorem_import.md)
- statement: "No total computable procedure is sound and complete for a nontrivial extensional property of the programs of a Turing-complete language (Rice 1953); the source cites the theorem with its hypotheses and does not formalize it."
- scope: "No declaration here states that no total computable procedure is sound and complete for a nontrivial extensional property." Mathlib `ComputablePred.rice` and `rice₂` are not instantiated, and no semantic property of `Nat.Partrec.Code` is named. "This three-code table does not decide an infinite language."
- depends_on: parent [TFQ-1336](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1336_auth_g5b_carrier_admission_gate.md); admitted Rice theorem and Mathlib `Nat.Partrec.Code` with `ComputablePred.rice` and `rice₂`; see also `COMP-C7-NF-REACH-UNDECIDABLE`; Mathlib `ComputablePred.rice₂` and `ComputablePred.halting_problem` cited as not checked at v4.35.0
- gap: Local formalization stays open. The witness is closed `Fin` equalities `beh00` through `beh21` and Bool bits `id0` through `z2`; the literature theorem remains an imported citation.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1338_auth_g5_global_computability_lift.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1338_auth_g5_global_computability_lift.md` pinned at [dag/derivations/29_computation/tfq_1338_auth_g5_global_computability_lift.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1338_auth_g5_global_computability_lift.md)
- statement: "For an admitted program carrier and a nontrivial extensional property, a total computable sound and complete authorizer would decide that property; the lift is a stated target in the source and has no local theorem."
- scope: "The source marks this open and promotes nothing." No declaration instantiates a program carrier, a computable decision class, or a source undecidability theorem.
- depends_on: parent [TFQ-1337](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1337_auth_rice_theorem_import.md); admitted program carrier and nontrivial extensional property; prerequisites `AUTH-G5A-CLASS-RELATIVE-TRANSPORT`, `AUTH-G5B-CARRIER-ADMISSION-GATE`; see also `AUTHF-RICE-GODEL-OPEN`, `COMP-C7-NF-REACH-UNDECIDABLE`
- gap: Still required: choose the carrier, define the property by program behavior, give the satisfying and failing programs, prove the many-one reduction and the closure of the decision class, and cite `rice₂` and `halting_problem`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1339_auth_blind_derivation_protocol.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1339_auth_blind_derivation_protocol.md` pinned at [dag/derivations/29_computation/tfq_1339_auth_blind_derivation_protocol.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1339_auth_blind_derivation_protocol.md)
- statement: A derivation run toward computation is a proposal source: its prompt, model, tools, repository state, available context and outputs are frozen, every notion is labeled input, definition, theorem, example or open assumption, each lift carries a positive witness and a failed-descent control, and literature comparison happens only after sealing. "Isolation records provenance and does not show novelty or validity."
- scope: "A method description with no formal content." Isolation does not show novelty or validity. The protocol text itself is only recovered here.
- depends_on: parent [TFQ-0486](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0486_genesis_freeze_endpoint_ledger.md); see also `PGW-GENESIS-THREE-AXIS-VERDICT`, `PGW-RUNG0-INHERITANCE-REPLAY`
- gap: The protocol is not yet applied to the Genesis-to-computability derivation. Recovered material is to stay out of any run meant to be blind until that run is sealed.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md` pinned at [dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md)
- statement: A DTM0 machine is a designated halt state with a finite, left-biased list of rows (state, scanned symbol, next state, written symbol, move) over the two-symbol alphabet blank and marked. A configuration is a state, an integer head and a total tape `Int` to symbol. `execute` runs at most the stated fuel and returns halted, stuck or `fuelExhausted`.
- scope: "The definition carries no input encoding, no unbounded-run semantics, no halting predicate and no comparison with Mathlib `Turing.TM0`." Fuel exhaustion is a bounded-evaluator result and not non-halting. "No theorem relates them to any computability notion." Configurations include tapes with infinitely many marks; Mathlib's TM0 tape has finite support.
- depends_on: parent [TFQ-0390](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0390_rewriting_and_persistence_reconcile.md); admitted two-symbol alphabet, rule-list order as the operational semantics, and fuel as an externally supplied bound; prerequisite `PGW-CONTEXTS-PLUGGING-PROFILES`; see also `PG-GEN-REWRITING-COMMUTATION`, `AUTH-DTM0-FINITE-RULE-MACHINE`, `COMP-C5-TM0-STEP-SIMULATION`
- gap: Input encoding, unbounded-run semantics, a halting predicate, and a comparison with Mathlib `Turing.TM0` are all absent. Duplicate rows are allowed and resolved by list order, but that convention is not related to a computability notion.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1341_authf_dtm0_halt_iff_state.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1341_authf_dtm0_halt_iff_state.md` pinned at [dag/derivations/29_computation/tfq_1341_authf_dtm0_halt_iff_state.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1341_authf_dtm0_halt_iff_state.md)
- statement: For every DTM0 machine and configuration, `step` returns halted exactly when the configuration's state equals the machine's halt state, and `execute` then returns halted at every fuel budget.
- scope: "This fixes what a declared halt means in DTM0; it is not a statement about halting of runs and selects no terminal policy." Both theorems "check the evaluator's internal consistency."
- depends_on: parent [TFQ-1340](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md)
- gap: Nothing is said about whether a run halts, and no terminal policy is selected. The `#print axioms` report lists `propext` only.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1342_authf_dtm0_fixtures.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1342_authf_dtm0_fixtures.md` pinned at [dag/derivations/29_computation/tfq_1342_authf_dtm0_fixtures.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1342_authf_dtm0_fixtures.md)
- statement: On the three named fixtures, `writeAndHaltMachine` writes a mark and reaches its halt state in one transition, the empty-rule machine is stuck at its first step, and the one-row self-loop machine returns `fuelExhausted` with the looped configuration after one unit of fuel.
- scope: "The self-loop result is exhaustion of one unit of fuel; no theorem says the loop never halts, and no fixture exceeds three rows." "Nothing here generalizes beyond the three machines."
- depends_on: parent [TFQ-1340](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md); prerequisite `PGW-RUNS-PAST-DECLARED-BOUNDS`; see also `COMP-C5-SMALL-MACHINES-CHECKED`
- gap: Each declaration is `rfl` on a fixed machine. There is no theorem that the self-loop never halts, and no fixture beyond three rows.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1343_authf_dtm1_token_grammar.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1343_authf_dtm1_token_grammar.md` pinned at [dag/derivations/29_computation/tfq_1343_authf_dtm1_token_grammar.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1343_authf_dtm1_token_grammar.md)
- statement: A machine code is the halt-state token followed by complete five-token frames (state, scanned tag, next state, written tag, move tag) with tags 0 and 1 for symbols and 0, 1, 2 for moves. `decodeMachine` consumes the whole list and returns none on an empty list, a truncated frame or an invalid tag.
- scope: "Tokens are natural numbers, not bytes; there is no configuration or input encoding and no parser-to-execution agreement." "A list of naturals is not a single natural, so this is not a Goedel numbering."
- depends_on: parent [TFQ-1340](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md); prerequisite `PGW-CONTEXTS-PLUGGING-PROFILES`
- gap: Mathlib's `Nat.Partrec.Code` encoding is not used. Configuration encoding, input encoding, a byte format, and parser-to-execution agreement are absent.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1344_authf_dtm1_roundtrip.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1344_authf_dtm1_roundtrip.md` pinned at [dag/derivations/29_computation/tfq_1344_authf_dtm1_roundtrip.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1344_authf_dtm1_roundtrip.md)
- statement: For every DTM0 machine `m`, `decodeMachine (encodeMachine m) = some m`, supported by the tag round trips `decodeTapeSymbol_encodeTapeSymbol` and `decodeMove_encodeMove` and the rule-list round trip `decodeRules_encodeRules`.
- scope: "Only decode after encode is stated; injectivity of decode on arbitrary lists and encode after decode are not stated."
- depends_on: parent [TFQ-1343](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1343_authf_dtm1_token_grammar.md); see also `AUTH-DTM1-TOKEN-CODE-ROUNDTRIP`, `COMP-C8-BINARY-CODING`
- gap: Injectivity of decode on arbitrary lists, and encode after decode, are not stated. Tag lemmas print no axioms; the rule-list and machine lemmas print `propext`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1345_authf_dtm1_malformed_codes.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1345_authf_dtm1_malformed_codes.md` pinned at [dag/derivations/29_computation/tfq_1345_authf_dtm1_malformed_codes.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1345_authf_dtm1_malformed_codes.md)
- statement: `decodeMachine` returns none on the four named lists `[]`, `[0,0,0,1]`, `[0,0,2,1,0,0]` and `[0,0,0,1,0,3]`.
- scope: "Four named inputs only; no theorem characterizes the full domain of `decodeMachine`."
- depends_on: parent [TFQ-1343](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1343_authf_dtm1_token_grammar.md)
- gap: Each result is `rfl` on a concrete list. The source manifest records mutation sensitivity for three parser branches, and "that mutation run is not re-executed here."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1347_authf_class_relative_transport.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1347_authf_class_relative_transport.md` pinned at [dag/derivations/29_computation/tfq_1347_authf_class_relative_transport.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1347_authf_class_relative_transport.md)
- statement: Given a map from source instances to proposals that preserves the source predicate as proposal validity, and closure of the allowed proposal deciders under precomposition with that map, a source predicate with no allowed total decider yields a proposal validity predicate with no allowed total decider.
- scope: "The allowed classes and the source no-decider premise are supplied; no computability class, halting-style source theorem or Rice reduction is instantiated." If the allowed class is all Bool functions, every predicate has a classical decider and the premise is false.
- depends_on: parent [TFQ-0497](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0497_context_decision_procedure.md); see also `PGW-CONTEXT-DECISION-PROCEDURE`, `AUTH-G5A-CLASS-RELATIVE-TRANSPORT`, `COMP-C7-NF-REACH-UNDECIDABLE`; Mathlib `ComputablePred.halting_problem` and `ComputablePred.rice` are named as the natural instance not used by the recovered files
- gap: Instantiation with Mathlib's `ManyOneReducible` and `ComputablePred` "is the missing step and is not done in the recovered files." The theorem has content only for a restricted class such as computable functions.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1348_authf_mathlib_halting_bridge.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1348_authf_mathlib_halting_bridge.md` pinned at [dag/derivations/29_computation/tfq_1348_authf_mathlib_halting_bridge.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1348_authf_mathlib_halting_bridge.md)
- statement: With `Computable` as the allowed class on both sides, a source predicate with no computable total decider and a computable validity-preserving map give proposal validity with no computable total decider. For the source predicate that program `c` halts on input `n`, this is Mathlib's `ComputablePred.halting_problem`.
- scope: "Halting is the only source predicate instantiated; no Rice instance, no extensional property of encoded DTM0 programs and no computable reduction from DTM0 to `Nat.Partrec.Code` is given." The file is not a lakefile root, so the repository build does not replay it.
- depends_on: parent [TFQ-1347](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1347_authf_class_relative_transport.md); Mathlib `ComputablePred.halting_problem` and `ComputablePred.computable_iff`; see also `COMP-C7-MACHINE-HALTING-UNDECIDABLE`
- gap: Written during recovery, not recovered: compiled with Lean v4.35.0 against the Mathlib v4.35.0 build, but the binding manifest does not list the declaration. Axioms are `propext`, `Classical.choice` and `Quot.sound`, from Mathlib's computability library. No reduction from encoded DTM0 programs is given.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1349_authf_terminal_accept_bit.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1349_authf_terminal_accept_bit.md` pinned at [dag/derivations/29_computation/tfq_1349_authf_terminal_accept_bit.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1349_authf_terminal_accept_bit.md)
- statement: For a terminalizer into authorized, rejected, unresolved that is acceptance-sound and acceptance-complete for a validity predicate, the Boolean that is true exactly on authorized decides the predicate. If that Boolean lies in an allowed class with no total decider, the terminalizer cannot be both.
- scope: "Conditional on supplied premises, not a Rice theorem." "The no-total-decider premise and the membership of the acceptance bit in the allowed class are hypotheses; neither is discharged."
- depends_on: parent [TFQ-1347](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1347_authf_class_relative_transport.md); prerequisite `TFQ-0330`
- gap: Neither the no-total-decider premise nor membership of the acceptance bit is discharged. The conclusion `False` is the contrapositive of a definition unfolding and prints `propext`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1350_authf_terminal_closed_two_sided.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1350_authf_terminal_closed_two_sided.md` pinned at [dag/derivations/29_computation/tfq_1350_authf_terminal_closed_two_sided.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1350_authf_terminal_closed_two_sided.md)
- statement: If a terminalizer never rejects a valid proposal and never returns unresolved, every valid proposal is authorized. With an allowed acceptance bit and no allowed total decider, acceptance-soundness, rejection-soundness and closure cannot all hold.
- scope: "The result leaves three options (an unsound acceptance, an unsound rejection, or an unresolved case) and does not say any of them must occur for a particular predicate." Conditional on the supplied no-decider premise.
- depends_on: parent [TFQ-1349](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1349_authf_terminal_accept_bit.md); see also `COMP-C3-VERDICT-SOUND`, `AUTH-G5C-TERMINALIZATION-CONSEQUENCE`
- gap: No particular predicate is forced into unsound acceptance, unsound rejection, or an unresolved case. The first theorem is axiom-free and the second prints `propext`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1351_authf_terminal_bool_fixture.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1351_authf_terminal_bool_fixture.md` pinned at [dag/derivations/29_computation/tfq_1351_authf_terminal_bool_fixture.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1351_authf_terminal_bool_fixture.md)
- statement: On `Bool` with validity equal to the bit, the terminalizer sending true to authorized and false to rejected is acceptance-sound, acceptance-complete, rejection-sound and closed.
- scope: "A decidable one-bit predicate only; it shows closed terminalization is not forbidden without a no-decider premise."
- depends_on: parent [TFQ-1350](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1350_authf_terminal_closed_two_sided.md)
- gap: The fixture does not extend past `Bool`. It does not show closed terminalization for a predicate that has no total decider. Case analysis over `Bool` prints `propext`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1352_authf_tape_control_reports.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1352_authf_tape_control_reports.md` pinned at [dag/derivations/29_computation/tfq_1352_authf_tape_control_reports.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1352_authf_tape_control_reports.md)
- statement: In the tape-control model with cells blank and marked and outcomes advance, stay, halt, no function of the control outcome and no function of the always-unread report equals `contentContract` on every presentation, and the read token blank is given opposite verdicts by the two supplied semantic adapters.
- scope: "The contract and adapters are supplied examples; the model is not the full Turing-machine model."
- depends_on: parent [TFQ-1340](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md); see also `AUTH-TC0-TAPE-CONTROL-TYPING`
- gap: The split is a two-witness argument on the six presentations. It does not decide a content contract for a full Turing-machine model, and the contract and adapters remain supplied examples.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1353_authf_halt_not_policy.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1353_authf_halt_not_policy.md` pinned at [dag/derivations/29_computation/tfq_1353_authf_halt_not_policy.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1353_authf_halt_not_policy.md)
- statement: In the DTM0 model, the tape-control model and the replay model, a halted or verified outcome receives different terminal values from two supplied policies: `acceptHalted` versus `leaveAllOpen`, `acceptHalt` versus `rejectAll`, and `authorizeOnVerified` versus `leaveVerifiedOpen`.
- scope: "Existence of two policies only; no policy is selected or justified." The content is "the definitional separation of policy from outcome, not a theorem about computation."
- depends_on: parent [TFQ-1340](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md)
- gap: No policy is selected or justified. Each witness is a pair of `rfl` facts about two constant-style policy values. DirectTM's version prints `propext`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1354_authf_transition_invariants.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1354_authf_transition_invariants.md` pinned at [dag/derivations/29_computation/tfq_1354_authf_transition_invariants.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1354_authf_transition_invariants.md)
- statement: The four-configuration transition table maps every configuration to one that `cleanTerminalContract` accepts, so it preserves that contract, and it does not preserve `markedCellContract` because `runningMarked` is accepted while its successor `runningBlank` is not.
- scope: "Two supplied Boolean contracts on one finite table; nothing is said about transition systems in general."
- depends_on: parent [TFQ-1340](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md); see also `AUTH-TC2-FINITE-TRANSITION-CONTRACT`
- gap: The contracts are supplied, and the argument is case analysis on four constructors. Nothing is said about transition systems beyond this table.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1355_authf_transition_adequacy.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1355_authf_transition_adequacy.md` pinned at [dag/derivations/29_computation/tfq_1355_authf_transition_adequacy.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1355_authf_transition_adequacy.md)
- statement: On the four configurations the identity report is adequate for `markedCellContract`, whereas the control-outcome report is not, because `haltedBlank` and `haltedMarked` both report stay and the contract separates them, so no function of the control outcome decides the contract.
- scope: "A finite adequacy example; whether any report is adequate for a semantic property of arbitrary programs is not addressed." "The positive half is trivial (the identity report)."
- depends_on: parent [TFQ-1354](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1354_authf_transition_invariants.md)
- gap: Adequacy of a report for a semantic property of arbitrary programs is not addressed. The negative half is only the split-fibre obstruction at the shared stay fibre.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1356_authf_replay_bound_submission.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1356_authf_replay_bound_submission.md` pinned at [dag/derivations/29_computation/tfq_1356_authf_replay_bound_submission.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1356_authf_replay_bound_submission.md)
- statement: In the finite structural replay model, if replay of a receipt on an observed submission returns replayed with some outcome, then the observed submission equals the submission bound in the receipt.
- scope: "Equality is structural equality of a finite record, not a digest; verifier soundness and custody are not modelled."
- depends_on: parent [TFQ-0486](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0486_genesis_freeze_endpoint_ledger.md)
- gap: The result is a one-step case split on structural equality. Verifier soundness and custody are not modelled. The file compiles under v4.35.0 with one deprecation warning for `if_neg` that does not affect the result.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1357_authf_replay_substitutions.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1357_authf_replay_substitutions.md` pinned at [dag/derivations/29_computation/tfq_1357_authf_replay_substitutions.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1357_authf_replay_substitutions.md)
- statement: Under `authorizeTrueRoot`, `verify` returns `contractRejected` for the invalid submission that sets `selfPass`, returns `bindingRejected` for the checker, contract-version and schema-version substitutions, issues a receipt that replays the valid submission as verified, and rejects the invalid payload as a substitution.
- scope: "Six `rfl` facts on five named submissions; the model does not prove that every substitution is caught."
- depends_on: parent [TFQ-1356](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1356_authf_replay_bound_submission.md)
- gap: The `selfPass` field is present and unused by `verify`, which is the point of the first fixture. Nothing shows that every substitution is caught.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1358_authf_logical_externality.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1358_authf_logical_externality.md` pinned at [dag/derivations/29_computation/tfq_1358_authf_logical_externality.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1358_authf_logical_externality.md)
- statement: For the presentation with identity report and equal source and evaluator sites, a report-only authorization exists; for the presentation with a `Unit` report and distinct sites, none exists.
- scope: "Site is an unused finite label; the statement carries no custody, security or independence content." Because `Site` never appears in the authorization predicate, the theorem is the split-fibre obstruction on two `Bool` presentations with arbitrary labels attached.
- depends_on: parent [TFQ-0556](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/06_wdp/tfq_0556_wdp_bridge_report_fiber_observer.md)
- gap: Physical separation is neither needed nor sufficient only inside this toy. Custody, security, and independence are not modelled.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1359_authf_pd_extension_nonunique.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1359_authf_pd_extension_nonunique.md` pinned at [dag/derivations/29_computation/tfq_1359_authf_pd_extension_nonunique.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1359_authf_pd_extension_nonunique.md)
- statement: Over the minimal `Bool` analogue of a primitive difference with two unequal marks, `identityExtension` and `rejectingExtension` give different validity and terminal values at the same carrier point.
- scope: "The analogue is not the J011 interface and no naturality statement about all primitive differences follows."
- depends_on: parent [TFQ-0332](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/04_authorization/tfq_0332_hold_the_paper_0_report_erasure_boundary_as_a_supplied_factorization_and_leave.md)
- gap: Non-uniqueness is witnessed by choosing two different functions. No statement about all primitive differences, and no identification with the J011 interface, follows.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1360_authf_pd_quotient_bridge.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1360_authf_pd_quotient_bridge.md` pinned at [dag/derivations/29_computation/tfq_1360_authf_pd_quotient_bridge.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1360_authf_pd_quotient_bridge.md)
- statement: For a primitive difference `P` and a `Bool` validity that differs on some `ZeroRel P` class, no function on the canonical quotient report `pdProj P` agrees with validity everywhere. A `ZeroRel`-constant validity has a quotient decision.
- scope: The card status is `OPEN_OBLIGATION` even though the source record is claimed `PROVED_LEAN`. "Not built here: the file imports `J011_minimal_publication`, whose source is absent from this repository, so the recorded proof is unreplayed."
- depends_on: parent [TFQ-0332](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/04_authorization/tfq_0332_hold_the_paper_0_report_erasure_boundary_as_a_supplied_factorization_and_leave.md); admitted J011 candidate quotient interface `PrimitiveDifference`, `ZeroRel`, `ResidualQuotient`, `pdSetoid`, `pdProj`, `collapsePD`; external `J011_minimal_publication.lean` is cited and not recovered
- gap: The recorded `propext` and `Quot.sound` reports for the negative theorems "are not reproducible without J011." The argument is described as the same equality chain as the split-fibre obstruction, but it is not replayed in this repository.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1361_authf_replay_packet_python.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1361_authf_replay_packet_python.md` pinned at [dag/derivations/29_computation/tfq_1361_authf_replay_packet_python.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1361_authf_replay_packet_python.md)
- statement: A manifest binding eight artifacts by SHA-256, together with a four-row transition proposal, a contract and a leave-open policy, verifies under the Rust port. It finds the clean-terminal contract preserved, the marked-cell contract violated at `runningMarked` and `haltedMarked`, the control-outcome report inadequate (`haltedBlank` and `haltedMarked` share stay), the route `open_due_to_inadequate_report` and the terminal open, and it refuses 21 tamper mutations.
- scope: "Evaluator correspondence to the Lean model, SHA-256 collision resistance, runtime integrity and custody remain assumptions." The PowerShell runtime pin is not reproduced, and the formal replay uses Lean v4.35.0 instead of the recorded v4.32.2.
- depends_on: parent [TFQ-1355](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1355_authf_transition_adequacy.md); prerequisite `TFQ-0331`; PowerShell originals cited under the recovered source folder, not in this checkout
- gap: The evaluator hard-codes `full_report_adequate` as true (identity report) instead of computing it. Collision resistance, runtime integrity, custody, and correspondence to the Lean model stay assumptions.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1362_authf_carrier_admission_gate.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1362_authf_carrier_admission_gate.md` pinned at [dag/derivations/29_computation/tfq_1362_authf_carrier_admission_gate.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1362_authf_carrier_admission_gate.md)
- statement: "The recovered candidate record stays globally open": for `AIT-DTM0` only syntax, execution semantics, adequacy and replay closure are partial, and universality, extensionality, nontriviality and effective reduction are open. `PO-022`, `PO-023` and `AIT-PACKET4` are open. "The validator refuses any selection or admission." The campaign records admission partial, selected false.
- scope: Adequacy, replay closure, extensionality, nontriviality and effective reduction stay outside this slice, as do the other three candidate identifiers. "A frozen carrier and a Rice-style claim stay open."
- depends_on: parent [TFQ-0486](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0486_genesis_freeze_endpoint_ledger.md); see also `AUTH-G5B-CARRIER-ADMISSION-GATE`
- gap: The structural validator over the whole JSON record stays with the cited Rust check. No carrier is selected. Universality, extensionality, nontriviality, and an effective reduction stay open.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1363_authf_rice_godel_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1363_authf_rice_godel_open.md` pinned at [dag/derivations/29_computation/tfq_1363_authf_rice_godel_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1363_authf_rice_godel_open.md)
- statement: "No recovered declaration states Rice's theorem, a halting-problem reduction, Goedel's second incompleteness theorem or the LLM corollary." The only link toward them is the class-relative transport with a supplied no-decider premise, which the recovery-time `MathlibBridge` file instantiates for halting only.
- scope: The prose ledger lists `AIT-5`, `AIT-6` and `AIT-7` as cited or pending. The recovered Lean never imports Mathlib, so `Turing.TM0`, `Turing.TM1`, `Nat.Partrec.Code` and `ComputablePred.halting_problem` are not used or related to.
- depends_on: parent [TFQ-0497](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0497_context_decision_procedure.md); prerequisite `AUTHF-CLASS-RELATIVE-TRANSPORT`; see also `TFQ-0330`, `AUTH-G5-GLOBAL-COMPUTABILITY-LIFT`, `COMP-C7-NF-REACH-UNDECIDABLE`; an unlocated finite diagonal on `Nat` to `Nat` to `Bool`, named by `TFQ-0330`, is absent from this checkout
- gap: Instantiate the transport for a nontrivial extensional property of encoded programs with Mathlib's `ComputablePred.rice` and a computable reduction from the DTM0 carrier "before any such claim."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1364_authf_dtm0_simulation_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1364_authf_dtm0_simulation_open.md` pinned at [dag/derivations/29_computation/tfq_1364_authf_dtm0_simulation_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1364_authf_dtm0_simulation_open.md)
- statement: "DTM0 has no simulation theorem, no machine that runs encoded machines, no input or configuration encoding, no parser-to-execution agreement and no equivalence with Mathlib's `Turing.TM0` or with `Nat.Partrec.Code`; its fuel-bounded evaluator decides only bounded runs."
- scope: The recorded `AIT-DTM0` admission fields mark universality open. "The Lean evaluator decides the fixtures but makes no claim about arbitrary machines."
- depends_on: parent [TFQ-1340](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1340_authf_dtm0_rule_machine.md); prerequisite `PGW-RUNS-PAST-DECLARED-BOUNDS`; see also `COMP-C5-CLOSURES-HALTING`, `AUTH-DTM2-INPUT-REQUEST-PLANNED`; Mathlib `Turing.TM0`, `Turing.TM1`, `Turing.TM2` and `Nat.Partrec.Code` are unused by the recovered files
- gap: A faithful comparison still needs a finite-support tape restriction, the stay move split into Mathlib's move-or-write statements, and a halting predicate such as exists fuel with `execute` returning halted.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2601_comp_utm_conditional_route.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2601_comp_utm_conditional_route.md` pinned at [dag/derivations/29_computation/tfq_2601_comp_utm_conditional_route.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2601_comp_utm_conditional_route.md)
- statement: "With separated marks, declared rewriting and unbounded word supply, the existing fixed TM0 machine simulates termination of every encoded partial-recursive program. Its finite mark set is established; output decoding remains a separate open obligation."
- scope: "No new Lean theorem or execution receipt is claimed by this paper." `COMP-C6-TM0-OUTPUT-FORM-OPEN` remains open; "a halting iff theorem alone is not an output-value theorem." AuthorityEffect is none.
- depends_on: parent index `TFQ-1284`; prerequisites `COMP-C1-CANONICAL-SEPARATED-ALPHABET`, `COMP-C5-TM0-STEP-SIMULATION`, `COMP-C6-TM0-HALTING-EQUIVALENCE`, `COMP-C6-FINITE-MARKS`, `COMP-C4-UNBOUNDED-SUPPLY-IMPORT`, `COMP-MARK-ADMISSION-GAP`; supplied admitted separated alphabet, declared rules, unbounded word supply, and Mathlib evaluator and compilers
- gap: Output decoding stays open. The route reuses existing results without a new Lean claim, and it does not turn a halting-iff theorem into an output-value theorem.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2602_comp_cost_model_import.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2602_comp_cost_model_import.md` pinned at [dag/derivations/29_computation/tfq_2602_comp_cost_model_import.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2602_comp_cost_model_import.md)
- statement: "Complexity is measured after fixing finite input encodings, input length, a uniform machine model and elementary step costs. Computable simulation alone gives no polynomial overhead bound."
- scope: Computability and efficient simulation are kept distinct. "No new Lean theorem or execution receipt is claimed by this paper." AuthorityEffect is none.
- depends_on: parent index `TFQ-2601`; prerequisite `COMP-UTM-CONDITIONAL-ROUTE`; supplied finite encoding, input length, uniform machine model, and elementary cost
- gap: Overhead bounds for each implementation translation used in a complexity claim are still to be proved. The cost model is an imported assumption, not a checked theorem.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2603_comp_p_definition.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2603_comp_p_definition.md` pinned at [dag/derivations/29_computation/tfq_2603_comp_p_definition.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2603_comp_p_definition.md)
- statement: "P is the class of languages decided by one deterministic machine in time bounded by a polynomial in encoded input length."
- scope: "This defines a class of language families over inputs of unbounded length. A finite truth table does not establish membership for an unbounded family." No new Lean theorem or execution receipt is claimed.
- depends_on: parent index `TFQ-2602`; prerequisite `COMP-COST-MODEL-IMPORT`; supplied cost model and uniform polynomial bound
- gap: The definition does not place any unbounded language family in P. A finite truth table is explicitly not membership.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2604_comp_np_verifier_equivalence.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2604_comp_np_verifier_equivalence.md` pinned at [dag/derivations/29_computation/tfq_2604_comp_np_verifier_equivalence.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2604_comp_np_verifier_equivalence.md)
- statement: "Under a fixed finite-branching machine model, polynomial-time nondeterministic acceptance is equivalent to existence of polynomial-length witnesses checked by a deterministic polynomial-time verifier; P is contained in NP."
- scope: "No separation follows." The proof sketch "awaits independent replay or Lean formalization." No new Lean theorem or execution receipt is claimed.
- depends_on: parent index `TFQ-2603`; prerequisites `COMP-P-DEFINITION`, `COMP-COST-MODEL-IMPORT`; supplied finite branching, uniform polynomial bounds, and finite input and witness encodings
- gap: The two directions (guess the bounded witness, or encode branch choices of an accepting run and replay them) are a sketch, not a replayed proof. There is no separation of P from NP.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2605_comp_unary_bounded_reach_np.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2605_comp_unary_bounded_reach_np.md` pinned at [dag/derivations/29_computation/tfq_2605_comp_unary_bounded_reach_np.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2605_comp_unary_bounded_reach_np.md)
- statement: "For a fixed finite rewriting rule list, the language of triples `(a,b,1^t)` for which `a` reaches `b` in at most `t` steps belongs to NP."
- scope: "Binary `t` invalidates this certificate-size bound, not membership in NP by itself." The proof sketch awaits independent replay or Lean formalization. No new Lean theorem or execution receipt is claimed.
- depends_on: parent index `TFQ-1286`; prerequisites `COMP-C2-WORD-REWRITING`, `COMP-NP-VERIFIER-EQUIVALENCE`; supplied fixed finite alphabet and rule list, unary step bound, and explicit intermediate words
- gap: The certificate lists at most `t` words, rule indices and positions, with each intermediate word of length at most `|a|+tc` where `c` is the largest right-hand-side length. That size bound is not shown for a binary step bound, and the sketch is not formalized.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2606_comp_cook_levin_import.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2606_comp_cook_levin_import.md` pinned at [dag/derivations/29_computation/tfq_2606_comp_cook_levin_import.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2606_comp_cook_levin_import.md)
- statement: "The Cook-Levin theorem supplies a polynomial reduction from nondeterministic polynomial-time acceptance to SAT. Applying NP-hardness to a specific rewriting or sign problem needs a further polynomial reduction."
- scope: "This is an imported theorem, not a newly checked Lean result." No new Lean theorem or execution receipt is claimed. AuthorityEffect is none.
- depends_on: parent index `TFQ-2604`; prerequisite `COMP-NP-VERIFIER-EQUIVALENCE`; supplied Cook-Levin theorem, valid tableau encoding, and polynomial reduction cost
- gap: The tableau argument (initial configuration, local transitions, acceptance, polynomially many Boolean variables and clauses) is not checked here. A further polynomial reduction is still required before NP-hardness applies to a specific rewriting or sign problem.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2607_comp_p_vs_np_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2607_comp_p_vs_np_open.md` pinned at [dag/derivations/29_computation/tfq_2607_comp_p_vs_np_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2607_comp_p_vs_np_open.md)
- statement: "Determine whether every language in NP is in P, or exhibit an NP language outside P. The existing machine construction, finite checks and exponential search enumeration do not settle either alternative."
- scope: "An upper bound for enumeration is not a lower bound for all algorithms." No new Lean theorem or execution receipt is claimed. AuthorityEffect is none. Status is `OPEN`.
- depends_on: parent index `TFQ-2603`; prerequisites `COMP-P-DEFINITION`, `COMP-NP-VERIFIER-EQUIVALENCE`, `COMP-COOK-LEVIN-IMPORT`
- gap: "A proof must quantify over uniform algorithms and unbounded input lengths." The official Clay statement is cited as listing the problem as unsolved. Neither containment nor a separating language is shown.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2608_comp_polynomial_presentation_invariance.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2608_comp_polynomial_presentation_invariance.md` pinned at [dag/derivations/29_computation/tfq_2608_comp_polynomial_presentation_invariance.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2608_comp_polynomial_presentation_invariance.md)
- statement: "For two encodings with polynomial-time faithful translations in both directions, polynomial length bounds and polynomial valid-encoding recognition, language membership in P and NP is preserved."
- scope: The proof sketch awaits independent replay or Lean formalization. No new Lean theorem or execution receipt is claimed. Invalid encodings are to be rejected before translation; invariance is not claimed without the supplied translations.
- depends_on: parent index `TFQ-2604`; prerequisite `COMP-NP-VERIFIER-EQUIVALENCE`; supplied faithful translations in both directions, polynomial time and size, and decidable validity within polynomial time
- gap: The composition argument (translate, then use the target decider or verifier, and reverse the translation) is not replayed. Faithful polynomial translations and polynomial recognition of valid encodings stay supplied hypotheses.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2609_comp_reversible_boolean_embedding.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2609_comp_reversible_boolean_embedding.md` pinned at [dag/derivations/29_computation/tfq_2609_comp_reversible_boolean_embedding.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2609_comp_reversible_boolean_embedding.md)
- statement: "For any Boolean function `f` on a fixed finite input domain, `(x,y)` maps to `(x, y XOR f(x))` by an involutive permutation. Its permutation matrix is unitary in the admitted standard complex inner product."
- scope: "This is a representation theorem; efficient implementation additionally requires a circuit and resource bound for `f`, and no physical quantum structure is selected." The sketch awaits independent replay or Lean formalization. No new Lean theorem or execution receipt is claimed.
- depends_on: parent index `TFQ-1284`; prerequisite `COMP-C1-CANONICAL-SEPARATED-ALPHABET`; supplied finite Boolean domain and standard complex basis and inner product
- gap: Applying the map twice cancels the two XOR copies of `f(x)`, and a permutation matrix has orthonormal columns, but that sketch is not formalized. No circuit, resource bound, or physical quantum structure is obtained.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2614_qc_uniform_circuits_bqp.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2614_qc_uniform_circuits_bqp.md` pinned at [dag/derivations/29_computation/tfq_2614_qc_uniform_circuits_bqp.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2614_qc_uniform_circuits_bqp.md)
- statement: "With the admitted quantum model and an efficiently specified finite gate set, BQP consists of languages decided by polynomial-time uniform polynomial-size circuit families with acceptance at least `2/3` for yes instances and at most `1/3` for no instances."
- scope: "Uniformity, input encoding, gate resources and bounded error are part of the definition." "Classical control and quantum model admission are both prerequisites; the P versus NP open node is not a prerequisite." No new Lean theorem or execution receipt is claimed.
- depends_on: parent index `TFQ-2610`; prerequisites `QI-MODEL-ADMISSION`, `COMP-COST-MODEL-IMPORT`, `COMP-REVERSIBLE-BOOLEAN-EMBEDDING`; supplied uniform classical circuit generator, polynomial gate count, ancilla preparation, finite gate specification, and Born measurement
- gap: The node defines BQP under those supplied terms. It does not decide any language, and it does not use the open P-versus-NP node.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2615_qc_gate_error_budget.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2615_qc_gate_error_budget.md` pinned at [dag/derivations/29_computation/tfq_2615_qc_gate_error_budget.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2615_qc_gate_error_budget.md)
- statement: "For two `L`-gate unitary circuits whose corresponding gates differ in operator norm by at most `epsilon/L`, with `L` positive, their products differ by at most `epsilon`."
- scope: "Efficient synthesis to this precision requires a separate theorem for the chosen gate set." The proof sketch awaits independent replay or Lean formalization. No new Lean theorem or execution receipt is claimed.
- depends_on: parent index `TFQ-2614`; prerequisite `QC-UNIFORM-CIRCUITS-BQP`; supplied unitary gates, operator norm, positive gate count, and nonnegative error budget
- gap: The telescoping argument (replace one factor at a time, bound each term by `epsilon/L`, sum `L` terms by the triangle inequality) is not formalized. Synthesis of a chosen gate set to this precision is a separate theorem.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2616_qc_fault_tolerance_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2616_qc_fault_tolerance_open.md` pinned at [dag/derivations/29_computation/tfq_2616_qc_fault_tolerance_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2616_qc_fault_tolerance_open.md)
- statement: "Connect the circuit family to available gates, preparation, measurement, recovery and a specified noise model with error and resource bounds uniform in computation size."
- scope: "Finite code-distance, queue and recurrence witnesses retain their stated scope. They do not establish a physical threshold without gadget and noise assumptions and a scaling theorem." No new Lean theorem or execution receipt is claimed. AuthorityEffect is none. Status is `OPEN`.
- depends_on: parent index `TFQ-2614`; prerequisites `QC-UNIFORM-CIRCUITS-BQP`, `QC-GATE-ERROR-BUDGET`, `QI-ENTROPY-CODING-OBLIGATIONS`; supplied noise model, fault-tolerant gadgets, and uniform decoding and scheduling
- gap: The connection is not made. A physical threshold still needs gadget and noise assumptions and a scaling theorem; the finite witnesses do not supply them.

### experiments/z_jhc/dag_derivations/29_computation/tfq_2617_qc_np_bqp_relation_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_2617_qc_np_bqp_relation_open.md` pinned at [dag/derivations/29_computation/tfq_2617_qc_np_bqp_relation_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_2617_qc_np_bqp_relation_open.md)
- statement: "Determine whether NP is contained in BQP under the standard uniform bounded-error circuit model. Factoring algorithms and finite quantum examples do not resolve this question or P versus NP."
- scope: Neither containment nor separation is supplied. Factoring algorithms and finite quantum examples do not resolve NP versus BQP or P versus NP. No new Lean theorem or execution receipt is claimed. AuthorityEffect is none. Status is `OPEN`.
- depends_on: parent index `TFQ-2604`; prerequisites `COMP-NP-VERIFIER-EQUIVALENCE`, `QC-UNIFORM-CIRCUITS-BQP`
- gap: "Supply a polynomial-time bounded-error algorithm for an NP-complete language to establish containment, or an appropriate separation theorem to refute it. No such result is supplied here."

FILES 67

This slice holds a conditional floor for computation. Encoded normal-form reachability is not a computable predicate only if a Primcodable mark type and a computable start word are supplied; a fixed-width binary code is an injective monoid homomorphism and not a free-monoid isomorphism or a machine simulation; inside a declared repair model the backlog is bounded exactly when the net rate covers generation, and a rational concatenation recurrence tends to zero exactly when the start is below `1/c`. A logical-failure bound holds only on the supplied terms of fresh supply, net-efficient repair and bounded overhead. A fuel-bounded two-symbol rule machine separates halted, stuck and fuel exhaustion, decode-after-encode recovers every such machine, and a supplied no-total-decider premise blocks a closed two-sided terminalizer. P, NP and BQP are defined only after supplied encodings, costs and an admitted quantum model. It does not hold fixed-target reach undecidability, a smallest machine, a physical noise model or threshold, a map from the fresh-mark budget to a blank-tape universal machine, a selected program carrier, a DTM0 simulation of Mathlib or of partial-recursive codes, Rice or Gödel, a separation or collapse of P and NP, or a containment or separation of NP and BQP.
