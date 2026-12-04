# OWE-10 research prompts for Fugu Ultra V2

Send the source card once, followed by one numbered message at a time in the same conversation. With a chat API, include the card and preceding replies in the message history. Each numbered block is a complete request. The last two ask for a new source-backed result and an independent attempt to break it.

## Source card

```text
We are testing the continuum branch of OWE-10 in Omega Codex at revision 447152ae177badf34cf890346231051eee4df7b0. For each reply give a precise claim, a proof or countermodel, and the terms it uses. Distinguish an original term, a derived consequence, and a new choice. Carry forward only what survives the tests. If a source is unavailable, mark its contents unverified and use the statements below.

Source checkout: https://github.com/dbccpage/omega_codex/tree/447152ae177badf34cf890346231051eee4df7b0
Start at fm/lean/WitnessedDifference/DyadicPresentation.lean or dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md. The original CODA write-ups are under atlas/archive/070_witnessed_difference_programme/docs/.

W. The primitive rule gives a ≠ b from r(a,b) and irreflexivity of r.
CS. A coarse presentation is forget ∘ fine. CSQ-T2 assumes a decoder g with distance(q(x),g(p(x))) ≤ e for every x, and concludes that answers sharing p differ by at most 2e.
PC-1. Uniform control in the presentation distance gives a unique uniformly continuous extension of q to the completion of the actual image when the answer space is complete. Q-T5 halves a particular square-root bracket by a midpoint update.
Tower. DER-67 uses C_j = Z/(2^j), primal inclusions k ↦ 2k, dual restriction b ↦ b mod 2^j, and character reading kb/2^j modulo one. The two fine dual lifts of a are a and a+2^j. Fixing the primal mark and fixing its index numeral at every level are different experiments.
States. A thread is a compatible residue at every level. An integer m gives residues m mod 2^j. OWE-10 lists infinite_completion_terms and also owes a separate larger-carrier result. OWE-08 is linked by motivates_bridge. The archived algebraic colimit is D = Z[1/2]/Z. The archive treats discrete D and circle-subspace D separately.
```

Primary sources for the card and the source-search step are the [primitive witness](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/lean4/PrimitiveDifference.lean#L19), [decoder theorem](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/cs_q/coda_cs_q_bridge.md#L156), [bisection estimate](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/atlas/archive/070_witnessed_difference_programme/docs/03_deletion_and_archive/source_archive/coda_component_packages/q/coda_q.md#L275), [PC-1](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/cs_q_presentation_completion.md#L15), [DER-67 pairing](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/lean4/WitnessedDifference/DyadicPresentation.lean#L28), [DER-56 binary fibre](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/lean4/WitnessedDifference/BridgeObligationReductions.lean#L1024), [DER-177 thread](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/lean4/FiniteToContinuum/DyadicDualThreads.lean#L43), [topology alternatives](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/atlas/archive/070_witnessed_difference_programme/docs/01_substantiated/dyadic_refinement_and_duality.md#L68), and [OWE-10 and its incoming edges](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md). The card can be copied without opening these links.

## 1. One reading, two answers

```text
Two marks both read “even.” Their protected answers are 2 and 4. The estimate is one rational number chosen from that shared reading, and loss is ordinary absolute error. Derive the best possible worst error. Generalize to a finite nonempty fibre of rational answers. Give the lower and upper proofs separately. Identify exactly which proof needs exhaustive coverage of the fibre. What changes if the estimate must be one of the observed answers?
```

## 2. A finite sheet versus indefinitely many marks

```text
Let p_n be nested profiles and q one fixed question. Suppose every pair with distinct q-values eventually gets different profiles. On an exhaustive finite state set, prove or refute that one depth suffices for exact decoding. Then test the same inference on all dyadic marks in [0,1) with p_n(x)=floor(2^n x) and q(x)=1 if 3x>1, else 0. Exhibit two marks in a single cell at arbitrary n. Write the two quantifier orders that this distinguishes.
```

## 3. When a bound comes from the reading rule

```text
Use dyadic marks in [0,1] with ordinary rational distance. Derive a zoom-depth guarantee for q(x)=x² from arithmetic alone. Then take q(x)=1 if x≥1/2, else 0, assigning the boundary to the right-hand cell. Test exact decoding from the first split and uniform control for the ordinary distance separately. State what an upper bound on the error of a finite observation must additionally control to invoke PC-1.
```

## 4. A query the original tower decides

```text
Fix a primal mark k in C_j and transport that same mark to C_m with m≥j. At level m its protected answer is its character reading under fine probe b. Using only the tower terms, determine the exact ambiguity given b modulo 2^j. Check k=1, j=2, m=3, b=1 or 5 by hand. Repeat the comparison at the newly named generator of C_3. Which protected question did you change? State an all-depth theorem quantifying only over finite stages.
```

## 5. Derive the loss for the whole list

```text
Take ordinary integer states. For 1≤j≤H the jth answer is v_j(m)=[m/2^j] in turns. Distance in turns is the shorter arc, in [0,1/2]. Choose positive rational weights w_j≤1. Loss between two answer lists is the maximum weighted coordinate distance. Given m modulo 2^n, n<H, derive the sharp largest pairwise loss still possible in one fibre. Give an upper proof and two integers attaining the bound. Test constant, decaying, and nonmonotone weights. Distinguish pairwise ambiguity from optimal decoder error.
```

## 6. Remove the finite horizon

```text
Keep one schedule (w_j) for all finite horizons. Characterize when, for every rational tolerance, some finite depth controls the whole-list error simultaneously for every larger H. Exhibit a decoder when it works and an obstructing pair when it fails. Then ask which CODA or DER-67 term, if any, forces this tail condition. A proposed metric that installs the weights is a candidate choice. A derivation needs an independent source for it.
```

## 7. Test topology selection alone

```text
Keep exactly the finite cyclic groups, maps, and algebraic colimit D. Put on D first the discrete topology and then the topology inherited from R/Z. Find a finite-stage test on which they agree and a global test that distinguishes them. Does the archive require the algebraic or the topological colimit property? Try mapping to a discrete copy of D. Explain what this determines about D and what it leaves open about an operational state carrier.
```

## 8. Test realization alone

```text
Keep D discrete and the dyadic tower fixed. Let the actual states be integers with their residue readings. Test finite-prefix realization, separation of integers, and realization of the compatible residues solving 3t_j=1 mod 2^j. Give the all-level proof. Apply PC-1 to the integer readout itself into the full prefix completion. Identify exactly which space is complete and whether this supplies an integer realizing the missing thread.
```

## 9. Find a new bridge in the original terms

```text
Choose ONE unresolved implication: a source-forced loss modulus for a specified family of existing queries, or realization of every compatible thread by the actual states. Search one named original rule closely. For the modulus, DER-67's pairing and Q-T5's bracket update are candidate rules to test. For realization, try PC-1 or an incoming OWE-10 edge. Give the source path, declaration and quantifiers, then derive the implication or build a model satisfying that rule where it fails. If access is limited, identify exactly what was inspected. End with the smallest surviving theorem or missing term.
```

## 10. Try to break the result

```text
Audit the preceding proposed theorem. Reuse the same terms and list which countermodels satisfy them: the dyadic threshold, the unweighted whole-list query, circle-subspace D, and the integer state carrier. For a claimed exclusion, identify the exact failed term. Report the strongest statement that survives and whether it closes a fixed query, selects a topology, realizes every thread, or discharges an OWE-10 obligation. Keep the separate larger-carrier question visible. If a new term was essential, write the conclusion as conditional.
```
