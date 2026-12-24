---
id: "DER-702"
code: "SPINE-R7-REACH-CERTIFICATE-CHECKER"
title: "A Checker of the Codex's Own for Reach: Certificates of Moves, a Boolean Checker, Sound and Complete for Word Rewriting over Admitted Marks"
stage: "08_spine"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "Computation.ReachCertificate"
lean_file: "../../../fm/lean/Math/Computation/ReachCertificate.lean"
receipt: "dag/derivations/08_spine/evidence/lean_receipts/computation_reach_certificate_verification.json"
parents:
  - "OWE-01"
  - "DER-182"
children:
  - "DER-703"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_check_reach_certificate.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-702: A Checker of the Codex's Own for Reach

Spine rung 7, "Own language". The rung's missing item was "any syntax or checker of the
Codex's own". This node gives one, for one judgement: that a word reaches another under a
finite rule system.

## §1. Mathematical Statement

**Claim label: DERIVED.** Layer: operational specification. Model from DER-182
(`Computation.Rewriting`): words are lists of marks (`Nat`), a rule system is a list of pairs
of words, `Step (inRules RL)` replaces one occurrence of a left side by its right side, and
`Reach` is the reflexive-transitive closure.

1. Certificate syntax: a list of moves, each a pair (rule index, offset).
2. `stripPrefix l w = some v` exactly when `w = l ++ v` (`stripPrefix_eq_some_iff`).
3. `applyMove RL w (i, k)` looks up rule `i`, matches its left side at offset `k`, and
   replaces it. It is sound (`applyMove_sound`: a result is one `Step`) and complete
   (`applyMove_complete`: every `Step` is some move).
4. `run` makes a list of moves; it splits over concatenation (`run_append`) and a result is a
   `Reach` (`run_sound`).
5. `check RL s t c : Bool` runs `c` from `s` and compares with `t`
   (`check_true_iff`). Sound: `check RL s t c = true` gives `Reach (inRules RL) s t`
   (`check_sound`). Complete: every `Reach` has a certificate that `check` accepts
   (`check_complete`).
6. Fixtures: under `1 2 -> 2 1`, the certificate `(0,0), (0,1)` takes `1 2 2` to `2 2 1`
   (`swap_certificate_accepted`, `swap_reach`). Refused: a rule index past the end
   (`move_past_rules_refused`), an offset where the left side does not occur
   (`move_wrong_offset_refused`), a certificate that ends at another word
   (`wrong_target_refused`).

## §2. Lean Correspondence

Module `Computation.ReachCertificate`, receipt
`dag/derivations/08_spine/evidence/lean_receipts/computation_reach_certificate_verification.json`. This node's 13 theorems:
`stripPrefix_eq_some_iff`, `applyMove_sound`, `applyMove_complete`, `run_append`,
`run_sound`, `check_true_iff`, `check_sound`, `check_complete`,
`swap_certificate_accepted`, `swap_reach`, `move_past_rules_refused`,
`move_wrong_offset_refused`, `wrong_target_refused`. Axioms: `propext`, `Quot.sound` at most.
No `Classical.choice`, no `sorry`, no Mathlib. Imports `Computation.Rewriting` only.

## §3. Executable checks

`code/rust/math/information_theory/own_language.rs` runs the same checker outside Lean. Its tests repeat the
Lean fixtures and refusals, and a bounded census over 15 start words (length at most 3) and 119
rule systems with sides of length at most 2 over marks {0, 1}: all 49 one-rule systems, and a
sample of 70 two-rule systems (every fifth single rule paired with every seventh), which is not
every two-rule system. Every word that
breadth-first search reaches within 3 steps has an accepted certificate (10893 accepted
pairs), and every one-move certificate the checker accepts lands on a word the search reaches.
The census holds only at these bounds.

## §4. Admissions and limits

Admissions: Lean 4.33 core (S0); marks are `Nat`; the rule list is declared. Not here: a
checker for any judgement other than reach, a checker of the checker, or anything about the
Omega engine's build. The checker is sound and complete for the supplied rule system and
certificate language; it is not the Omega engine. Lean is still the host that checks this node; what is new is that the
checker is a Codex object, runs outside Lean, and Lean shows what its acceptance means.
