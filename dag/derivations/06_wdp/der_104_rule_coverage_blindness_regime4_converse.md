---
id: "DER-104"
code: "L57-RULE-COVERAGE-BLINDNESS-REGIME4-CONVERSE"
title: "Rule Coverage Blindness on Regime4 and the Failed Converse of Rule-Separation Implies separable4"
stage: "06_wdp"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
uuid: "b2c35532-bcd4-59bb-a4a5-de1f314904fe"
spine_rung: "2"
dag_layer: "3_POST_SEAL_SEPARATION_AND_RETENTION"
parents:
  - "OWE-01"
  - "DER-06"
  - "DER-07"
children: []
ledger_rows:
  - "N12"
  - "N17"
lean_module: "RuleCoverageBlindness"
lean_file: "fm/lean/Studies/RuleCoverageBlindness.lean"
receipt: "dag/derivations/06_wdp/evidence/lean_receipts/rule_coverage_blindness_verification.json"
lean_theorems:
  - "covered_context_identifies"
  - "full_coverage_no_rule_separation"
  - "countermodel_explicit"
  - "covered_separable4"
  - "covered_not_rule_separated"
  - "rule_separation_converse_false"
  - "no_rules_separates"
  - "uncovered_rule_still_separates"
  - "sealed_blind_where_covered_bool"
  - "sealed_reads_admission_bool"
  - "rival_exists_bool"
  - "rival_agrees_bool"
  - "separatesAt_eq_readsAt_bool"
  - "behaviour_determines_separation_bool"
  - "sealed_behaviour_bool"
  - "admission_only_behaviour_bool"
  - "reading4_complete"
  - "tables_complete_bool"
  - "sixteen_readings_four_behaviours_bool"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g10/tests/test_rule_coverage_blindness_mutations.rs"
  - "code/rust/tests/spine/distinction.rs"
rust_oracle: "code/rust/math/information_theory/distinction.rs"
test_tiers:
  unit: "code/rust/tests/spine/distinction.rs"
  integration: "code/rust/tests/spine/distinction.rs"
  e2e: "code/rust/tests/spine/distinction.rs"
  mutation: "code/rust/checks/checks_g10/tests/test_rule_coverage_blindness_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-104: Rule Coverage Blindness on Regime4 and the Failed Converse of Rule-Separation Implies separable4

## §1. Mathematical Statement

### 1.1 Scope, source and layer

Node `DER-104` (`L57-RULE-COVERAGE-BLINDNESS-REGIME4-CONVERSE`), bucket `DERIVED`, status `LEAN4_AND_PYTHON_VERIFIED`, DAG layer `3_POST_SEAL_SEPARATION_AND_RETENTION`. In `../08_spine/codex_spine.md` it is a derived node of rung 2 (Distinction).

- **Layer of the claim**: formal distinction (the layer named in the DAG statement). No operational specification and no performed witnessing is stated.
- **Source**: Core-only reconstruction of `19L57G1@217130a:research/limit_and_observer/lean/LimitObserver.lean`. The module imports `MinimalSeparation` (DER-06) and uses `Regime4`, `Ctx4`, `plug4`, `wfCtx4`, `derivable4`, `separable4` and `derivableWithRules`. The regime-level statements have no legacy counterpart.

### 1.2 Statement as registered in the DAG

The statement field of the node in `dag/derivation_dag.json`, verbatim:

> In fm/lean/Studies/RuleCoverageBlindness.lean: (core-only reconstruction of 19L57G1@217130a:research/limit_and_observer/lean/LimitObserver.lean; formal distinction): states that a context whose form is in the rule list identifies every pair of data under derivableWithRules, that full form coverage removes all rule-separation (covered_context_identifies, full_coverage_no_rule_separation), and that the converse of separableWithRules_implies_separable4 is false, with the explicit regime coveredRegime = (2 data, forms [1], insts [(0,[0])]) where separable4 holds for (0,1) and the rule list [0] separates no pair (countermodel_explicit, covered_separable4, covered_not_rule_separated, rule_separation_converse_false). Negative fixtures: no_rules_separates and uncovered_rule_still_separates (empty or non-covering rule list still separates). Bool-level facts, labelled as not regime results: sealedDerivable c a = c || a is blind where covered and reads admission where uncovered, the admission-only rival separates where sealed identifies and agrees where coverage is absent, behaviour determines separation, and the 16 enumerated truth tables give exactly 4 behaviours with 4 preimages each (decide). Differences from the source: the regime-level statements have no legacy counterpart; the Bool-level readout (coverage, admission) is a chosen abstraction. OPEN: a characterisation of all separable4-but-not-rule-separated triples is not given; no minimum is claimed.

### 1.3 What is supplied

Admissions named on the node and the owed node that provides each (admissions catalog of the DAG):

- `S0_lean_core_host`, provided by `OWE-01` (Constructive Type-Theoretic Host Substrate (S0)).

Supplied in the statements themselves, without a catalog key:

- The `Regime4` carrier of DER-06 (a number of data, a list of form arities, a list of instances, a list of requirements) and its context family.
- A rule list `rules : List Nat` of form indices, with `derivableWithRules r rules i := i ∈ r.insts ∨ i.1 ∈ rules`: a form in the rule list makes every instance of that form derivable.
- The fixtures `coveredRegime` and `holeCtx`.
- The Bool-level readout `(coverage, admission)`, a chosen abstraction.

### 1.4 Definitions

- `separable4 r d d' := ∃ c, wfCtx4 r c ∧ ¬ (derivable4 r (plug4 c d) ↔ derivable4 r (plug4 c d'))`, from DER-06.
- Rule-separation of `d`, `d'` under `rules`: `∃ c, wfCtx4 r c ∧ ¬ (derivableWithRules r rules (plug4 c d) ↔ derivableWithRules r rules (plug4 c d'))`.
- `coveredRegime := ⟨2, [1], [(0, [0])], []⟩`: two data, one unary form, the one instance of form 0 at datum 0, no requirements. `holeCtx := ⟨0, [none]⟩`.
- Bool level: `sealedDerivable c a := c || a`, `admissionOnly _ a := a`, `separatesAt b c bi bj := b c bi != b c bj`, `readsAt b c := b c false != b c true`, `behaviour b := (readsAt b false, readsAt b true)`.

### 1.5 Results

1. **A covered context identifies every pair.** If the form of a context is in the rule list, then `derivableWithRules r rules (plug4 c d) ↔ derivableWithRules r rules (plug4 c d')` for all `d`, `d'` (`covered_context_identifies`). If every form index of the regime is in the rule list, no pair is rule-separated (`full_coverage_no_rule_separation`).
2. **The converse of `separableWithRules_implies_separable4` is false.** In `coveredRegime` the context `holeCtx` is well formed, derivable at datum 0 and not at datum 1 (`countermodel_explicit`), so `separable4 coveredRegime 0 1` (`covered_separable4`); with the rule list `[0]` no pair is rule-separated (`covered_not_rule_separated`). Hence the statement "for all `r`, `rules`, `d`, `d'`, `separable4 r d d'` implies rule-separation" is refuted (`rule_separation_converse_false`).
3. **Negative fixtures at regime level.** With the empty rule list, and with the non-covering rule list `[1]`, the pair (0, 1) is still rule-separated in `coveredRegime` (`no_rules_separates`, `uncovered_rule_still_separates`).
4. **Bool-level facts, labelled in the module as not regime results.** `sealedDerivable` is blind where covered and reads admission where uncovered (`sealed_blind_where_covered_bool`, `sealed_reads_admission_bool`); the admission-only rival separates where the sealed readout identifies, and agrees where coverage is absent (`rival_exists_bool`, `rival_agrees_bool`); behaviour determines separation (`separatesAt_eq_readsAt_bool`, `behaviour_determines_separation_bool`, `sealed_behaviour_bool`, `admission_only_behaviour_bool`); the 16 enumerated truth tables give exactly 4 behaviours with 4 preimages each (`reading4_complete`, `tables_complete_bool`, `sixteen_readings_four_behaviours_bool`).

### 1.6 What is forced and what is admitted

**Forced, given the admissions.** Given `Regime4` and the rule extension: coverage of a form removes every separation that context could make (item 1), and the implication from separability to rule-separation fails (item 2) on an explicit regime. Both are forced by the definition of `derivableWithRules`.

**Admitted.** The carrier and context family of DER-06, the rule list, the fixtures, and the Bool-level abstraction of item 4, whose statements are labelled as Bool-level and are not statements about regimes.

### 1.7 What this node does not show

- **OPEN:** a characterisation of all triples (regime, rule list, pair) that are `separable4` and not rule-separated is not given. One explicit triple is exhibited.
- No minimum is claimed. `coveredRegime` is an explicit countermodel; it is not stated to be smallest in any comparison class.
- The Bool-level statements of item 4 do not transfer to regimes by any theorem of this module.
- "Blindness" names item 1 (a covered context reads every datum alike). It is not a statement about an observer acting or failing to act.

## §2. Formal Proof Correspondence

### 2.1 Module and receipt

- **Module**: `RuleCoverageBlindness`, file `fm/lean/Studies/RuleCoverageBlindness.lean`.
- **Imports**: `MinimalSeparation`. No Mathlib.
- **Receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/rule_coverage_blindness_verification.json`, `verified: true`, toolchain `leanprover/lean4:v4.33.0`.
- **Source hash in the receipt**: `d6264c94595882bf3fd61c2636eb965affa1134006d892b1c83030eee40b44b0` (equal to the SHA-256 of the file when this paper was written).
- **Theorems**: the receipt checks 19 theorems of the module; 19 are bound to this node in the DAG.

### 2.2 Main statements, quoted from the Lean source

The statements below are copied from the module, up to the `:=` that begins each proof.

```lean
theorem covered_context_identifies (r : Regime4) (rules : List Nat) (c : Ctx4)
    (hcov : c.form ∈ rules) (d d' : Nat) :
    derivableWithRules r rules (plug4 c d) ↔ derivableWithRules r rules (plug4 c d')

theorem full_coverage_no_rule_separation (r : Regime4) (rules : List Nat)
    (hcov : ∀ k, k < r.forms.length → k ∈ rules) (d d' : Nat) :
    ¬ ∃ c : Ctx4, wfCtx4 r c ∧
      ¬ (derivableWithRules r rules (plug4 c d) ↔
          derivableWithRules r rules (plug4 c d'))

theorem countermodel_explicit :
    wfCtx4 coveredRegime holeCtx ∧
    derivable4 coveredRegime (plug4 holeCtx 0) ∧
    ¬ derivable4 coveredRegime (plug4 holeCtx 1)

theorem covered_separable4 : separable4 coveredRegime 0 1

theorem covered_not_rule_separated (d d' : Nat) :
    ¬ ∃ c : Ctx4, wfCtx4 coveredRegime c ∧
      ¬ (derivableWithRules coveredRegime [0] (plug4 c d) ↔
          derivableWithRules coveredRegime [0] (plug4 c d'))

theorem rule_separation_converse_false :
    ¬ ∀ (r : Regime4) (rules : List Nat) (d d' : Nat), separable4 r d d' →
      ∃ c : Ctx4, wfCtx4 r c ∧
        ¬ (derivableWithRules r rules (plug4 c d) ↔
            derivableWithRules r rules (plug4 c d'))

theorem no_rules_separates :
    ∃ c : Ctx4, wfCtx4 coveredRegime c ∧
      ¬ (derivableWithRules coveredRegime [] (plug4 c 0) ↔
          derivableWithRules coveredRegime [] (plug4 c 1))

theorem uncovered_rule_still_separates :
    ∃ c : Ctx4, wfCtx4 coveredRegime c ∧
      ¬ (derivableWithRules coveredRegime [1] (plug4 c 0) ↔
          derivableWithRules coveredRegime [1] (plug4 c 1))
```

### 2.3 Axiom dependencies as recorded in the receipt

Allowed axioms for the module in the receipt: `Quot.sound`, `propext`. The receipt lists, for each theorem, the axioms its proof term depends on. No theorem bound to this node depends on `Classical.choice` or `sorryAx`.

- **No axioms** (10): `covered_context_identifies`, `sealed_blind_where_covered_bool`, `sealed_reads_admission_bool`, `rival_exists_bool`, `rival_agrees_bool`, `separatesAt_eq_readsAt_bool`, `behaviour_determines_separation_bool`, `sealed_behaviour_bool`, `admission_only_behaviour_bool`, `sixteen_readings_four_behaviours_bool`
- **`Quot.sound`** (1): `reading4_complete`
- **`Quot.sound`, `propext`** (6): `countermodel_explicit`, `covered_separable4`, `covered_not_rule_separated`, `rule_separation_converse_false`, `no_rules_separates`, `uncovered_rule_still_separates`
- **`propext`** (2): `full_coverage_no_rule_separation`, `tables_complete_bool`

## §3. Computational Complexity / Mechanics

### 3.1 Checks bound to this node in the DAG

- `scripts/check_primitive_difference.py`: builds the scoped Lean module with the pinned toolchain and records every theorem's axiom dependencies; it produces the receipt of §2.
- `tests/test_rule_coverage_blindness_mutations.py`: statement mutations of the Lean module; each mutant must fail to compile. Gated by `OMEGA_TEST_LEAN_MUTATIONS=1`.

The Python checks use the standard library only. The Lean statements are checked by the Lean kernel; the finite computations, where present, are exhaustive over the finite sets they state, in exact integer or Boolean arithmetic.

### 3.2 Harness fields of the front matter

`scripts/audit_wdp_derivation_papers.py` requires every paper in this directory to name a `python_oracle` under `code/python/` and four `test_tiers`. The fields above name the shared harness that sibling papers of this stage use (`code/python/src/wdp/genesis_and_sn.py` and its tiers). That harness does not compute any statement of this node: a search of `code/` for the module name `RuleCoverageBlindness` finds nothing. The checks that bear on this node are those of 3.1 and the receipt of §2.

## §4. Falsification Criteria / Negative Controls

### 4.1 Falsification boundary

The receipt records the SHA-256 of the source file, the toolchain and the axioms of each theorem. The node's Lean claim fails if a bound theorem is removed or renamed, if its statement no longer compiles, or if it acquires an axiom outside `Quot.sound`, `propext`. A statement mutation that still compiles means the theorem did not carry the content this paper attributes to it. Passing checks support the statements of §1.5 in the declared setting and nothing in §1.7.

### 4.2 Negative controls and countermodels

- `no_rules_separates` and `uncovered_rule_still_separates` show that the loss of separation in item 2 comes from coverage of the form and not from the presence of a rule list.
- `rival_exists_bool` exhibits a readout that separates where the sealed one does not.
- Statement mutations: `tests/test_rule_coverage_blindness_mutations.py`; each mutant must fail to compile.

### 4.3 DAG edges

Parents (edges into this node):

- `OWE-01` (requires_admission; OWED): Constructive Type-Theoretic Host Substrate (S0). Lean core host admission S0 for the core-only module.
- `DER-06` (derives; DERIVED): Pruned 4-Tuple Regime4, Mention Irrelevance, Permutation Invariance, and Kernel Bridge. Builds on Regime4, separable4 and derivableWithRules from MinimalSeparation.
- `DER-07` (derives; DERIVED): Unary Separator Uniqueness at Cost 2 and Zero-Unary-Weight Three-Item Countermodel (OQ-04 / RT-01). Attached by the slice spec; shares the MinimalSeparation Regime4 setting.

Children (edges out of this node):

- None. The node is a leaf of the DAG at the time of writing.
