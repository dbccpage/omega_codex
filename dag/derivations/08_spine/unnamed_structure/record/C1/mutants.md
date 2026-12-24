# C1 statement mutations

All 15 statements below are false. Their negations compile in
[Mutants.lean](../../../../../../fm/lean/ProofChecks/Research/UnnamedStructure/C1/Mutants.lean). The files in [mutants/](mutants) attempt the
modified statements using the corresponding original result or result component.
Each attempt returned exit code 1 with a type-check error. The complete diagnostic
output is in [checks.txt](checks.txt); [verification.json](verification.json)
records the run and source hashes.

There are 15 research theorems and 15 certificate theorems. Each row covers the
research theorem and its `Mutants.refutesMnn` certificate. For the certificate,
the mutation drops the outer negation, producing exactly the same Mnn. This
accounts for every named C1 theorem without treating a proof-only failure as
evidence of falsity. The pinned, imported C2 theorems are not new C1 declarations.

| Mutant | Research theorem | False statement/change | Checked falsity certificate | Result |
|---|---|---|---|---|
| M01 | `local_iff_initial` | `∀ P, localBill P ↔ ¬ Initial P`; negate the universal property | `refutesM01`: oneOcc is both local and initial | REJECTED, exit 1 |
| M02 | `arbitrary_collapse` | Drop target-bill satisfiability: for every B,C on Unit, satisfiable C gives arbitrary interpretation of B from C | `refutesM02`: B=False, C=True | REJECTED, exit 1 |
| M03 | `interpretation_preorder` | Reverse the transitive conclusion to `C ⪯ A` | `refutesM03`: A=B=trivialBill, C=localBill | REJECTED, exit 1 |
| M04 | `build_invariants` | Drop input equality: every Build result has equal designated points | `refutesM04`: the keep construction on oneOcc | REJECTED, exit 1 |
| M05 | `grammar_does_not_collapse` | Reverse the admitted interpretation: `localBill ⪯ trivialBill` | `refutesM05`: grammar obstruction from loop | REJECTED, exit 1 |
| M06 | `oneOcc_nontrivial` | Replace oneOcc by loop in its local-model conclusion | `refutesM06`: initial objects have distinct designated points | REJECTED, exit 1 |
| M07 | `oneOcc_not_atom` | Drop the negation: `Atom (fun _ => True) localBill` | `refutesM07`: the spareBill obstruction | REJECTED, exit 1 |
| M08 | `spareBill_rehousing` | Drop Housing: `∀ P Q, spareBill P ↔ spareBill Q` | `refutesM08`: spare models the bill, loop does not | REJECTED, exit 1 |
| M09 | `oneOcc_no_container` | Replace oneQuiver by its Option enlargement | `refutesM09`: none is unoccupied | REJECTED, exit 1 |
| M10 | `injection_adds_unoccupied` | Remove the negation of support in that enlargement | `refutesM10`: none is unoccupied | REJECTED, exit 1 |
| M11 | `oneOcc_local` | Replace oneOcc by s2 in the local-model conclusion | `refutesM11`: s2 is not initial | REJECTED, exit 1 |
| M12 | `beginningBill_not_local` | Remove the negation: `Local beginningBill` | `refutesM12`: the checked symmetric countermodel | REJECTED, exit 1 |
| M13 | `oneOcc_not_noOrder` | Remove the negation: `NoOrder oneOcc` | `refutesM13`: the reverse relation is absent | REJECTED, exit 1 |
| M14 | `oneOcc_reflective_bool` | Replace d2 by loop in the host-model conclusion | `refutesM14`: loop fails localBill | REJECTED, exit 1 |
| M15 | `u0_scope` | Negate the Boolean model's inhabitance | `refutesM15`: false supplies an inhabitant of the C2 Boolean carrier | REJECTED, exit 1 |

All research names are in `UnnamedStructure.C1`; all certificate names are in
`UnnamedStructure.C1.Mutants`. Each has an explicit `#print axioms`.
The [research](Yardstick.axioms.txt) and [certificate](Mutants.axioms.txt) axiom reports and the runner restrict
dependencies to `propext` and `Quot.sound`. No new logical axiom is declared.
