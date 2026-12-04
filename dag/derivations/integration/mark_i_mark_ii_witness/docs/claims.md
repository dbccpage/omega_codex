# Claims

One row is one claim. "Proved" means a Lean theorem in `../lean4/` whose type is the statement, Lean core only, with axioms among `propext` and `Quot.sound` or with none. The axiom list for this pass is in `run.md`. "Refuted" means the original sentence, read as stated in the evidence column, has a counterexample of that kind. "Owed" means no such theorem and no such counterexample. "Checked on that scope" is not used as a strongest status here: every finite statement that was checked in Rust also has a matching Lean theorem. The Rust tests are the scope check beside the proof.

Authority for every row is proposed. No row is inserted into `dag/derivation_dag.json`. The provenance record's authority effect remains none.

The run column is the same for the finite rows: `lake build` in `../lean4/` and `cargo test --offline` on `../code/Cargo.toml`, recorded in `run.md`. Owed rows were read and then stopped because the text does not fix a finite statement.

## Proved

| Id | Statement | Evidence | Run | Authority |
| --- | --- | --- | --- | --- |
| P1 | Narrowed. On `Fin 2`, `Pair` is irreflexive, and `Pair x y` holds exactly when `x = 0` and `y = 1`. Original inventory: "two data, one binary form, one instance `(0, 1)`, one irreflexivity law." | Lean `orientedPairIrrefl`, `orientedPairOnlyInstance`. Rust `oriented_pair_is_irreflexive_and_has_one_instance`, carrier `{0, 1}`. | See `run.md`. | Proposed proved for the narrowed statement. Not a new DAG node. |
| P2 | Narrowed. `Push Pair collapse` is not irreflexive. Original: "Identifying the two sides makes `R(x, x)`. The law fails." | Lean `identifyingEndpointsMakesALoop`. Same shape as DER-01 `identified_witness_violates_irrefl`. Rust `identifying_endpoints_makes_a_loop`. | See `run.md`. | Proposed proved for the narrowed statement. DER-01 already records the general shape. This paper does not discharge anything further. |
| P3 | `Sym` is irreflexive, `Sym 0 1`, `Sym 1 0`, and `0 ≠ 1`. | Lean `forgettingOrderIsNotOneBlob`. DER-01 `S2_irrefl` is the symmetric irreflexive relation on `Bool`. Rust `forgetting_order_is_not_one_blob`. | See `run.md`. | Proposed proved. |
| P4 | `SelfLoop` implies its swap, `SelfLoop 0 0`, and `SelfLoop` is not irreflexive. | Lean `reciprocityPermitsALoop`. The one-point shape is DER-01's neighborhood, and `symm_selfdiff_consistent` in the Genesis `PrimDiff` file is a symmetric loop on `Unit`. Rust `reciprocity_permits_a_loop`. | See `run.md`. | Proposed proved. |
| P5 | Narrowed. If `r` is irreflexive and `r a b`, then `a ≠ b`. The type `α` is supplied. Original philosophical reading, that the occupants were not independently identified, is O1 and is not this theorem. | Lean `irreflRelatedMeansUnequal`. Same statement as DER-01 `irrefl_witness_ne`. Rust `irreflexive_related_points_differ` on `Pair` and `Sym` only. | See `run.md`. | Proposed proved for the narrowed statement. |
| P6 | Some pair fails `LoopOnly`, and `LoopOnly` is not irreflexive. | Lean `exclusionDoesNotYieldIrrefl`. Rust `exclusion_does_not_yield_irreflexivity`, three of the four pairs excluded. | See `run.md`. | Proposed proved. |
| P7 | `Role.payer ≠ Role.payee`, and both map to the single value of `Unit`. | Lean `twoRolesOneOccupant`. Rust `two_roles_share_one_occupant` on codes `0` and `1`. | See `run.md`. | Proposed proved. |
| P8 | The four poles `⟨0,0⟩`, `⟨0,1⟩`, `⟨1,0⟩`, `⟨1,1⟩` have pairwise distinct fillers; each incidence has distinct sides; distinct incidence indices give distinct fillers. | Lean `fourPolesStayDistinct`, `localSidesDiffer`, `distinctIncidencesDiffer`. The split between local inequality and recurrence is the shape of `same_local_identity_different_recurrence` in `fm/lean/IncidenceIdentity.lean`. Rust `four_poles_do_not_collapse_to_two_occupants`. | See `run.md`. | Proposed proved for this model. It does not prove O8. |
| P9 | Narrowed. For any propositions, the three bridges and all four premises yield `False`. | Lean `bridgesAndAllFourAreImpossible`. Rust census of 64 assignments, zero models. | See `run.md`. | Proposed proved for the skeleton. The bridges are not derived. |
| P10 | Narrowed. Each choice of which one premise to drop has an assignment satisfying the bridges and the other three premises. The drop of the third also has `C` and not `D`. | Lean `dropP1Realizable`, `dropP2Realizable`, `dropP3Realizable`, `dropP4Realizable`. Rust `conditional_bridges_have_no_full_model_and_each_deletion_does`. | See `run.md`. | Proposed proved for the skeleton. |
| P11 | There are propositions `A` and `B` with `A → B`, `B → A`, and not both. | Lean `reciprocalLoopCanFail`. Rust assignment `(false, false)`. | See `run.md`. | Proposed proved. |
| P12 | There are propositions `A` and `B` with both implications and `A ↔ B`. | Lean `reciprocalLoopNeedNotSeparate`. Rust equivalent Boolean sides. | See `run.md`. | Proposed proved. |
| P13 | There are propositions `A` and `B` with both implications and both true. | Lean `reciprocalLoopCanHold`. Rust assignment `(true, true)`. | See `run.md`. | Proposed proved. |

## Refuted

| Id | Statement | Evidence | Run | Authority |
| --- | --- | --- | --- | --- |
| R1 | Original, `mark_semantics_note.md`: forgetting the order of `(0, 1)` returns to "two names, one blob." Read as: `Sym` does not keep two unequal points. | Counterexample P3. | See `run.md`. | Proposed refuted for that reading. The received README already records the correction. |
| R2 | Original, local-noncollapse note: reciprocity alone delivers noncollapse. Read as: every symmetric relation is irreflexive. | Counterexample P4. The same note already says reciprocity does not deliver it. The sentence it warns against is still false. | See `run.md`. | Proposed refuted. |
| R3 | Role-distinctness excludes a shared occupant. The local-noncollapse note denies this. Read as: `payer ≠ payee` implies the two names have different `Unit` values. | Counterexample P7. | See `run.md`. | Proposed refuted. |
| R4 | A nonempty exclusion profile yields anti-co-occupancy. Read as: if some pair is unrelated, the relation is irreflexive. | Counterexample P6. | See `run.md`. | Proposed refuted for relations. |
| R5 | Local nonidentity entails that the participants are exactly two. | Counterexample P8: four distinct fillers. | See `run.md`. | Proposed refuted for this entailment. |
| R6 | Closing a dependence into a loop establishes consistency, existence of the two sides, or their separation. The discussion denies this. | P11 against consistency and against existence; P12 against separation; P13 shows the sides can also hold, so the loop does not decide. | See `run.md`. | Proposed refuted for propositional loops. |

## Owed

| Id | Statement | Evidence | Run | Authority |
| --- | --- | --- | --- | --- |
| O1 | Can witness, witnessed, and their relation be articulated without first supplying independently identified participants, or importing two positions, repetition, retention, comparison, and a boundary from the external writing? | No finite statement. `provenance.json` records the question and sets `theorem_claim` to false. | Read. Stopped. A formal statement would add structure the question does not fix. | Proposed owed. Not inserted. Linked as documentation context to DER-01, DER-02, OWE-03, OWE-07, DER-250. |
| O2 | Transfer: a contrast ineliminable from an adequate articulation of witness is constitutive of witness. | The bounded response calls it an independent premise. No derivation is given. | Read. Stopped. | Proposed owed. Prose agreement is not a proof. |
| O3 | Constitutive contrast is part of what witness is. | The adopted record leaves it open. No profile is constructed. | Read. Stopped. | Proposed owed. |
| O4 | Witness lacks discriminatory ability as a theorem, rather than as a stipulation. | The record says the denial is a stipulation. | Read. Stopped. | Proposed owed. The stipulation is not evidence that the ability is impossible. |
| O5 | Mark II is what the seed already has. | The note asserts it. The received README calls it an interpretation. This pass did not derive the exhibit from an opaque seed. | Read. Stopped. | Proposed owed. |
| O6 | Denotation is already a container. | Metaphor in the note. No mathematical statement. | Read. Stopped. | Proposed owed. |
| O7 | There is no object in `19L57G1` named Mark II. | The note asserts it. This pass did not search that repository. | Read. Stopped. The checkout does not contain that search. | Proposed owed. |
| O8 | The restriction of sameness to the two poles of one incidence is principled rather than stipulated. | P8 is a model of a restriction, not a proof that the restriction is forced. The cross-incidence note leaves the choice open. | Read. Stopped after P8. | Proposed owed. |
| O9 | Grounding-in-relata is the only premise that forces local nonidentity to spread across incidences. | No argument rules out every other premise. | Read. Stopped. | Proposed owed. The word "only" is unsupported. |
| O10 | Failing to establish inequality does not establish equality. | Correction in the received README. A proof that uses `Fin` equality would spend the comparison the correction withholds. `PrimDiff.meta_diff_without_assertion` is a different fact: an empty relation beside `false ≠ true`. | Read the theorem. Stopped. It does not have the type of this correction. | Proposed owed. |
| O11 | Witness requires constitutive contrast. | The short argument's second step is marked contestable by its author. | Read. Stopped. | Proposed owed. |
| O12 | The four glyphs display obtaining and non-obtaining. | The discussion's first qualification says the experiment has not granted that reading. No separate counter-model was built. | Read. Stopped. | Proposed owed. Not adopted, and not refuted by a counterexample in this pass. |
| O13 | Reciprocal constitution requires noncollapse without identified participants, discriminatory ability, or a third certifier. | The discussion poses this as a question. P11–P13 show a propositional loop does not settle it. | Read. Stopped. | Proposed owed. |
| O14 | The identity of indiscernibles is unavailable here and supplies no positive result. | Remark in the local-noncollapse note. Not formalized. | Read. Stopped. | Proposed owed. |
| O15 | Deleting anti-co-occupancy loses noncollapse, and deleting nothing else does, as a claim beyond the relation counterexample. | P6 shows one exclusion that is not irreflexivity. The note's full deletion set is not formalized. | Read. Stopped after P6. | Proposed owed for the slogan. P6 stands on its own. |
| O16 | The side-free control and the oriented-boundary closure do not make the reciprocal proposal impossible. | Citation in the discussion. Those source files were not re-opened in this pass. | Read the citation. Stopped. | Proposed owed for this pass. |
| O17 | Articulatory contrast is established, as a formal result. | It is a record about the writer, not a checked statement. | Read. Stopped. | Proposed owed as a formal claim. |
| O18 | Nothing crosses. The outside contributes which continuation remains, and the structure contributes what the continuations are. | Initial response, opening answer. No equations with defined symbols beyond the later formula, which is O23. | Read. Stopped. | Proposed owed. |
| O19 | What is supplied is constraint, not presentation. | Initial response. "Constraint" and "presentation" are not given a finite carrier. | Read. Stopped. | Proposed owed. |
| O20 | Denying a container removes a background and leaves asymmetry. | Table in the initial response. "Asymmetry" is not a stated relation. | Read. Stopped. | Proposed owed. |
| O21 | Denying a view from nowhere removes a vantage and leaves exteriority. | Same table. | Read. Stopped. | Proposed owed. |
| O22 | Transmission, resemblance, pure internal construction, and information transfer each re-import a container or a vantage. | Four paragraphs. No formal bridge is defined, so "re-import" cannot be checked. | Read. Stopped. | Proposed owed. |
| O23 | A realised continuation lies in `A(S) ∩ C`, and the four listed properties hold. | The formula uses `S`, `A(S)`, `C`, and `σ` without a carrier, a membership test, or a definition of effectiveness. | Read. Stopped. The intersection sign is not yet a mathematical object. | Proposed owed. |
| O24 | The five thresholds are distinct and ordered as listed. | Table: differential effect, registration, availability, identification, re-identification. No predicate defines them. | Read. Stopped. | Proposed owed. |
| O25 | Exteriority is exactly the conjunction of non-cancellability, structured dependence, and independent recurrence, and no one conjunct suffices. | Three conditions, informally stated. "Exactly" is not shown. | Read. Stopped. | Proposed owed. |
| O26 | Unpredictability is not the mark of exteriority. | Correction in the initial response. No predicate. | Read. Stopped. | Proposed owed. |
| O27 | An attribution of exteriority needs an off-diagonal witness, which a retained state can be. | The response argues that a dyad cannot close. The dyad is not specified as a finite structure in the text. P8 is not that argument. | Read. Stopped. | Proposed owed. |
| O28 | The tests do not yield a Cartesian proof of an independent outside, because a coordinated simulation would pass them. | Concession in the text. The tests are O25, which is unformalized, so the concession has no theorem. | Read. Stopped. | Proposed owed. |
| O29 | Sameness is route-independence of a constraint profile, not similarity of inputs. | Definitional proposal. "Route" is not defined. | Read. Stopped. | Proposed owed. |
| O30 | Relevance splits into openness, precariousness, and installed criteria, with the stated yields. | Table. No formal yield. | Read. Stopped. | Proposed owed. |
| O31 | The account gives admissibility, not uniqueness. | Concession. No uniqueness theorem is stated finely enough to refute or prove. | Read. Stopped. | Proposed owed. |
| O32 | The account does not explain phenomenal presentation. | Concession. No statement of phenomenal presentation is given. | Read. Stopped. | Proposed owed. |

Counted from this table: proved 13, refuted 6, owed 32. Checked on that scope as a strongest status: 0. Each of P1–P13 was also checked by the Rust test named in its row.
