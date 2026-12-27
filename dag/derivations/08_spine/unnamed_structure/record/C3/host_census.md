# Host feature census

Audited sources are Omega Codex main at `0fe1da579f0bb67baf650fe6ee79447f995c61bc`
and the C2 module in this series. The rows include statements, proof operations and
features of the referenced fixtures when the proof uses them. They do not attempt
to list the entire transitive kernel dependency set.

| Mark | Feature |
|---|---|
| E | `Eq`, including transport, congruence or reflexivity |
| N | Negation, including `≠` where the row compares terms |
| B | `Bool`, its case analysis or constructor separation |
| D | `Prod`, including labelled ends |
| O | `Option` |
| Q | `Quot` or a kernel quotient dependency of extensionality |
| F | `funext` used directly or through the named helper. The kernel proof uses `Quot.sound`. |
| P | `Prop`, including proofs of `∃`, `∨`, implications and proof irrelevance |
| T | Object carriers in `Type` and constructions over them |
| U | A bundle or binder in `Type 1`, including equality between terms of `Type` |
| R | `Nat`, including `Fin n` indices and their proofs |

`Prop : Type` is an input at the carrier level. `PtdRel`, `Setting` and `Unpointed` live in
`Type 1`. Names of bundled objects in a proof use those universes. A numeral
only used as an index in an ordinary finite carrier is recorded as `R`.
The theorem census and the axiom census answer different questions. The
presence of a type former or of a negative proposition need not add a kernel axiom.

## PointingFloor

| Theorem | Features | Proof use |
|---|---|---|
| `edge_holds` | E P T | Reflexivity at both supplied coordinates. |
| `edge_least` | E P T | Rewrites both endpoints. |
| `edge_irrefl_iff` | E N P T | Diagonal relation against endpoint inequality. |
| `edge_oneway_iff` | E N P T | The reversed pair tests the two equalities. |
| `irrefl_iff_no_loop_map` | P T | Evaluates a Unit map, or builds a constant one. |
| `pointing_of_single_edge` | E P T | Projects coordinate equalities from the hypothesis. |
| `rebuild_a_iff` | E N P T | Uses the least-relation irreflexivity equivalence. |
| `rebuild_oneway_iff` | E N P T | Uses the reversal equivalence. |
| `oLoop_oneway` | E N P T R | Decided Fin 2 inequality. |
| `oLoop_not_a` | E N P T R | Diagonal at Fin 2 index 1. |
| `oLoop_d` | E N P T R | D_iff_ne with decided Fin 2 inequality. |
| `d2_no_back` | E N P T R | Decides the reversed entry at Fin 2. |
| `d2Bare_oneway` | E N P T R | Witness and the decided reversal. |
| `d2Bare_d` | E N P T R | D_iff_ne with decided Fin 2 inequality. |
| `k5_padoa` | E N P T U R | Both Fin 2 fixtures. The equality of relation carriers is an equality of types. |
| `k5_padoa_off_diagonal` | E N P T R | Finite off-diagonal table. |
| `path_irrefl` | E N P T R | Decides the Fin 3 table. |
| `path_no_edge_from_two` | E N P T R | Decides the outgoing row at Fin 3 index 2. |
| `path_no_edge_into_zero` | E N P T R | Decides the incoming column at Fin 3 index 0. |
| `k2_padoa` | E N P T U R | Carrier and relation equalities. The missing Fin 3 entries refute both maps. |
| `quiver_token` | E P T | Supplies a term of Oc. |
| `quiver_irrefl_iff` | E N P T | Uses equality of the two images at a loop. |
| `own_ends_noloop` | E N B D P T | Second projection and Bool.noConfusion. |
| `own_ends_bit_readout` | E N B D P T | Rewrites the two coordinates to different Boolean constructors. |
| `own_ends_a_o` | E N B D P T | Uses the token and the bit separation. |
| `quiver_is_glued` | E B D P T | Witness conversion uses labelled unshared ends. |
| `irrefl_iff_glue_separates` | E N B D P T | Reduces to quiver_irrefl_iff. |
| `not_ne_self` | E N B P | Exhausts the two Boolean cases. |
| `deck_invol` | E B D P T | Cases on the second coordinate. |
| `deck_fixed_point_free` | E N B D P T | Second-coordinate inequality. |
| `half_symm` | E P T | Involution transports the witness. |
| `half_never_oneway` | E N P T | Symmetry refutes a failed reverse relation. |
| `half_irrefl_iff` | E N P T | Equality of images and the loop equivalence. |
| `half_self_irrefl_iff` | E N P T | Uses the same place twice, with no observation function needed. |
| `half_a` | E N P T | Uses the supplied term and freeness. |
| `half_law_allows_reflexive` | E P T | Uses the identity partner map. |
| `half_of_quiver` | E B D P T | Boolean cases and orbit witnesses. |
| `quiver_reverse_iff` | E P T | Swaps the two equations in the occurrence witness. |
| `half_reverse_iff` | E B D P T | Commutes the disjunction of the two quiver relations. |
| `fwd_rev_quiver_differ` | E N B P T | Eliminates an equality of constructors. |
| `direction_not_recovered` | E N B D P T | Combines half_reverse_iff with the directed discrepancy. |

## Beginning

| Theorem | Features | Proof use |
|---|---|---|
| `related_are_ends` | E P T | Each witnessed quiver pair supplies two support witnesses. |
| `unoccupied_unrelated` | E N P T | A relation witness contradicts lack of support. |
| `isEnd_iff_glue` | E B D P T | Introduces a Boolean end tag and eliminates on it. |
| `supported_iff_glue_onto` | E B D P T | Pointwise use of isEnd_iff_glue. |
| `ofEnds_injective` | E B D Q P T | Quotient induction and Quot.sound. |
| `ofEnds_onto_iff_supported` | E B D Q P T | Quotient induction and representatives. |
| `support_can_fail` | E N B O P T | Option distinguishes none from both some values. |
| `rehouse_rel` | E P T | Uses the supplied injection and congrArg. |
| `rehouse_outside` | E N P T | A supported image lies in the range. |
| `rehouse_irrefl` | E N P T | Recovers equal source endpoints from equal images. |
| `merge_makes_loop` | E P T | A merged pair gives the diagonal witness. |
| `collapse_not_rehousing` | E N B D P T | Collapses both of the distinct labels to Unit. |
| `rehouse_supported_iff` | E P T | An injection preserves support on its range. |
| `own_ends_glue_id` | E B D P T | Eliminates on the end tag. |
| `own_ends_supported` | E B D P T | The image contains both labelled ends. |
| `own_ends_asymm` | E N B D P T | Reversing yields equal second projections of different tags. |
| `oneOcc_initial` | E B D F Q P T U | Factor on the Boolean tag and use funext for uniqueness. |
| `oneOcc_ne` | E N B D F Q P T U | Initiality plus the comparison with d2. |
| `oneOcc_edge_iff` | E B D F Q P T U | Initiality applied through initial_edge_iff. |
| `oneOcc_iso_d2` | E B D F Q P T U | Unique composites use the two initiality proofs. |
| `twoOccA_ne_twoOccB` | E N B D P T U | Evaluates both maps at one tagged end. |
| `twoOcc_not_initial` | E N B D P T U | Those two maps refute uniqueness at s2. |
| `not_forced_of_model` | N P U | Instantiates the supplied quantified predicate at the counterexample. |
| `oneOcc_bill` | E N B D P T U | Uses the inequality of the two end tags. |
| `oneOcc_no_third` | E N B D P T U | Cases on the Unit and the Bool fields. |
| `oneOcc_no_second_edge` | E N B D F Q P T U | Uses oneOcc_edge_iff. |
| `third_not_forced` | E N B D P T U | Uses oneOcc and the no-third proof. |
| `second_edge_not_forced` | E N B D F Q P T U | Uses oneOcc and its single-pair calculation. |
| `bill_leaves_open` | E N B P T U R | s2 allows the reverse pair. Fin 3 supplies the third-place case. |
| `ne_forced` | E N P T U | Transporting the asserted relation to a diagonal contradicts the bill. |
| `beginning_embeds` | E N B D P T U | Cases on the two tagged source ends, then uses ne_forced. |
| `step_oneway` | N P T R | Nat strictness excludes self-return and immediate reversal. |
| `step_carries_beginning` | E N B D P T U R | Strictness and beginning_embeds in the pointed instance. |
| `succ_step_raises` | E P R | Rewrites the state to the successor. |
| `loop_step_not_oneway` | N P T R | A Unit loop and constant Nat measure. |

## TwonessSupply

| Theorem | Features | Proof use |
|---|---|---|
| `not_two_of_atMostOne` | E N P T | AtMostOne contradicts the witness inequality. |
| `ne_iff_pred_separates` | E N P T | The forward predicate is equality with one end. |
| `ne_iff_irrefl_related` | E N P T | Least relation and diagonal transport. |
| `ne_iff_readout` | E N P T | The forward readout is the identity map. |
| `ne_iff_bool_embeds` | E N B P T | cond defines the map. Bool.noConfusion excludes a collapsed embedding. |
| `floor_supply_iff_bool_embeds` | E N B P T | Uses the preceding equivalences and constructor inequality. |
| `two_iff_bool_embeds` | E N B P T | Reads the two outputs of a Boolean embedding. |
| `ne_reflected` | E N P T | Congruence of the map. |
| `atMostOne_image` | E P T | Congruence at the sole point class. |
| `atMostOne_of_onto` | E P T | Obtains and rewrites preimages in Prop. |
| `two_of_onto` | E N P T | Lifts a distinct pair using two propositional preimages. |
| `no_irrefl_related_of_atMostOne` | E N P T | Transports a relation witness onto the diagonal. |
| `loop_terminal` | E F Q P T U | Uses funext and Unit reduction. |
| `one_point_quotient` | E P T U | A surjective map to loop. No Lean Quot type is used. |
| `two_reflected_by_hom` | E N P T U | Point preservation reflects inequality. |
| `forward_property_holds_of_loop` | P T U | Presents the collapse map to the hypothesis. |
| `two_not_from_forward_property` | E N P T U | Evaluates at loop. |
| `interp_atMostOne` | E D F Q P T | Inducts on codes. The arrow case uses funext. |
| `no_floor_on_code` | E N D F Q P T | Uses the whole code theorem, including the arrow case. |
| `atMostOne_subtype` | E P T | Subtype.ext and proof irrelevance. |
| `atMostOne_quot` | E Q P T | Quotient induction and congrArg of Quot.mk. |
| `atMostOne_sigma` | E P T | Dependent pair projections and transport. |
| `atMostOne_pi` | E F Q P T | Uses funext on dependent functions. |
| `sum_two` | E N P T | Sum constructor discrimination via nomatch. |
| `option_two` | E N O P T | Option constructor discrimination via nomatch. |
| `bool_two` | E N B P T | Bool.noConfusion. |
| `prop_two` | E N P T | Transports the proof of True into False. |
| `unit_ne_empty` | E N P T U | Transports the term of Unit into Empty. The equality is between types. |
| `propSetting_a` | N P T U | Contradiction of a proposition and its negation. Prop serves as the carrier. |
| `label_ends_irrefl_iff` | E N D P T | Second projection and an inhabited occurrence sort. |
| `label_ends_need_two` | E N D P T | Instantiates the inhabitance condition. |
| `boolSeparation_wlem` | E N B P T | Decidable equality into Bool and propext for True/False comparisons. |
| `boolSeparation_of_boolComp` | E N B P T | Uses a Boolean characteristic function for x = a. |
| `bool_separates_of_decidableEq` | E N B P T | Uses the supplied decision procedure and Boolean readout. |

## C2 UnnamedStructure

| Theorem | Features | Proof use |
|---|---|---|
| `occurrence_forgets_labels` | E Q P T | Quot.sound at the swapped representative. |
| `occurrence_iff_ends` | E N Q P T | Quotient induction. The inverse proof packages the selected orbit in Prop. |
| `relation_iff_ends` | E N F Q P T | Uses an equality decision to define the partner. Rewrites across a decidable selector and proves graph equivalence. See axiom output for the tactic dependency. |
| `unique_occurrence` | E Q P T U | Quotient induction over the single orbit and Quot.sound. |
| `raw_maps_not_unique` | E N P T U | Evaluates the swapped map at an inhabited end. |
| `unique_map_class` | E N Q P T U | Equality decisions build a representative. Orbit coverage and Quot.sound identify both possible readings. |
| `no_invariant_selection` | E N B P T U | Tests the concrete Bool model and its free self-swap. |
| `orient_initial` | E N F Q P T U | Uses decidable equality to define the map and funext for uniqueness. |
| `oriented_iso_oneOcc` | E N B D F Q P T U | Composes the initiality proofs, including the Unit × Bool comparison. |
| `extraction_iff_binary_selection` | E N D P T | Selects in a fibre of pairs or forgets the second coordinate. Product extensionality relates the predicates. |
| `binary_selection_implies_unique_choice` | E N B D P T | Duplicates each unique answer with a Bool tag. |
| `partner_supported` | E N P T U | Freeness excludes the singleton. A partner witnesses full support. |
| `rehouse_partner` | E P T U | The map's injectivity recovers the two original equations. |
| `iso_bool` | E N B P T U | Cases on the Bool presentation and the coverage proof in Prop. |
| `selection_orients` | E N B F Q P T U | Uses selected labels to decide host equality and invokes orient_initial. |

## C2 Presentations

| Theorem | Features | Proof use |
|---|---|---|
| `bool_graph_iff_s2` | E B P | Four Boolean cases, with constructor separation in the false cells. |
| `free_single_orbit_is_involutive` | E N P T | Coverage of the second iterate and freeness at the partner force a return. |
| `occurrence_independent` | E N Q P T | Coverage identifies the two selected ends either directly or after exchange. |
| `occurrence_roundtrips` | E N F Q P T | Quotient induction and soundness. Decided equality evaluates the partner on each end and funext compares the functions. |
| `maps_to_bool_iff_decidable` | E N B Q P T U | Quotient induction extracts a representative in Prop. An equivariant map into Bool separates the ends, so Boolean equality decides source equality. |
