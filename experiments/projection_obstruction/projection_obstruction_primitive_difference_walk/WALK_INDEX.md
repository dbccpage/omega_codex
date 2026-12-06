# Walk index — from a raw difference to the projection toolkit

This is a working index, not a finished proof that the list is complete.
Every row is one lift in the symbol game: a name, an invariant, the note,
and the candidate Lean from the 2026-08-18 night walk.

The machine this is for only gets two jobs after a leftover is named:
clear it, or add structure and write that down. The index is how it
shrinks a search. Names here are working names, not library names.

**AuthorityEffect:** None. Candidate Lean is not estate close. A003
admitted Lean is the J011 import closure (27 modules), gated by
four lists (pin, files, imports, `J011Admitted` lake roots).
Deleted 205/24 estates are not re-measured.

House root:
`C:\Users\a343o\source\repos\CODA\coda_university\`

Folder for these step notes (not a paper):
`coda_research/_support/projection_obstruction_primitive_difference_walk/`

The paper at the far end of this walk:
`coda_research/002_projection_obstruction/000_projection_obstruction/projection_obstruction.md`

This paper’s Lean and Python (including report-cannot-authorize). These
are the real theorems, not the warehouse stubs:
`coda_research/002_projection_obstruction/000_projection_obstruction/lean4/`
`coda_research/002_projection_obstruction/000_projection_obstruction/code/`

Candidate Lean for every B–J id:
`C:\Users\a343o\source\repos\CODA\lean4\genx\_work_review_queue\grok_pd_night_20260814\`

Warehouse stubs after PR #25 (each proves `True`; not evidence):
`C:\Users\a343o\source\repos\CODA\lean4\coda_research\`

The sealed first experiment (do not edit):
`C:\Users\a343o\source\repos\19L57G1` — `prompt/`, `paper/`, `code/`,
`lean4/Derivation/`, `artifacts/`

---

## How to read a row

- **trunk** — the forced walk. Do these in order. A later row may not
  pretend an earlier choice was free.
- **trunk-adjacent** — same language as the trunk, not required to
  reach the projection theorem.
- **optional** — a later host. Import it only when a leftover demands
  that structure. Do not say the raw mark chose it.
- **audit** — publication and hygiene. Not a lift.
- **rejected / superseded** — keep the fence. Do not rebuild.

Estate notes still say `OPEN` unless a later pass closes them. Last
week’s walk only showed the candidate Lean matches the obligation.

---

## Housekeeping at the front (A)

These are not lifts. They are “do we still have the files.”

| Step | What it is | Invariant | Status |
| --- | --- | --- | --- |
| A001 | Freeze one snapshot of the source | Same bytes at that snapshot | replayed (`anomalonpy@da93e272`, 324 hashes; sealed pin `19L57G1@de080af`) |
| A002 | File lists match the folders | List = disk | replayed on the old `lean4/research_programs/` tree, which PR #25 deleted |
| A003 | Every listed Lean file builds, or is named as not building | A missing file cannot silently drop out | J011 four-list of 27 (pin, files, imports, `J011Admitted` lake roots). `lake build J011Admitted`. Deleted 205/24 estates not re-measured. |

A004–A013 are more of the same kind: names, axioms, authority, what you
are allowed to claim. Not the symbol game.

---

## The forced walk (B, then E, then J)

Read top to bottom.


### B — raw mark, zero, quotient, apartness

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| B001 | raw mark | trunk | There exist a and b in a carrier X with a ≠ b; the two marks remain distinguishable. | `B001_raw_distinction.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B001_raw_distinction.lean` |
| B002 | presentation | trunk | An observation is a declared map O : X → Y identified together with its source, target, and provenance. | `B002_indexed_presentation_observer.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B002_indexed_presentation.lean` |
| B003 | zero relation | trunk | A relation Z : X → X → Prop records declared observational sameness together with an exhibited pair for which Z fails. | `B003_raw_zero_relation.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B003_raw_zero_relation.lean` |
| B004 | make zero a function | trunk | A triple D, δ, Zero realizes R exactly when R x y ↔ Zero (δ x y) for all x and y. | `B004_functionalization_debt.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B004_functionalization.lean` |
| B005 | laws independent | trunk | Reflexivity, symmetry, and transitivity of Zero ∘ δ are stated and tested separately. | `B005_zero_law_independence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B005_zero_law_independence.lean` |
| B006 | least equivalence | trunk | EqvClosure R contains R, is an equivalence relation, and is minimal among equivalence relations containing R. | `B006_equivalence_closure.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B006_equivalence_closure.lean` |
| B007 | function matches relation | trunk | Zero (δ x y) is proved equivalent to either the declared raw relation or its explicitly named equivalence closure. | `B007_zero_relation_exactness.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B007_zero_relation_exactness.lean` |
| B008 | quotient | trunk | The class map is surjective, class equality is exactly ZeroRel, and an observable factors uniquely exactly when it is class-constant. | `B008_quotient_universal_property.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B008_quotient_universal_property.lean` |
| B009 | difference descends | trunk | δ descends to quotient representatives exactly when it is congruent in both arguments. | `B009_difference_descent.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B009_difference_descent.lean` |
| B010 | observable descends | trunk | An observable factors through the quotient exactly when it is class-constant; a pair factors exactly when both components do. | `B010_observable_descent_lggr.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B010_observable_descent_lggr.lean` |
| B011 | finite window | trunk | A declared finite list supports representative-origin, coverage, pairwise class difference, and nodup checks. | `B011_finite_window_import.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B011_finite_window.lean` |
| B012 | maps of presentations | trunk | A relation-preserving map induces a quotient map, and the induced maps obey identity and composition. | `B012_presentation_map_naturality.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B012_presentation_map_naturality.lean` |
| B013 | positive apartness | trunk | A carrier X has a relation Apart and selected a,b with Apart a b; no inequality or zero relation follows automatically. | `B013_positive_apartness_witness.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B013_positive_apartness.lean` |
| B014 | apartness ≠ zero | trunk | Apart x y and ZeroRel x y are different predicates until an explicit complement or incompatibility law connects them. | `B014_relation_polarity_firewall.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B014_polarity_firewall.lean` |
| B015 | apartness needs an observer | trunk | A declared observer and zero test represent Apart exactly only under a proved biconditional, with all decidability or stability assumptions exposed. | `B015_apartness_observer_bridge.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B015_apartness_observer_bridge.lean` |
| B016 | apartness is not a quotient | trunk | A residual quotient requires a supplied equivalence ZeroRel; positive Apart data alone do not determine one canonically. | `B016_no_quotient_from_apartness_alone.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/B016_no_quotient_from_apartness.lean` |

### C — optional: orientation, paths, cells (not forced)

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| C001 | no free orientation | optional | A fully relabeling-equivariant rule cannot canonically orient an otherwise symmetric two-point carrier. | `C001_orientation_no_go.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C001_orientation_no_go.lean` |
| C002 | oriented generators | optional | Generator reversal is an involution, exchanges source and target, and is retained as signed-presentation data rather than a second independent generator. | `C002_oriented_generators.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C002_oriented_generators.lean` |
| C003 | paths | optional | Identity paths and associative composition follow from endpoint-checked lists of generators. | `C003_free_path_category.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C003_free_path_category.lean` |
| C004 | optional inverses | optional | If formal inverses are imposed, the resulting completion satisfies inverse and cancellation laws. | `C004_groupoid_completion_option.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C004_groupoid_completion_option.lean` |
| C005 | additive completion | optional | The chain generator group is freely additive on chosen orientations, or equivalently the signed-generator quotient imposes [rev e]=-[e] and its mapping universal property. | `C005_free_abelian_completion.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C005_free_abelian_completion.lean` |
| C006 | cells by degree | optional | A family Cell n identifies cells by explicit degree and presentation identity. | `C006_graded_cells.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C006_graded_cells.lean` |
| C007 | faces | optional | Every cell face is typed in the preceding degree, with an explicit orientation or incidence coefficient. | `C007_face_incidence_data.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C007_face_incidence_data.lean` |
| C008 | face laws | optional | The selected simplicial, cubical, or other grammar proves its required face identities. | `C008_face_identities.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C008_face_identities.lean` |
| C009 | chains | optional | For a declared coefficient ring R, C_n is the free R-module or free abelian group on Cell n. | `C009_chain_groups.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C009_chain_groups.lean` |
| C010 | linear boundary | optional | Incidence on generators extends uniquely to an R-linear boundary map. | `C010_boundary_linearity.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C010_boundary_linearity.lean` |
| C011 | boundary squared zero | optional | For each degree, ∂_n ∘ ∂_{n+1} = 0 by paired face cancellation or the chosen grammar law. | `C011_boundary_squared_zero.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C011_boundary_squared_zero.lean` |
| C012 | cochains | optional | C^n = Hom(C_n,R), d^n φ = φ ∘ ∂_{n+1}, and d^{n+1}d^n = 0 follows from boundary squared zero. | `C012_cochain_dualization.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/C012_cochain_dualization.lean` |

### D — optional: leftover on a complex (D014 is trunk)

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| D001 | closed vs exact | optional | Z^n is the kernel of d^n, B^n is the range of d^{n-1}, and B^n is contained in Z^n. | `D001_cocycles_coboundaries.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D001_cocycles_coboundaries.lean` |
| D002 | cohomology class | optional | H^n is the quotient group or module Z^n/B^n with its universal property. | `D002_cohomology_quotient.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D002_cohomology_quotient.lean` |
| D003 | cochain as a difference | optional | On C¹, δ(x,y)=x-y and Zero(v) means v lies in im d0; the resulting ZeroRel is gauge equivalence. | `D003_cochain_to_primitive_difference.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D003_cochain_to_primitive_difference.lean` |
| D004 | finite coordinates | optional | A chosen finite basis represents chains, cochains, and differentials by finite coordinate functions or matrices, with relabeling laws. | `D004_finite_coordinatization.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D004_finite_coordinatization.lean` |
| D005 | choose coefficients | optional | Generic additive results are proved first, then instantiated for integers, rationals, finite fields, or other declared coefficients. | `D005_coefficient_specialization.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D005_coefficient_specialization.lean` |
| D006 | three leftover kinds | optional | Exact implies closed, and with decidability the three stated cases are exhaustive and exclusive. | `D006_closed_exact_partition.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D006_closed_exact_partition.lean` |
| D007 | gauge action | optional | C⁰ acts on C¹ by ω ↦ ω + d0 α, and the action orbits are precisely cosets of B¹. | `D007_gauge_action.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D007_gauge_action.lean` |
| D008 | gauge quotient | optional | The gauge quotient map pi_Q:C¹→Q¹=C¹/B¹ is invariant under gauge updates; Q¹ is the full gauge quotient, not H¹. | `D008_quotient_projection.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D008_quotient_projection.lean` |
| D009 | section is extra | optional | Any claimed section s or retraction r states and proves its exact left/right inverse law and provenance. | `D009_section_retraction_debt.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D009_section_retraction_debt.lean` |
| D010 | weighted ranking | optional | Positive weights and absolute value define an explicit gauge-distance objective on finite coordinates. | `D010_weighted_l1_gauge.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D010_weighted_l1_gauge.lean` |
| D011 | best ranking exists? | optional | For each finite rational ω, either an attained optimum and certificate are produced or an exact infimum statement records nonattainment. | `D011_phi1_existence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D011_phi1_existence.lean` |
| D012 | ranking zero iff exact | optional | Phi₁ is invariant under B¹ translation and equals zero exactly on exact cochains under positive separating weights. | `D012_phi1_descent_separation.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D012_phi1_descent_separation.lean` |
| D013 | closure test | optional | Gamma(ω)=norm(d1ω) is gauge-invariant because d1d0=0 and vanishes exactly on closed cochains for a separating norm. | `D013_gamma_closure.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D013_gamma_closure.lean` |
| D014 | three obstruction words | trunk | Observable descent failure, nonzero cohomology class, and absence of a natural or optimal section are separate predicates with only licensed implications. | `D014_split_projection_obstruction_claims.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D014_split_projection_obstruction_claims.lean` |
| D015 | descend the next map | optional | Because d1d0=0, d1 is constant on B¹ cosets and induces dbar1:Q¹→C². | `D015_d1_on_gauge_quotient.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D015_d1_on_gauge_quotient.lean` |
| D016 | class = kernel on quotient | optional | H¹=Z¹/B¹ is canonically equivalent to ker(dbar1) inside Q¹. | `D016_h1_as_kernel_on_q1.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/D016_h1_as_kernel_on_q1.lean` |

### E — projection. End of the forced spine

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| E001 | equality as difference | trunk | With δ(x,y)=(x,y) and Zero(u,v) iff u=v, ZeroRel is exactly equality. | `E001_equality_primitive_difference.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E001_equality_primitive_difference.lean` |
| E002 | subtraction as difference | trunk-adjacent | In an additive group, δ(x,y)=x-y and Zero(v) iff v=0 yields ZeroRel exactly equality. | `E002_additive_primitive_difference.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E002_additive_primitive_difference.lean` |
| E003 | fiber of a report | trunk | For p:X→M, δ(x,y)=(x,y) and Zero(x,y) iff p x=p y give ZeroRel exactly equality in the p-fiber. | `E003_projection_fiber_primitive_difference.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E003_projection_fiber_primitive_difference.lean` |
| E004 | section of a report | trunk | Maps p:X→M and i:M→X satisfy p(i(m))=m for every m. | `E004_split_retraction.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E004_split_retraction.lean` |
| E005 | fiber quotient = report | trunk | The quotient of X by p-fiber equality is equivalent to M via [x]↦p x and m↦[i m]. | `E005_fiber_quotient_equivalence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E005_fiber_quotient_equivalence.lean` |
| E006 | idempotent from split | trunk | P=i∘p satisfies P(Px)=Px and fixes every point in the image of i. | `E006_induced_idempotent.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E006_induced_idempotent.lean` |
| E007 | ambient motion | trunk | A typed operation T:X→X is identified by implementation or mathematical provenance. | `E007_ambient_dynamics.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E007_ambient_dynamics.lean` |
| E008 | escape leftover | trunk | At m, the residual compares T(i m) with P(T(i m)); obstruction means the declared Zero predicate does not erase that residual. | `E008_projection_escape_residual.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E008_projection_escape_residual.lean` |
| E009 | stays on the section? | trunk | T(i m) lies in the image of i exactly when T(i m)=P(T(i m)). | `E009_literal_invariance.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E009_literal_invariance.lean` |
| E010 | looks the same after Zero | trunk | classOf(T(i m))=classOf(P(T(i m))) exactly when the projection escape residual is Zero. | `E010_observational_invariance.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E010_observational_invariance.lean` |
| E011 | fiber-preserving motion | trunk | For all x,y, p x=p y implies p(Tx)=p(Ty). | `E011_fiber_dynamics_congruence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E011_fiber_dynamics_congruence.lean` |
| E012 | unique descended motion | trunk | There exists a unique Tbar:M→M with Tbar∘p=p∘T exactly when T preserves p-fibers. | `E012_unique_descended_dynamics.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E012_unique_descended_dynamics.lean` |
| E013 | selected report map | trunk | S=p∘T∘i is a well-typed endomap of M for every supplied split and T. | `E013_selected_projected_map.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E013_selected_projected_map.lean` |
| E014 | selected map is descent iff | trunk | Fiber congruence is equivalent to S∘p=p∘T, and under it S is the unique descended dynamics. | `E014_descent_agreement.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E014_descent_agreement.lean` |
| E015 | discrete monoid action | trunk-adjacent | The family T satisfies T_e=id and T_uv=T_u∘T_v on X. | `E015_ambient_monoid_action.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E015_ambient_monoid_action.lean` |
| E016 | composition leftover | trunk-adjacent | A witness S_uv≠S_u∘S_v refutes exact descended action behavior. | `E016_semigroup_defect.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E016_semigroup_defect.lean` |
| E017 | escape with descent | trunk | Projection escape can be nonzero while p∘T descends exactly. | `E017_escape_with_exact_descent.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E017_escape_with_exact_descent.lean` |
| E018 | no escape, still no descent | trunk | T can fix every selected point i(m) while failing to preserve p-fibers elsewhere. | `E018_descent_failure_without_escape.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E018_descent_failure_without_escape.lean` |
| E019 | motion without leftover | trunk | The projected state can move while T preserves the section image and has zero escape residual. | `E019_motion_without_escape.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E019_motion_without_escape.lean` |
| E020 | hidden state breaks compose | trunk | Projected powers may fail to compose because hidden state discarded after each projection affects later evolution. | `E020_hidden_state_semigroup_defect.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E020_hidden_state_semigroup_defect.lean` |
| E021 | keep six words apart | trunk | Escape, literal invariance failure, observational residual, projected motion, fiber-descent failure, and composition defect remain separately named predicates. | `E021_projection_nonconflation.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E021_projection_nonconflation.lean` |
| E022 | descend the action | trunk-adjacent | If every T_u preserves p-fibers, the unique descended maps S_u satisfy the monoid identity and multiplication laws. | `E022_descend_ambient_action.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E022_descend_ambient_action.lean` |
| E023 | descent kills compose leftover | trunk-adjacent | Under E022, S_uv=S_u∘S_v for all u,v, so every projected composition defect is zero. | `E023_descent_forces_zero_defect.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E023_descent_forces_zero_defect.lean` |
| E024 | class map as report | trunk | For q=classOf, q x=q y iff ZeroRel x y, and q is surjective onto the residual quotient. | `E024_canonical_quotient_presentation.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E024_canonical_quotient_presentation.lean` |
| E025 | split an idempotent | trunk-adjacent | For idempotent P:X→X, p(x)=P(x) with codomain Fix(P) and inclusion i form a canonical split, and i∘p=P. | `E025_idempotent_fixed_point_split.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/E025_idempotent_fixed_point_split.lean` |

### F — optional: covering edges

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| F001 | poset cover | optional | A finite object set, partial order, and covering-edge relation satisfy the declared poset and cover laws. | `F001_finite_poset_cover.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F001_finite_poset_cover.lean` |
| F002 | fibers on a cover | optional | Each object x has a typed additive or Banach fiber F(x), and each covering edge e:a→b has a declared restriction r_e:F(b)→F(a). | `F002_banach_fibers_restrictions.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F002_banach_fibers_restrictions.lean` |
| F003 | section and edge spaces | optional | C0 is the product of object fibers and C1 is the product over edges e:a→b of the source fibers F(a), with exact dependent typing. | `F003_section_and_edge_spaces.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F003_section_and_edge_spaces.lean` |
| F004 | edge defect map | optional | For e:a→b, (d0 s)_e=r_e(s_b)-s_a is an element of the source fiber F(a). | `F004_covering_edge_d0.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F004_covering_edge_d0.lean` |
| F005 | defect bound | optional | Under linear contractive restrictions and the declared product norms, d0 is linear and norm-bounded by the paper's explicit finite constant. | `F005_d0_boundedness.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F005_d0_boundedness.lean` |
| F006 | raw edge tally | optional | I(s)=sum_e norm((d0s)_e) records the selected represented edge defects. | `F006_raw_defect_tally.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F006_raw_defect_tally.lean` |
| F007 | leftover → cochain | optional | Each raw residual n_e is mapped by a declared replayable q_e into a typed cochain coordinate omega_e. | `F007_residual_to_cochain_adapter.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F007_residual_to_cochain_adapter.lean` |
| F008 | repair map | optional | A declared d0:C0→C1 records the verified additive effects of licensed local repairs. | `F008_repair_differential.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F008_repair_differential.lean` |
| F009 | repair quotient | optional | Q1=C1/im d0 identifies residuals differing by admitted exact repairs. | `F009_repair_quotient.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F009_repair_quotient.lean` |
| F010 | in image vs near image | optional | In finite dimension or with closed im d0, distance zero is equivalent to exactness; otherwise it means membership in the closure. | `F010_distance_to_image_boundary.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F010_distance_to_image_boundary.lean` |
| F011 | higher differential | optional | A declared d1 satisfies d1d0=0 by a proved path, face, or curvature identity. | `F011_higher_differential_import.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F011_higher_differential_import.lean` |
| F012 | strict completion | optional | In the selected common-fiber completion, restrictions compose identically along declared paths exactly under the stated flatness laws. | `F012_strict_completion.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F012_strict_completion.lean` |
| F013 | curvature = d1 d0 | optional | The declared curvature is the difference between two path transports, and d1d0 equals that curvature term. | `F013_curvature_cochain.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F013_curvature_d1d0.lean` |
| F014 | payload loses curvature | optional | A payload quotient preserves declared payload while losing a curvature discriminator exactly when curvature is not payload-invariant. | `F014_payload_curvature_lggr.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/F014_payload_curvature_lggr.lean` |

### G — optional: many observers

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| G001 | observer family | optional | Observers are indexed, versioned maps with a finite nonempty family and declared domains. | `G001_observer_family.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G001_observer_family.lean` |
| G002 | joint kernels | optional | For each edge, the joint kernel is the intersection of kernels of exactly the observers watching that edge. | `G002_watcher_sets_joint_kernels.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G002_watcher_kernels.lean` |
| G003 | observer passivity | optional | If every observation map is contractive, each observer tally is no larger than the raw tally. | `G003_observer_passivity.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G003_observer_passivity.lean` |
| G004 | all-green | optional | All observer tallies vanish exactly when every raw edge defect lies in its joint watcher kernel. | `G004_all_green_kernel.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G004_all_green_kernels.lean` |
| G005 | coverage enough | optional | Full edge coverage, K_e={0} for every edge, and All-Green together imply that the raw tally I(s) is zero. | `G005_coverage_sufficiency.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G005_visibility_sufficiency.lean` |
| G006 | three-patch gap | optional | For the fixed R³ observer family, the declared section is All-Green while its raw tally is exactly six. | `G006_three_patch_visibility_gap.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G006_three_patch_witness.lean` |
| G007 | necessity still open | optional | Any claimed necessity theorem states the exact universe of observer families and defect carriers it quantifies over. | `G007_observer_necessity_boundary.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G007_necessity_boundary.lean` |
| G008 | visibility ≠ quotient leftover | optional | For the selected three-patch residual, determine with a certificate whether its repair-quotient distance is positive, zero, or undefined. | `G008_observer_phi_positive_witness.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G008_visibility_vs_quotient.lean` |
| G009 | replica diagnostics | optional | For every finite labeled subset E and data x, J_E(x) is a nonnegative declared diagnostic with explicit local gauges. | `G009_replica_diagnostic_family.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G009_replica_family.lean` |
| G010 | singleton split | optional | Disjoint replica additivity implies that each finite diagnostic decomposes as the sum of singleton diagnostics. | `G010_replica_additivity_decomposition.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G010_singleton_decomposition.lean` |
| G011 | calibrated sum | optional | Singleton calibration together with disjoint additivity yields the unweighted sum of local gauges. | `G011_calibration_unweighted_sum.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G011_calibrated_unweighted_sum.lean` |
| G012 | weighted ranking form | optional | Under magnitude sufficiency, rescaling covariance, disjoint additivity, and faithful nonzero local gauges, J is a weighted ℓ¹ sum. | `G012_weighted_l1_representation.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G012_weighted_l1_representation.lean` |
| G013 | weights follow labels | optional | Declared relabeling invariance makes weights constant on the corresponding label or edge orbits. | `G013_orbit_weight_invariance.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G013_orbit_weight_invariance.lean` |
| G014 | drop-one axiom models | optional | Each retained independence claim has a model satisfying the named remaining axioms and failing the dropped one. | `G014_l1_axiom_countermodels.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G014_axiom_drop_countermodels.lean` |
| G015 | primal-dual certificate | optional | A primal repair and dual separator with matching values certify the finite weighted ℓ¹ optimum. | `G015_primal_dual_certificate.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G015_primal_dual_certificate.lean` |
| G016 | disconnected repairs | optional | Independent connected components of the declared repair matrix can be solved separately and recombined with a proved objective decomposition. | `G016_sparse_parallel_solver_plan.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G016_block_recombination.lean` |
| G017 | tallies and verdicts | optional | Each observer alpha has a tally J^alpha; All-Green, Global-Red, and Lambda_max are defined from the complete indexed vector without erasing coordinates. | `G017_observer_tallies_and_verdicts.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G017_tallies_and_verdicts.lean` |
| G018 | edgewise missed mass | optional | For every edge, p_e is the raw gauge minus the observer portfolio's visible contribution, and the total visibility gap decomposes into nonnegative edgewise losses under the declared contractivity hypotheses. | `G018_edgewise_visibility_loss.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G018_edgewise_visibility_loss.lean` |
| G019 | every edge watched | optional | Every declared edge has at least one watcher, with coverage represented as an exact finite predicate. | `G019_full_edge_coverage.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G019_full_edge_coverage.lean` |
| G020 | watched gauge may lie | optional | The observer diagnostic J^alpha uses declared observed gauges; Theorem 4.2 applies only if their faithfulness and range hypotheses are independently proved. | `G020_observed_gauge_nonfaithfulness.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G020_observed_gauge_nonfaithfulness.lean` |
| G021 | no recovery modulus | optional | Scaling the fixed invisible residual family preserves All-Green while making the raw tally arbitrarily large, so no finite recovery modulus exists for that family. | `G021_three_patch_scaling_no_modulus.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G021_three_patch_scaling.lean` |
| G022 | detector adequacy | optional | A detector is adequate only relative to a named target functional and scope, with a proved implication from accepted observations to the target decision predicate. | `G022_detector_adequacy.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G022_detector_adequacy.lean` |
| G023 | Hilbert envelope is extra | optional | Phase, bilinearity, reversibility, phase symmetry, and positive-mass recovery are separately declared and tested before an L2 or Hilbert envelope is used. | `G023_hilbert_envelope_import_fence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G023_hilbert_envelope_fence.lean` |
| G024 | replica axiom consequences | optional | RE3 and RE5 together with faithful convex local gauges imply the paper's RE1, RE2, and RE4 consequences at the declared boundary. | `G024_replica_axiom_consequences.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G024_replica_axiom_consequences.lean` |
| G025 | RE1 before calibration | optional | The named pre-calibration model witnesses exactly the paper's surviving RE1 boundary without violating hidden hypotheses. | `G025_replica_re1_precalibration.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G025_re1_precalibration.lean` |
| G026 | RE2 countermodel | optional | A full diagnostic family satisfies the retained declared axioms while violating exactly the selected RE2 condition. | `G026_replica_re2_countermodel.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G026_re2_countermodel.lean` |
| G027 | RE4 countermodel | optional | A diagnostic family satisfies the nonsymmetry axioms while violating only the declared relabeling invariance. | `G027_replica_re4_countermodel.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G027_re4_countermodel.lean` |
| G028 | repairable mass unnamed | optional | The symbol R for repairable mass is unavailable until a typed definition, units, locator, and replayable computation are supplied. | `G028_repairable_mass_fence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G028_repairable_mass_fence.lean` |
| G029 | certificate binds Phi | optional | A sound primal-dual certificate constructs the exact IsPhi1 witness expected by the conditional Phi theorems for the same matrix, weights, and residual. | `G029_certificate_to_isphi1_binding.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G029_certificate_to_isphi1_binding.lean` |
| G030 | graph matching bound | optional | For the declared finite graph and maximum degree, construct a matching with the claimed cardinal lower bound. | `G030_graph_matching_lower_bound.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/G030_graph_matching_lower_bound.lean` |

### H — optional: smooth hosts

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| H001 | normed host | optional | X carries a declared additive structure and separating norm or explicitly weaker seminorm compatible with the endomap P. | `H001_seminormed_host.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H001_seminormed_host.lean` |
| H002 | metric leftover | optional | C_P(x)=norm(x-Px) is nonnegative and vanishes exactly at fixed points when the norm separates points. | `H002_metric_projection_residual.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H002_metric_projection_residual.lean` |
| H003 | transfer bound | optional | If P is L-Lipschitz and rho is within epsilon of sigma, then C_P(rho) is at least C_P(sigma)-(1+L)epsilon. | `H003_lipschitz_transfer.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H003_lipschitz_transfer.lean` |
| H004 | product-map constants | optional | Under the declared tensor and partial-trace hypotheses, the product-of-marginals map is 2-Lipschitz and the residual transfer coefficient 1+L is therefore 3. | `H004_product_marginal_constant.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H004_product_marginal_constant.lean` |
| H005 | Banach host | optional | X is a declared Banach space with the operations needed by later analytic nodes. | `H005_banach_manifold_host.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H005_banach_manifold_host.lean` |
| H006 | retracted velocity | optional | Along M, the projected ambient velocity is DPi applied to the ambient generator, with the declared derivative formula for its variation. | `H006_ambient_retracted_vector_field.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H006_ambient_retracted_vector_field.lean` |
| H007 | chart not affine | optional | If the derivative of the coordinate vector field takes unequal values at two points, that field is not affine in the chosen chart. | `H007_affine_chart_criterion.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H007_affine_chart_criterion.lean` |
| H008 | curvature → chart | optional | Named nondegeneracy and chart-variation hypotheses imply that the coordinate derivative is nonconstant. | `H008_curvature_to_coordinate_bridge.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H008_curvature_to_coordinate_bridge.lean` |
| H009 | three Taylor tiers | optional | Each remainder order is paired with its own minimal regularity and generator-domain hypotheses. | `H009_taylor_regularities_router.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H009_taylor_regularities_router.lean` |
| H010 | affine countermodels | optional | The countermodel suite separates nonconstant ambient terms, nonconstant coordinate Jacobian, chart dependence, and no-global-affine-representation claims. | `H010_affine_countermodel_suite.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H010_affine_countermodel_suite.lean` |
| H011 | differential ceiling | optional | The branch distinguishes proved analytic identities, conditional bridges, and open global conjugacy questions. | `H011_differential_endpoint_ceiling.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H011_differential_endpoint_ceiling.lean` |
| H012 | semigroup + generator | optional | A family T_t on X is a strongly continuous contraction semigroup with generator A and explicit graph-domain regularity. | `H012_c0_semigroup_generator.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H012_c0_semigroup_generator.lean` |
| H013 | retraction + chart | optional | M is a declared C2 submanifold of X with C2 retraction Pi and a named affine or smooth chart where used. | `H013_c2_retraction_manifold_chart.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H013_c2_retraction_manifold_chart.lean` |
| H014 | continuous selected family | optional | S_t=Pi∘T_t restricted through the chosen section is a typed family on M, with continuity proved under the named composition hypotheses. | `H014_continuous_projected_family.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H014_continuous_projected_family.lean` |
| H015 | continuous compose leftover | optional | There exist t,s,m with S_{t+s}(m)≠S_t(S_s(m)) in a fully typed C0-semigroup/retraction model. | `H015_continuous_composition_defect.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H015_continuous_composition_defect.lean` |
| H016 | identity on section, leaves host | optional | A contraction semigroup can fail to preserve M while the selected projected family S_t is the identity on M. | `H016_projected_identity_noninvariance.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H016_projected_identity_noninvariance.lean` |
| H017 | first-order leftover | optional | Under the paper's C1 orbit and retraction hypotheses, the residual is t times its first derivative plus o(t). | `H017_taylor_c1_first_order.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H017_taylor_c1_first_order.lean` |
| H018 | second-order leftover | optional | With the named generator-domain and C2 hypotheses, the residual has the paper's second-order term plus o(t²). | `H018_taylor_domain_a2_second_order.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H018_taylor_domain_a2_second_order.lean` |
| H019 | cubic remainder | optional | For bounded A and C3 retraction data, the finite-time residual expansion has the declared O(t³) remainder on a stated neighborhood. | `H019_taylor_bounded_a_c3.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H019_taylor_bounded_a_c3.lean` |
| H020 | flat parallel tensor | optional | On a connected torsion-free flat affine manifold, a parallel (1,1)-tensor has constant components in an affine chart. | `H020_flat_affine_parallel_tensor.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H020_flat_affine_parallel_tensor.lean` |
| H021 | compose leftover coefficient | optional | Under the declared C3 hypotheses, the first nonzero local coefficient of S_{t+s}-S_tS_s is the explicitly defined K_{Pi,A}(m). | `H021_semigroup_defect_cubic_coefficient.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H021_semigroup_defect_coefficient.lean` |
| H022 | not a memory kernel | optional | Any identification of K_{Pi,A} with a Mori-Zwanzig memory kernel requires a separately proved transform or representation theorem. | `H022_no_mori_zwanzig_identification.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/H022_no_mori_zwanzig_identification.lean` |

### I — optional: finite quantum host (import, not a derivation of QM)

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| I000 | trace-norm units | optional | For every edge e, D_e=traceNorm(F_e), T_e=D_e/2 is trace distance, and Dhat_e=D_e/d² is the separately declared dimension-normalized defect. | `I000_trace_norm_conventions.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I000_trace_norm_conventions.lean` |
| I001 | finite quantum host | optional | A finite graph indexes finite-dimensional complex Hilbert spaces, density operators, tensor products, partial traces, trace norm, and declared Hamiltonian dynamics. | `I001_quantum_host_import.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I001_quantum_host_import.lean` |
| I002 | product-state retraction | optional | For each edge e, Pi_e maps a normalized two-site density to the tensor product of its two one-site marginals, Pi_e²=Pi_e, and Fix(Pi_e) is exactly the product-state set. | `I002_product_state_retraction.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I002_product_state_retraction.lean` |
| I003 | tangent projection | optional | At a normalized product state on edge e, DPi_e acts on trace-zero Hermitian tangent perturbations by the declared marginal formula, with Q_e=I-P_e. | `I003_tangent_projection.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I003_tangent_projection.lean` |
| I004 | normal escape rate | optional | For the two-site reduced Hamiltonian velocity on edge e, n_e=Q_e rhoDot_e and nu_e=traceNorm(n_e) measure first-order escape from that edge's product presentation. | `I004_normal_escape_rate.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I004_normal_escape_rate.lean` |
| I005 | support-counted bounds | optional | Under at-most-two-local terms and a full incident norm bound g, the stated first- and second-commutator norm bounds hold with exact support counts. | `I005_support_counted_bounds.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I005_support_counted_bounds.lean` |
| I006 | one-end terms tangent | optional | At a product state, a term incident to only one endpoint contributes a tangent perturbation of the required product form. | `I006_incident_terms_tangent.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I006_incident_terms_tangent.lean` |
| I007 | residual derivatives | optional | For F_e(t)=rho_e(t)-Pi_e(rho_e(t)), F_e(0)=0, F_e'(0)=n_e, and F_e'' obeys the declared product-rule expression. | `I007_quantum_residual_derivatives.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I007_quantum_residual_derivatives.lean` |
| I008 | second-derivative bound | optional | The actual two-site matrix residual satisfies traceNorm(F_e''(t))≤48g² under the declared uniform hypotheses. | `I008_second_derivative_bound.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I008_second_derivative_bound.lean` |
| I009 | short-time lower bound | optional | For t≥0, the raw trace-norm defect D_e(t)=traceNorm(F_e(t)) is at least nu_e*t-24g²*t². | `I009_quantum_taylor_lower_bound.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I009_quantum_taylor_lower_bound.lean` |
| I010 | half-slope window | optional | If nu_min>0 and g>0, the declared short-time window yields at least half the linear escape slope. | `I010_half_slope_window.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I010_half_slope_window.lean` |
| I011 | active-edge sum | optional | For one declared finite N-site graph, summing the per-edge quadratic lower bounds over the named active set gives the exact finite-N edge and site-normalized formula. | `I011_active_edge_density.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I011_active_edge_density.lean` |
| I012 | three examples stay three | optional | The two-qubit calculation, TFIM edge rate, and incident-norm estimate have separate statements and assumptions. | `I012_exact_examples_router.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I012_exact_examples_router.lean` |
| I013 | honest quantum Lean | optional | The rooted Lean theorem mentions complex matrices or finite Hilbert operators, adjoints, trace, positivity, partial trace, commutators, and trace norm directly. | `I013_quantum_lean_binding.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I013_quantum_lean_binding.lean` |
| I014 | real commutator rejected | rejected | A commutator used as quantum evidence must be defined in a noncommutative algebra and connected to the actual operators. | `I014_quarantine_real_commutator.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I014_quarantine_real_commutator.lean` |
| I015 | quantum ceiling | optional | The ledger states precisely which structures are imports, which matrix identities are proved, and which analytic bounds remain paper-only. | `I015_quantum_branch_ceiling.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I015_quantum_branch_ceiling.lean` |
| I016 | product map not a channel | optional | The map rho↦rho_a tensor rho_b is idempotent on states but nonlinear on mixtures, so it is not a quantum channel except on restricted trivial domains. | `I016_product_retraction_nonlinear_cptp_fence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I016_product_retraction_nonlinear_cptp.lean` |
| I017 | CPTP does not pick the metric | optional | CPTP contractivity of trace distance does not uniquely select trace norm among all rescalings or other contractive divergences. | `I017_cptp_metric_nonselection.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I017_cptp_metric_nonselection.lean` |
| I018 | uniform family density | optional | For an explicitly indexed family of finite graphs, uniform positive rate and finite incident-norm bounds give one common short-time window and the stated familywise lower bound. | `I018_uniform_family_density_corollary.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I018_uniform_family_density.lean` |
| I019 | global vs edge tally open | optional | No inequality compares the sum of overlapping reduced-edge defects with one global trace norm until an exact theorem with overlap constants is supplied. | `I019_global_trace_vs_edge_tally.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I019_global_trace_vs_edge_tally.lean` |
| I020 | Lieb–Robinson not used | superseded | Theorem 5.1's finite short-time lower bound is derived without a Lieb-Robinson or product-stratum propagation theorem. | `I020_superseded_lieb_robinson_route.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I020_superseded_lieb_robinson.lean` |
| I021 | two-qubit example | optional | For the paper's exact two-qubit state and Hamiltonian, compute n_e and nu_e in exact or certified interval arithmetic with the declared convention. | `I021_two_qubit_exact_trace_norm.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I021_two_qubit_exact_trace_norm.lean` |
| I022 | TFIM edge rate | optional | For the declared TFIM product input and edge interaction, nu_e=2\|J\| under the fixed raw trace-norm convention. | `I022_tfim_edge_rate.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I022_tfim_edge_rate.lean` |
| I023 | TFIM incident norm | optional | For the declared local decomposition, the incident norm satisfies g≤2\|J\|+\|h\| with every contributing term counted once. | `I023_tfim_incident_norm.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I023_tfim_incident_norm.lean` |
| I024 | assemble quantum endpoint | optional | Under the complete finite matrix import package, the product retraction, normal rate, Taylor bound, half-slope window, and fixed-N active-edge bound hold together with exact conventions. | `I024_quantum_endpoint_assembly.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I024_quantum_endpoint_assembly.lean` |
| I025 | double-commutator is scalar | optional | The existing structure is recorded as scalar-factor nonnegativity only until actual operators, commutators, norms, and locality inequalities are connected. | `I025_double_commutator_skeleton_classification.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I025_double_commutator_skeleton.lean` |
| I026 | constants are arithmetic | optional | Scalar constant assembly is admitted only as arithmetic downstream of separately proved analytic inequalities. | `I026_paper_constants_arithmetic_classification.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I026_paper_constants_arithmetic.lean` |
| I027 | quantum builds alone | optional | The finite matrix theorem builds without importing the affine-manifold, observer-family, or replica-diagnostic branches. | `I027_quantum_branch_independence.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I027_quantum_branch_independence.lean` |
| I028 | matching → disjoint edges | optional | A graph matching indexes pairwise disjoint two-site tensor factors for the selected edges. | `I028_disjoint_edge_selection.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I028_disjoint_edge_regions.lean` |
| I029 | Pinsker import | optional | The exact relative-entropy, trace-distance, logarithm-base, normalization, and CPTP data-processing inequalities are supplied in one verified finite-dimensional package. | `I029_pinsker_data_processing_import.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I029_pinsker_dpi_import.lean` |
| I030 | total-correlation bound | optional | The disjoint-edge lower bounds combine through the imported information inequalities to the stated total-correlation bound. | `I030_total_correlation_lower_bound.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/I030_total_correlation_lower_bound.lean` |

### J — one spine you can publish, plus audit fences

| Step | Name | Role | Invariant | Note | Lean |
| --- | --- | --- | --- | --- | --- |
| J001 | one spine module | trunk | One canonical Lean module exposes fiberPD, split-presentation quotient equivalence, escape, congruence, factorization, and the nonconflation matrix. | `J001_implement_set_theoretic_spine.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J001_set_theoretic_spine.lean` |
| J002 | kernel has no reverse deps | audit | Primitive and finite-cochain definitions compile without importing downstream classifiers, governance packets, or application programs. | `J002_reverse_dependency_cleanup.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J002_reverse_dependency.lean` |
| J003 | quarantine false shells | audit | False, inconsistent, vacuous, or field-projection-only modules cannot appear in theorem evidence or build roots for the endpoint. | `J003_quarantine_false_shells.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J003_quarantine_false_shells.lean` |
| J004 | matching claim repaired | audit | Any matching-size lower bound names a matching, graph, maximum-degree hypothesis, and proves the claimed cardinal inequality. | `J004_repair_matching_claim.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J004_repair_matching_claim.lean` |
| J005 | golden fixtures | audit | Canonical finite objects serialize identically and produce matching truth tables in Lean-facing data and the deterministic mirror. | `J005_cross_mirror_golden_fixtures.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J005_cross_mirror_golden_fixtures.lean` |
| J006 | mutation gate | audit | Removing any theorem checker, boundary check, provenance binding, or countermodel assertion makes at least one test fail. | `J006_mutation_gate.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J006_mutation_gate.lean` |
| J007 | one claim, one evidence | audit | Every public claim maps to one exact theorem, conditional proof schema, numerical artifact, or OPEN row, and every admitted theorem has a claim disposition. | `J007_source_claim_bijection.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J007_source_claim_bijection.lean` |
| J008 | paper trunk first | audit | The paper states the descent-factorization theorem first and marks graph, cochain, metric, differential, observer, and quantum sections as conditional branches. | `J008_paper_branch_rewrite.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J008_paper_branch_rewrite.lean` |
| J009 | novelty vs stock math | audit | Each result is compared against quotient universal properties, descent of maps, retracts, chain complexes, obstruction theory, and model reduction literature. | `J009_literature_novelty_boundary.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J009_literature_novelty.lean` |
| J010 | release receipt | audit | The release binds commit, toolchains, source inventory, build graph, theorem statements, axioms, tests, artifacts, and paper hashes. | `J010_release_receipt.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J010_release_receipt.lean` |
| J011 | smallest publishable unit | trunk | The first publishable unit derives the canonical class map `q` from a PrimitiveDifference, records that a unique section is extra data, then proves factorization iff fiber preservation and the finite nonconflation suite. A supplied report `p` is a declared import, not `q`. | `J011_minimal_publication.md`; [J011_mini_spine.md](J011_mini_spine.md) | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J011_minimal_publication.lean` |
| J012 | admit one branch at a time | audit | Each branch is promoted only after its import ledger, positive witness, falsifier, rooted theorem set, and claim ceiling independently pass. | `J012_branch_admission_protocol.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J012_branch_admission.lean` |
| J013 | branches build apart | audit | Set-theoretic, cochain, replica, observer, differential, and quantum branches each build without importing sibling branches except through named bridge modules. | `J013_branch_independence_matrix.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J013_branch_independence.lean` |
| J014 | every paper claim once | audit | Every Main Claim, A1-H7 claim, and S1-S15 support obligation maps exactly once to proved, conditional, open, superseded, or quarantined evidence. | `J014_claim_assembly_a1_h7_s1_s15.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J014_claim_assembly.lean` |
| J015 | scalar sharp bound rejected | rejected | Any valid scalar inequality is retained only under its actual assumptions and stripped of unsupported geometric or quantum interpretation. | `J015_beyond_scalar_sharp_bound.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J015_beyond_scalar_sharp_bound.lean` |
| J016 | fake Pinsker rejected | rejected | Pinsker or mutual-information evidence must mention normalized density operators, relative entropy, trace distance, and the actual inequality. | `J016_beyond_fake_pinsker_mi.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J016_beyond_fake_pinsker_mi.lean` |
| J017 | k-local skeleton rejected | rejected | A k-local theorem must contain support-local operators and the claimed norm or information inequality, not only a positive scalar factor. | `J017_beyond_klocal_positivity.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J017_beyond_klocal_positivity.lean` |
| J018 | l1 uniqueness-by-definition rejected | rejected | A uniqueness theorem quantifies over a comparison class and derives equality from axioms; defining the target expression directly is not uniqueness. | `J018_beyond_l1_uniqueness_definition.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J018_beyond_l1_uniqueness_definition.lean` |
| J019 | bridge shells rejected | rejected | A bridge, isometry, or bilipschitz theorem names both spaces, maps, laws, and proved inequalities. | `J019_beyond_bridge_shells.md` | `lean4/genx/_work_review_queue/grok_pd_night_20260814/J019_beyond_bridge_shells.lean` |


---

## Toolkit this walk hands the engine

After the forced walk, the engine is allowed these moves and no others
until a leftover forces a new lift:

- name a leftover
- project / retract
- split a carrier along a report
- pick a gauge (ranking is a choice; “is it zero” is not)
- repair, or refuse and add structure
- lift to the next complex only when the last step demanded it
- write down which move it took

That is the search shrinker. Solving is what is left when most moves
are illegal.

Optional letters C, D, F, G, H, I are later hosts, not derivations of
quantum mechanics, gravity, or a preferred complex.

---

## J008 / J011

The estate paper stays as written (v6.2). J008 is declined
(`SUPERSEDED`). `PAPER_OVERCLAIMS_CANDIDATE` is withdrawn as a
charge against that paper.

The support unit for the report-fiber / split / descent-iff /
six-predicate chain is [J011_mini_spine.md](J011_mini_spine.md).
It does not replace the estate paper.

---

## Status of this index

- Generated from the step notes’ `## Invariant` blocks.
- Candidate Lean paths point at the 2026-08-18 night walk.
- A003 admitted set is the J011 import closure (27 modules). Ledgers, encyclopedia, and warehouse Lean stubs
  are Claude. Do not collide.
- This file does not prove the list is every possible lift.
