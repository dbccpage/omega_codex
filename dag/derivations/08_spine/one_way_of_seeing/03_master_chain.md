
# One Way of Seeing — Phase 4: the master chain

Status: Phase 4 blueprint, stop point 4. Snapshot `O` at `2236b54` plus the three Phase 3 modules (not yet built). Tags: Declared / Derived / Witnessed as in the glossary; "scheduled" marks a Derived or Witnessed status that waits for the build and its receipt. Native names only; identifiers in backticks are quotations; external names live in `02_glossary.md` and nowhere in this file.

## 1. The chain, step by step

Each row is one object or one act; the map column names its source and target; the last two columns name the kernel-checked theorem or the admission id, and the DAG node that records it (DER-83, DER-84, DER-85, OWE-14, OWE-15, OWE-17 are the Phase 4 nodes of `05_dag_changes.md`).

| # | Object or act | Map: source → target | Status | Theorem or admission | Node |
|---|---|---|---|---|---|
| 1 | inscription `<>` | `supply : Trace → Trace`, the empty trace ↦ the one-event trace | Declared (host; the root admits nothing) | `supply_empty`, `literal_supply_replay`, `literal_root_construction`; S0 `S0_lean_core_host`; `pg_r_gap_diamond_to_root_admission` | OWE-01, OWE-05, DER-32, DER-33 |
| 2 | cut | `pair : Bool → α` with `r (pair false) (pair true)` and `Irrefl r` | Declared (S1) | `offdiag_nonempty_iff`; `S1_off_diagonal_pair_witness` | OWE-02 |
| 2′ | cut, consequences | identification of the pair breaks the law; no cut on a one-value type | Derived | `irrefl_witness_ne`, `identified_witness_violates_irrefl`, `no_cut_on_subsingleton` | DER-01, DER-45 |
| 3 | distinction | `difference : Bool × Bool → Bool`, `counterpart : Bool → Bool` | Derived | `difference_correct`, `counterpart_involution`, `counterpart_unique`, `no_invariant_unary_separator` | DER-01 |
| 4 | finite distinction | `related n : State × State → Bool`, the readout kernel refined `n` times | Derived | `word_kernel_agreement`, `stabilization_horizon_le_card_sub_b0`, `minimal_deterministic_quotient_factorization` | DER-34 |
| 5 | relabeling | reversible map of positions preserving the cut; least-price relabeling | Derived | `relabel_exact_descends_iff`, `S2_automorphism_iff`, `separable4_perm_invariant`, `mu2_unique_general`, `declared_arity_cost_selects` | DER-05, DER-02, DER-06, DER-07, DER-45 |
| 6 | scalars | `Int` with cleared denominators; the pair type `Rt2` for `a + b√2` with `rt2mul`, `rt2conj`, `rt2pos` | Declared | `sqrt2_squares_to_two`, `conj_involutive` (scheduled) | DER-85 |
| 7 | window | `d0 : (V → K) → (E → K)` with declared index lists and signs; two sectors: `Staging Bool` | Declared (lists, signs); Derived (`d1 ∘ d0 = 0`, exactness) | `tri_d1_d0`, `triangle_int_exact_iff`, `tet_int_exact_iff`; `pg_r_gap_genesis_to_window_admission` | DER-51, DER-30, OWE-06 |
| 8 | staging (Presentation) | `stage : cuts with multiplicities → C^1`; `unitStage i`; `decompose` | Declared (what is staged); Derived (transport, decomposition) | `repair_transport`, `composed_square`, `retraction_reflects_repair`; `decompose`, `disjoint_head_rest` (scheduled) | DER-38, DER-83 |
| 9 | presentation map | `q := Quot.mk (Repair d0) : C^1 → Q1 d0` (closed classes `H1 d0 = ker κ ⊆ Q1 d0`); presented inscription ≠ its class | Declared (q, the context family); Derived (repair preservation `mk_repair`, well-definedness, non-descent) | `mk_repair`, `kappa_well_defined`, `kappa_exact_sequence`; `presentation_difference_does_not_descend` | DER-51, DER-04 |
| 10 | counting cost | `cost_w : C^1 → K := Σ_e w e · iabs (φ e)`; forced on a declared repeat-free sector list by disjoint-support additivity, nonnegative homogeneity, sign symmetry | Derived (form); Declared (the three laws, S5; the weights, TFQ-0005; cross-orbit ratios OWE-09) | `counting_cost_forced`, `cost_head`, `weight_equal_along_relabeling` (scheduled); `transitive_action_forces_uniform_weights_general`; `S5_additive_cost_target`; `canonical_admissibility_pricing_functional_admission` | DER-83, DER-27, OWE-03, OWE-09 |
| 11 | residual | `Φ : Q1 d0 → K`, the minimum over repairs on general repair classes | Derived (listed windows) | `triangle_l1_strong_duality_attained`, `hollow_tet_l1_strong_duality`, `tri_closure_charge` | DER-30, DER-55, DER-51 |
| 12 | probe | `z : E → K` with `iabs (z e) ≤ w e`, annihilating repairs | Declared (bound); Derived (the dual bound on a sector list and on two sectors) | `sector_bound`, `pairingOn_le_costOn`, `pairing_le_countCost` (scheduled); `tri_dual_bounded`, `tri_dual_linf` | DER-83, DER-51 |
| 13 | observation | `observe : Probe × C^1 → K × Record`, `(z, φ) ↦ ⟨z, φ⟩` | Derived (repair-invariant, never above the residual); Witnessed (two-sector correlators and tables) | `dual_certificate_lower_bound`; `pr_correlators`, `prob4_nonneg`, `prob4_normalized`, `prob4_marginal_left`, `prob4_marginal_right` (scheduled) | DER-51, DER-83 |
| 14 | receipt (Witness) | `receipt : Q1 d0 → Probe × C^1 × K`, a matching certificate and its value `= Φ` | Derived (where strong duality holds) | `matching_certificate_is_optimal`, `tri_residual_at_witness`; two sectors: `e1_certificate_family`, `fminus_certificate_unique` (scheduled) | DER-51, DER-83 |
| 15 | isolation | `isolated [φ] :⇔` the certificate is unique | Witnessed: fails for the counting account (`e1` has a family of certificates; `fminus` has one); not formalized in general (gap G1, section 4) | `e1_certificate_family`, `fminus_certificate_unique`, `e1_independent_of_fminus`, `fminus_not_independent_of_e1` (scheduled) | DER-83 |
| 16 | capacity | `capacity φ := cost_w φ · ⟨z_φ, φ⟩ = cost_w φ · cost_w φ`; two-sector instances `countCapacity`, `quadCapacity` | Declared (definition); Derived (doubling; `4·cap (t•u) = t·(t·(4·cap u))` under the law) | `countCapacity_doubling`, `four_sq`; `cap_smul_sq`, `cap_double` (scheduled) | DER-83, DER-84 |
| 17 | re-presentation | additive, reversible, cost-preserving `T : C^1 → C^1`; for the two-sector counting account exactly the signed permutations (additivity required: the nonlinear involution `nlSwap` is reversible and cost-preserving but not a signed permutation); nonnegative pairs split | Derived (two sectors); Supplied (general `n`) | `counting_symmetries_are_signed_permutations`, `nonneg_pairs_self_dual`, `nonneg_pair_splits` (scheduled); `rotEdge_preserves_validRepair` | DER-83, DER-14 |
| 18 | comparison | `comparison u v := (vadd u v, vsub u v)`; on pair scalars `cmpPlus`, `cmpMinus` (scaled by `√2`) | Declared (the map); Witnessed (the counting cost changes the total pair-dependently); Derived (no integer scalar normalizes the shared part; no integer scalar squares to 2) | `comparison_changes_total`, `basis_defect_four`; `shared_part_has_no_integer_normalizer`, `no_integer_scalar_squares_to_two` (scheduled); `int_two_mul_sq_ne_sq` | DER-83, DER-85, DER-62 |
| 19 | readout | `read_g : C^1 → sector weights` for a declared rule `g`; counting `g = iabs`, quadratic `g = (·)²` | Declared (`g`, the embedding); Derived (normalization, mass partition, conservation of the quadratic readout); Witnessed (quartic and conjugate rivals, grid) | `sector_weights_sum_to_unweightedL1`, `born_projector_mass_partition`; `quadratic_readout_conserves`, `quadratic_readout_conserves_normalized`, `quartic_rival_not_conserved`, `conjugate_state_divergence`, `conjugate_readout_reverses_order`, `conservation_on_grid` (scheduled) | DER-50, DER-62, DER-85 |
| 20 | Move 1: reciprocity | `independent u v → independent v u` | Declared (admission); Witnessed (fails for the counting account); Derived (the law gives it) | `reciprocity_admission`; `fminus_not_independent_of_e1`; `reciprocity_of_law`, `independent_iff_pol_zero` (scheduled) | OWE-14, DER-83, DER-84 |
| 21 | Move 2: capacity conservation | `capacity (u+v) + capacity (u−v) = 2 (capacity u + capacity v)` | Declared (admission); Witnessed (fails for the counting account); Derived (upper half gives the law; the law gives the bit clause and `S² ≤ 8`; the quadratic capacity satisfies it) | `capacity_conservation_admission`; `countCapacity_violates_law`, `counting_account_violates_bitClause`; `law_of_upper_half`, `bit_clause_of_law`, `chsh_sq_le_eight_of_law`, `quadCapacity_conserves` (scheduled) | OWE-15, DER-83, DER-84, DER-85 |
| 22 | polarized pairing | `pol u v := capacity (u+v) − capacity (u−v)`: symmetric, additive, integer-homogeneous, `pol u u = 4 capacity u` under the law; DER-61's pairing is this polarization of its own self-pairing; DER-62's two-point identity is the law on two sectors | Derived (under the law) | `pairing_from_law`, `pol_symm`, `pol_add_left`, `pol_smul_left`, `pol_self`, `gram_pairing_is_polarization`, `gram_capacity_conserves` (scheduled); `parseval_two_point_identity`, `observerPairing_symmetric` | DER-84, DER-85, DER-62, DER-61 |
| 23 | `√2`-homogeneity | `g (√2 · x) = 2 · g x` on pair scalars | Declared (admission for an abstract law); Derived (quadratic readout); Witnessed (conjugate readout on the grid) | `sqrt2_homogeneity_admission`; `quadratic_readout_sqrt2_homogeneous`, `conjugate_sqrt2_homogeneous_on_grid` (scheduled) | OWE-17, DER-85 |
| 24 | closure (Measurement) | `close : (φ, z, receipt, T, g) ↦ {Accept, Refuse}` with four clauses | clause 2 Declared (OWE-15) and Derived for the quadratic capacity; clause 4 Derived under the law; clause 3 Witnessed per readout; clause 1 Witnessed (failure for counting), general uniqueness not formalized (G1) | `quadCapacity_conserves`, `bit_clause_of_law`, `quadratic_readout_conserves`, `e1_certificate_family` (scheduled) | DER-84, DER-85 |
| 25 | the ceiling | `S² ≤ 8` for probes bounded by a capacity that conserves; `8 = (2√2)²` with `√2` the pair scalar `⟨0, 1⟩` | Derived (the bound); attainment Witnessed upstream only (`l2_attainment`), native attainment scheduled (G2) | `chsh_sq_le_eight_of_law`, `sqrt2_squares_to_two` (scheduled) | DER-84, DER-85 |
| 26 | continuum | none: finite stagings, finite checks; the continuum arises as a description, nothing changes | Declared (OWE-10 stays open) | `infinite_completion_admission` | OWE-10 |

## 2. The chain as a graph

Solid arrows are maps whose laws are kernel-checked (Derived) or finite instances that are checked (Witnessed). Dashed arrows are declared maps or admissions. Node labels carry the native name, the act, and the theorem or admission that records the step.

```mermaid
flowchart TD
  C00["C00: &lt;&gt; inscription — supply (OWE-01, OWE-05)"]
  C01["C01: cut — pair : Bool → α (OWE-02)"]
  C02["C02: distinction — difference, counterpart (DER-01)"]
  C03["C03: finite distinction — related n (DER-34)"]
  C04["C04: relabeling — least-price re-presentation of positions (DER-05, DER-07)"]
  C05["C05: window — d0 with declared index lists (DER-51, OWE-06)"]
  C06["C06: staging [Presentation] — stage, decompose (DER-38, DER-83)"]
  C07["C07: presentation map — Quot.mk (Repair d0) : C^1 → Q1 d0, mk_repair (DER-51, DER-04)"]
  C08["C08: counting cost — counting_cost_forced (DER-83, OWE-03, OWE-09)"]
  C09["C09: residual — Φ (DER-30, DER-55, DER-51)"]
  C10["C10: probe — sector_bound, pairingOn_le_costOn (DER-83, DER-51)"]
  C11["C11: observation [Observation] — ⟨z, φ⟩, prob4 tables (DER-51, DER-83)"]
  C12["C12: receipt [Witness] — matching certificate (DER-51, DER-83)"]
  C13["C13: isolation — certificate unique? fails for counting (DER-83)"]
  C14["C14: capacity — cost paired with its full-cost reading (DER-83, DER-84)"]
  C15["C15: re-presentation — signed permutations (DER-83)"]
  C16["C16: comparison — shared and differing parts (DER-83, DER-85)"]
  C17["C17: readout — counting, quadratic, rivals (DER-50, DER-62, DER-85)"]
  C18["C18: closure [Measurement] — four clauses (DER-84, DER-85)"]
  C19["C19: ceiling — S² ≤ 8 (DER-84)"]
  M1["M1: reciprocity — reciprocity_admission (OWE-14)"]
  M2["M2: capacity conservation — capacity_conservation_admission (OWE-15)"]
  M3["M3: √2-homogeneity — sqrt2_homogeneity_admission (OWE-17)"]
  P["P: polarized pairing — pairing_from_law (DER-84, DER-85)"]

  C00 -. S0, S1 admitted .-> C01
  C01 --> C02
  C02 --> C03
  C03 --> C04
  C04 -. index lists and signs declared .-> C05
  C05 -. what is staged declared .-> C06
  C06 --> C07
  C06 -. disjoint additivity, homogeneity, sign symmetry declared .-> C08
  C08 --> C09
  C08 -. probe bound declared .-> C10
  C10 --> C11
  C06 --> C11
  C11 --> C12
  C09 --> C12
  C12 --> C13
  C12 --> C14
  C08 -. class of cost-preserving maps declared .-> C15
  C15 --> C16
  C14 --> C16
  C16 -. readout rule g declared .-> C17
  C13 --> C18
  C16 --> C18
  C17 --> C18
  C06 -. admitted .-> M1
  C11 -. admitted .-> M1
  C12 -. admitted .-> M2
  C16 -. admitted .-> M2
  M2 --> P
  M2 --> M1
  M2 --> C19
  P --> C13
  M3 -. admitted for an abstract law .-> C17
  C18 --> C19
```

## 3. The chain in one language

A trace receives the inscription `<>`; it admits nothing by itself. A cut is admitted: two positions, a relation between them, and the law that no position relates to itself. The distinction is the pair of maps that reads the cut and exchanges its positions. Finite distinctions refine a readout kernel through an update map until it stabilizes; relabelings carry a distinction between positions at the least declared price.

A window is an incidence map between declared finite index lists. A staging places cuts on the window's sectors as a cochain; its class under repairs is the presented object, and the presentation map sends the staged cochain to its class. Counting the cuts with declared weights, under disjoint-support additivity, nonnegative homogeneity and sign symmetry, is forced to be the counting cost; the residual is its minimum over repairs.

A probe is a map from sectors to scalars within the declared bound that annihilates repairs. Observing is pairing a probe with a staging: the value never exceeds the residual. A receipt is a probe that reads the residual exactly, with the representative it reads; the witness is that triple. On the two-sector counting account the account is consistent, its tables are nonnegative and normalized with marginals 1/2, and its readout sum reaches 4; its certificates are not isolated, its independence relation runs one way, and its comparison changes the total cost by a pair-dependent factor.

Capacity is the cost paired with its own full-cost reading. The first recovery move declares that independence is reciprocal; the second declares that re-presenting two stagings as their shared and differing parts conserves total capacity. Under the second move the polarized pairing is symmetric, additive and integer-homogeneous without continuity, independence is the vanishing of that pairing, the first move follows, one witnessed bit is never read as two, and the readout sum obeys `S² ≤ 8`. The quadratic capacity satisfies the second move: on two sectors it is DER-62's two-point identity; DER-61's pairing is the polarization of its own self-pairing. The counting capacity refutes the second move at `(e1, e2)`; the quartic readout is not conserved under comparison; the conjugate readout conserves the total but reverses the order the cost declared. Normalizing the shared part needs a scalar that squares to 2; no integer does; `√2` is declared as the pair `⟨0, 1⟩`, and `8 = (2√2)²`.

Closure accepts when the certificate is unique, the comparison conserves capacity, the readout commutes with every cost-preserving re-presentation, and one witnessed bit is never read as two. Finite stagings, finite checks; the continuum arises as a description, nothing changes.

## 4. Gaps left open by the blueprint

| Id | Gap | Where it would close |
|---|---|---|
| G1 | isolation (unique certificate) under the law is not formalized; only its failure for the counting account is witnessed | a follow-up slice S9 in `Recovery`: the matching certificate of `φ` is the polarized partner, unique on the class |
| G2 | attainment of `S² = 8` on pair scalars (`e1, e2` with probes `(1, 1)/√2`, `(1, −1)/√2`) is witnessed upstream only (`l2_attainment`) | a follow-up slice S9 in `Bridge`: cleared-denominator attainment over `Rt2` |
| G3 | the three negative boundaries are ported in finite form; the continuous statements stay Supplied (glossary register) | no closure planned; recorded |
| G4 | OWE-09 (cross-orbit weight ratios) and OWE-10 (continuum completion) stay open; the chain uses declared weights and finite stagings only | unchanged |

